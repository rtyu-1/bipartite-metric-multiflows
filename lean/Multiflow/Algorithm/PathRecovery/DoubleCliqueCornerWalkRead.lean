import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLastExit
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadCuts

/-! Physical reversal of an allowed pure-color edit. The child routes
determine the two remaining terminal ends and all retained edge IDs. -/
namespace Multiflow.DoubleClique.Island.CornerWalkRead
open Sewing
open private originalTagPrice_embed from Multiflow.Algorithm.PathRecovery.DoubleCliqueTagRecovery
variable {n m : ℕ} {G : Network n m} {e : Fin G.nE}
variable {red : Bool → Fin n} {blue : Bool → Fin m}

private def oldEdge (i : Fin (G.nE+4)) :
    (∀ j : Fin 4,j.natAdd G.nE≠i) → {a : Fin G.nE // a.castAdd 4=i} :=
  Fin.addCases (fun a _ => ⟨a,rfl⟩) (fun j h => False.elim (h j rfl)) i

private def project {v : Fin G.nV} (u : Fin G.nV) :
    (xs : PhysicalSteps (tagNetwork e red blue)) →
    (tagNetwork e red blue).WalksTo u xs v →
    (∀ j : Fin 4,j.natAdd G.nE ∉ xs.map Prod.fst) →
    {w : Walk G u v // oldSteps w.steps=xs}
  | [],hw,_ => ⟨hw ▸ Walk.nil u,by cases hw; rfl⟩
  | (f,t)::xs,hw,h =>
    let a := oldEdge (G:=G) f (fun j eq => h j (List.mem_cons.mpr (.inl eq)))
    let tail := project t xs hw.2 (fun j mem => h j (List.mem_cons_of_mem _ mem))
    have join : G.Joins a.val u t := by
      have j := hw.1
      rw [←a.property] at j
      simpa [Network.Joins,tagNetwork,Fin.addCases_left] using j
    ⟨.cons a.val join tail.val,by
      change (a.val.castAdd 4,t)::oldSteps tail.val.steps=(f,t)::xs
      rw [a.property,tail.property]⟩

def plain (p : Route (tagNetwork e red blue))
    (old : ∀ j : Fin 4,j.natAdd G.nE ∉ p.steps.map Prod.fst) :
    {w : Walk G (G.terminal p.src) (G.terminal p.dst) //
      ∀ l,w.price l=originalTagPrice G l p.steps} :=
  let q := project _ p.steps p.walksTo old
  ⟨q.val,fun l => (originalTagPrice_embed q.val l).symm.trans (congrArg (originalTagPrice G l) q.property)⟩

structure Arm (p : Route (tagNetwork e red blue)) (t : Terminal n m) (gate : Fin G.nV) where
  other : Terminal n m
  ends : TagEnds p t other
  walk : Walk G (G.terminal other) gate
  price : ∀ l,walk.price l=originalTagPrice G l p.steps

def strip (p : Route (tagNetwork e red blue)) (i : Fin 4) (gate : Fin G.nV)
    (t : Terminal n m) (arm : tagPair e red blue i=(gate,G.terminal t))
    (used : p.uses (i.natAdd G.nE)=true)
    (only : ∀ j : Fin 4,p.uses (j.natAdd G.nE)=true → j=i) : Arm p t gate := by
  have ends := tag_at_end p i gate t arm used
  have nd := edges_nodup p.steps p.walksTo p.simple
  if last : p.dst=t then
    let xs : List (Fin (G.nE+4) × Fin G.nV) := p.steps.dropLast
    have spec : p.steps=xs++[(i.natAdd G.nE,G.terminal t)] ∧
        (tagNetwork e red blue).WalksTo (G.terminal p.src) xs gate := by
      rcases ends with ⟨ys,eq,hw,_⟩|⟨_,_,_,first⟩
      · simpa [xs,eq] using And.intro eq hw
      · exact (p.distinct (first.trans last.symm)).elim
    have old (j : Fin 4) (mem : j.natAdd G.nE ∈ xs.map Prod.fst) : False := by
      have hit : p.uses (j.natAdd G.nE)=true := List.contains_iff_mem.mpr
        (by rw [spec.1,List.map_append]; exact List.mem_append_left _ mem)
      obtain rfl := only j hit
      rw [spec.1,List.map_append] at nd
      exact (List.nodup_append.mp nd).2.2 mem List.mem_cons_self
    let q := project _ xs spec.2 old
    refine ⟨p.src,Or.inl ⟨rfl,last⟩,q.val,fun l => ?_⟩
    calc
      _ = originalTagPrice G l xs := (originalTagPrice_embed q.val l).symm.trans (congrArg (originalTagPrice G l) q.property)
      _ = _ := by
        conv_rhs => rw [spec.1]
        simp [originalTagPrice,Fin.addCases_right]
  else
    let xs : List (Fin (G.nE+4) × Fin G.nV) := p.steps.tail
    have spec : p.steps=(i.natAdd G.nE,gate)::xs ∧
        (tagNetwork e red blue).WalksTo gate xs (G.terminal p.dst) ∧ p.src=t := by
      rcases ends with ⟨_,_,_,h⟩|⟨ys,eq,hw,first⟩
      · exact (last h).elim
      · simpa [xs,eq] using And.intro eq (And.intro hw first)
    have old (j : Fin 4) (mem : j.natAdd G.nE ∈ xs.map Prod.fst) : False := by
      have hit : p.uses (j.natAdd G.nE)=true := List.contains_iff_mem.mpr
        (by rw [spec.1]; exact List.mem_cons_of_mem _ mem)
      obtain rfl := only j hit
      rw [spec.1,List.map_cons] at nd
      exact (List.nodup_cons.mp nd).1 mem
    let q := project _ xs spec.2.1 old
    refine ⟨p.dst,Or.inr ⟨spec.2.2,rfl⟩,q.val.reverse,fun l => ?_⟩
    calc
      _ = originalTagPrice G l xs := by rw [Walk.price_reverse]; exact (originalTagPrice_embed q.val l).symm.trans (congrArg (originalTagPrice G l) q.property)
      _ = _ := by
        conv_rhs => rw [spec.1]
        simp [originalTagPrice,Fin.addCases_right]

structure Joined (p : Bool → Route (tagNetwork e red blue)) (color : Bool) where
  ends : Bool → Terminal n m
  correct : ∀ b,TagEnds (p b) (tagRoot red blue b color) (ends b)
  walk : Walk G (G.terminal (ends false)) (G.terminal (ends true))
  price : ∀ l,walk.price l=originalTagPrice G l (p false).steps+l e+originalTagPrice G l (p true).steps

def join (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) (color : Bool)
    (p : Bool → Route (tagNetwork e red blue))
    (used : ∀ b,(p b).uses ((tagIndex b color).natAdd G.nE)=true)
    (only : ∀ b (j : Fin 4),(p b).uses (j.natAdd G.nE)=true → j=tagIndex b color) :
    Joined p color :=
  let l := strip (p false) _ _ _ (cornerTag_pair e red blue false color) (used false) (only false)
  let r := strip (p true) _ _ _ (cornerTag_pair e red blue true color) (used true) (only true)
  let ends (b : Bool) := if b then r.other else l.other
  let cross : Walk G (gateVertex e false) (G.terminal r.other) := .cons e (Or.inl rfl) r.walk.reverse
  ⟨ends,by intro b; cases b; exact l.ends; exact r.ends,l.walk.append cross,fun w => by
    simp only [Walk.price_append,cross,Walk.price,Walk.price_reverse,l.price,r.price,Nat.add_assoc]⟩

/-- Loop erase once and cut at all true terminals. Parallel edge identities are
retained by the sublist certificate. -/
def packet {s t : Terminal n m} (w : Walk G (G.terminal s) (G.terminal t)) :
    {rs : List (Route G) // (∀ f,CornerPackets.bill rs f≤w.price (fun j => if j=f then 1 else 0)) ∧
      dist s t≤(rs.map CornerPackets.score).sum} := by
  let trim := lastExitSteps w.steps w.validSteps
  let rs := cutRoutes s t trim.val trim.property.1 trim.property.2.1
  refine ⟨rs.val,fun f => ?_,rs.property.2⟩
  unfold CornerPackets.bill
  rw [rs.property.1,price_indicator]
  exact (trim.property.2.2.map Prod.fst).count_le f

end Multiflow.DoubleClique.Island.CornerWalkRead
