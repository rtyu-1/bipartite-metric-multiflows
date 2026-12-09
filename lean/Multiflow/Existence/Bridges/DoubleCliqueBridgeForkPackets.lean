import Multiflow.Existence.Bridges.DoubleCliqueBridgeLargeTag
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkQueries

/-! Move every physical path on an unchanged shore through a fork on the
opposite shore. Original slots are embedded at their original IDs. Both
of the new chord slots have zero load in these paths. -/
namespace Multiflow.DoubleClique.Island.BridgeForkPackets
open CornerPackets Sewing BridgeSew ForkValueScan
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV} (P : FourFork G c v)
local notation "H" => queryGraph P

def capacity (a : Fin G.nE→ℕ) : Fin (H).nE→ℕ := Fin.addCases a (fun _ : Fin 2 => 0)

theorem degree_eq (a : Fin G.nE→ℕ) (u : Fin G.nV) :
    degree H (capacity P a) u=degree G a u := by
  simp only [degree,capacity,queryGraph,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,ite_self,Nat.add_zero,Finset.sum_const_zero]

theorem ceiling_eq (a : Fin G.nE→ℕ) : terminalCeiling H (capacity P a)=terminalCeiling G a := by
  unfold terminalCeiling
  exact Finset.sum_congr rfl (fun t _ => by rw [degree_eq];rfl)

private def step (j : Fin G.nE×Fin G.nV) : Fin (H).nE×Fin (H).nV := (j.1.castAdd 2,j.2)

private theorem walks (xs : List (Fin G.nE×Fin G.nV)) (u w : Fin G.nV)
    (h : G.WalksTo u xs w) : (H).WalksTo u (xs.map (step P)) w := by
  induction xs generalizing u with
  | nil => exact h
  | cons z zs ih =>
    exact ⟨by simpa [step,Network.Joins,queryGraph] using h.1,ih z.2 h.2⟩

def route (p : Route G) : Route H where
  src := p.src
  dst := p.dst
  distinct := p.distinct
  steps := p.steps.map (step P)
  walksTo := walks P _ _ _ p.walksTo
  simple := by simpa [step,List.map_map,Function.comp_def,queryGraph] using p.simple
  interior := by simpa [step,List.map_map,Function.comp_def,queryGraph] using p.interior

def walk : {u w : Fin G.nV} → Walk G u w → Walk H u w
  | _,_,.nil _ => .nil _
  | _,_,.cons j h tail => .cons (j.castAdd 2) (by simpa [Network.Joins,queryGraph] using h) (walk tail)

private theorem visits (xs : List (Route G)) :
    (((xs.map (route P)).flatMap Route.steps).map Prod.fst)=
      ((xs.flatMap Route.steps).map Prod.fst).map (Fin.castAdd 2) := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append,route,ih,List.map_map,Function.comp_def,step]

private theorem oldBill (xs : List (Route G)) (j : Fin G.nE) :
    bill (xs.map (route P)) (j.castAdd 2)=bill xs j := by
  unfold bill
  rw [visits,List.count_map_of_injective _ _ (Fin.castAdd_injective _ 2)]

private theorem disjoint (j : Fin G.nE) (i : Fin 2) : j.castAdd 2≠i.natAdd G.nE := by
  intro h
  have e := congrArg Fin.val h
  change j.val=G.nE+i.val at e
  omega

private theorem newBill (xs : List (Route G)) (i : Fin 2) :
    bill (xs.map (route P)) (i.natAdd G.nE)=0 := by
  unfold bill
  rw [visits]
  apply List.count_eq_zero_of_not_mem
  intro h
  obtain ⟨j,_,bad⟩ := List.mem_map.mp h
  exact disjoint j i bad

private theorem walkPrice {u w : Fin G.nV} (p : Walk G u w) (l : Fin (H).nE→ℕ) :
    (walk P p).price l=p.price (fun j => l (j.castAdd 2)) := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [walk,Walk.price,ih]

def move {a : Fin G.nE→ℕ} {x t} (L : ShoreData G a x t) : ShoreData H (capacity P a) x t where
  plain := L.plain.map (route P)
  root := L.root
  far := L.far
  arm := fun u => walk P (L.arm u)
  budget := by
    intro j
    refine Fin.addCases (fun e => ?_) (fun i => ?_) j
    · have same (j : Fin G.nE) : (if j.castAdd 2=e.castAdd 2 then 1 else 0)=(if j=e then 1 else 0) := by
        by_cases eq : j=e
        · simp [eq]
        · simp [eq,fun h => eq (Fin.castAdd_injective G.nE 2 h)]
      simpa only [oldBill,walkPrice,same,capacity,Fin.addCases_left] using L.budget e
    · have no (e : Fin G.nE) : (if e.castAdd 2=i.natAdd G.nE then 1 else 0)=0 := if_neg (disjoint e i)
      have zero {u w : Fin G.nV} (p : Walk G u w) : p.price (fun _ => 0)=0 := by
        induction p with
        | nil => rfl
        | cons _ _ _ ih => simp [Walk.price,ih]
      simp only [newBill,walkPrice,no,zero,capacity,Fin.addCases_right,Nat.mul_zero,Nat.zero_add,le_refl]
  reward := by simpa only [ceiling_eq,List.map_map,score,route,Function.comp_def] using L.reward

def transfer (a : Fin G.nE→ℕ) (x : Fin G.nV) :
    BridgeLargeTag.Transfer G H a x (capacity P a) x := ⟨move P,fun _ => rfl⟩

end Multiflow.DoubleClique.Island.BridgeForkPackets
