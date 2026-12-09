import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSelectedCall
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRichTagSchedule
import Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact

/-! The adaptive bridge outputs unit counts. Its two open-arm closures
form unit packets; an independent rich solution retains the unit weight on
each doubled copy when it is unpooled. -/
namespace Multiflow.DoubleClique.Island.BridgePacketUnits
open AlgorithmArithmeticSparse BridgeRepair BridgeRouting BridgeSew BridgePacketRead BridgeSparseProbe
open GeneratorAssembly BridgeCountSchedule BridgeLargeTag
open private twoPole pooled twoPole_units from Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact
open private unitTable openTable from Multiflow.Algorithm.Bridges.DoubleCliqueBridgePacketRead
open private linkLeft from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
variable {n m : ℕ} {G : Network n m}

def Units (xs : Counts G) : Prop := ∀z∈xs,z.2=1

private theorem read_units {p q : ℕ} (tag : Terminal n m→Terminal p q) (ps : Counts (Pooling.network G tag))
    (unit : Units ps) : Units (Pooling.readCountsWithWork G tag 1 ps).value := by
  rw [Pooling.readCountsWithWork_eq]
  intro z mem
  obtain ⟨row,member,rfl⟩ := List.mem_map.mp mem
  simpa only [Nat.one_mul] using unit row member

private theorem pooled_units {r : ℕ} (hr : 0<r) (tag : Terminal n m→Terminal 2 r) (c : Fin G.nE→ℕ) :
    Units (Pooling.readCountsWithWork G tag 1 (twoPole hr (Pooling.network G tag) c).value.val).value :=
  read_units tag _ (twoPole_units hr (Pooling.network G tag) c)

theorem rich_units (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (s t : Terminal n m) (apart rooted) :
    Units (BridgeRichCompact.ofIntervals hn hm c s t apart rooted).value.val := by
  cases s with
  | inl a =>
    cases t with
    | inl b => simpa only [BridgeRichCompact.ofIntervals,pooled] using pooled_units hm (Pooling.ownerTag a) c
    | inr b => simp [dist] at apart
  | inr a =>
    cases t with
    | inl b => simp [dist] at apart
    | inr b => simpa only [BridgeRichCompact.ofIntervals,pooled] using pooled_units hn (fun z => Pooling.ownerTag a z.swap) c

private theorem unit_list (ps : List (Route G)) : Units (ps.map fun z => (z,1)) := by
  intro z h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

private theorem close_units {d : Fin G.nE→ℕ} {v tag} (a : ShoreData G d v tag) (ne) :
    Units (BridgePacketRead.close a ne).val := by
  unfold BridgePacketRead.close unitTable
  apply unit_list

def Good {a b : Fin G.nE→ℕ} {x y} : Outcome G a b x y→Prop
  | .link _ _ _ => True
  | .close l r => Units l.val ∧ Units r.val

def changeEnd (c : Bool→Fin G.nE→ℕ) (vertex : Bool→Fin G.nV) {l src dst : Bool} (eq : src=dst)
    (o : Outcome G (c l) (c src) (vertex l) (vertex src)) :
    {u : Outcome G (c l) (c dst) (vertex l) (vertex dst) // Good o → Good u} := by
  subst dst
  exact ⟨o,id⟩

private theorem transfer {c d : Fin G.nE→ℕ} (a : Table G c) (eq : c=d) :
    Optimal G d (interpret 2 a.val) := eq ▸ a.property

/-- Form the parent packet directly on the represented banks. The erased
property records unit counts whenever the supplied closed packets have
unit counts. -/
def finish (stock : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect stock) (eu : InnerEuler G stock)
    (single : minimizers G stock={SaturatedCenter.pin G}) (dual : PinnedDuality G) (e : Fin G.nE)
    (one : stock e=1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV→Bool) (across : side (G.edge e).1≠side (G.edge e).2)
    (closed : ∀ j,j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2) (g : Bool)
    (a b : Fin G.nE→ℕ) (left : a=shoreCapacity G stock e side (side (gateVertex e g)))
    (right : b=shoreCapacity G stock e side (side (gateVertex e (!g))))
    (input : Outcome G a b (gateVertex e g) (gateVertex e (!g))) :
    {out : Table G stock // Good input → Units out.val} := by
  subst a;subst b
  cases input with
  | link L R far =>
    refine ⟨BridgePacketRead.link stock nd e one ord side across closed g L R far,?_⟩
    intro _
    unfold BridgePacketRead.link openTable unitTable
    apply unit_list
  | close A B =>
    have other : side (gateVertex (G:=G) e (!g))= !(side (gateVertex e g)) := by
      cases g <;> cases i : side (G.edge e).1 <;> cases j : side (G.edge e).2 <;> simp_all [gateVertex]
    have append {d u} (L : Table G d) (R : Table G u) (l : Units L.val) (r : Units R.val) : Units (L.val++R.val) := by
      intro z h
      exact (List.mem_append.mp h).elim (l z) (r z)
    by_cases flag : side (gateVertex (G:=G) e g)=false
    · let L : Table G (shoreCapacity G stock e side false) := ⟨A.val,transfer A (by rw [flag])⟩
      let R : Table G (shoreCapacity G stock e side true) := ⟨B.val,transfer B (by rw [other,flag];rfl)⟩
      exact ⟨both stock nd e ord side closed eu one single across dual L R,fun ok => append L R ok.1 ok.2⟩
    · have flag : side (gateVertex (G:=G) e g)=true := by simpa only [Bool.not_eq_false] using flag
      let L : Table G (shoreCapacity G stock e side true) := ⟨A.val,transfer A (by rw [flag])⟩
      let R : Table G (shoreCapacity G stock e side false) := ⟨B.val,transfer B (by rw [other,flag];rfl)⟩
      exact ⟨both stock nd e ord side closed eu one single across dual R L,fun ok => append R L ok.2 ok.1⟩

section
variable {a b c : Fin G.nE→ℕ} {x y : Fin G.nV} {P Q : Tight n m}

theorem complete_units (left : Read G a x P) (z : Plan G a x P Q) (r : Work (ShoreData G b y z.tag)) :
    Good (BridgeSelectedCall.completeAt left z r).value := by
  cases z with
  | link => trivial
  | close =>
    dsimp only [BridgeSelectedCall.completeAt,Work.bind]
    split
    · trivial
    · exact ⟨close_units _ _,close_units _ _⟩

variable (hn : 2≤n) (hm : 2≤m) (e : Fin G.nE) (g : Bool) (ord : IsOrdinaryEdge G e)
local notation "v" => gateVertex (G:=G) e g
local notation "w" => gateVertex (G:=G) e (!g)

theorem largeRich_units (sparse : Sparse P) (probe : ∀ t,Probe (P t)) (color : Bool)
    (off : ∀t : Terminal n m,t.isLeft=color → ¬Q t)
    (small : Read G a v P) (large : BridgeRichPermit.Allowed c a b e g Q) (rich : Unit→Work (Table G b))
    (positive : Units (rich ()).value.val) :
    Good (BridgeRichPermit.largeRich hn hm e g ord sparse probe color off small large rich).value := by
  dsimp only [BridgeRichPermit.largeRich,Work.bind]
  split
  · trivial
  · exact ⟨close_units _ _,positive⟩

theorem largeSparse_units (sparse : Sparse Q) (probe : ∀t,Probe (Q t)) (color : Bool)
    (off : ∀t : Terminal n m,t.isLeft=color → ¬P t)
    (small : Read G a v P) (large : BridgeRichPermit.Allowed c a b e g Q) (rich : Unit→Work (Table G a))
    (full : Nonempty (BridgePacketTransfer.Full G a)) (positive : Units (rich ()).value.val) :
    Good (BridgeRichPermit.largeSparse hn hm e g ord sparse probe color off small large rich full).value := by
  dsimp only [BridgeRichPermit.largeSparse,Work.bind]
  split
  · trivial
  · exact ⟨close_units _ _,positive⟩
end
end Multiflow.DoubleClique.Island.BridgePacketUnits
