import Multiflow.Algorithm.Bridges.DoubleCliqueBridgePacketRead
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse

/-! The bridge retry schedule with retained paths. The two sparse probes
share their returned banks. Only a repeated right pair triggers a retry of
the left shore. A rich shore is solved independently only when it must close. -/
namespace Multiflow.DoubleClique.Island.BridgeCountSchedule

open AlgorithmArithmeticSparse BridgeSew BridgeRouting BridgePacketRead
open private sameColor far_symm from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSchedule
variable {n m : ℕ} {G : Network n m}

/-- A closed shore keeps its computed rows. An open shore keeps its actual
arms so the parent can form the two bridge-crossing packets. -/
inductive Outcome (G : Network n m) (cl cr : Fin G.nE → ℕ) (x y : Fin G.nV) : Type where
  | link {s t : Terminal n m} (L : ShoreData G cl x s) (R : ShoreData G cr y t)
      (far : ∀ i, dist (L.root i) (R.root i)=2)
  | close (left : Table G cl) (right : Table G cr)

section
variable {cl cr : Fin G.nE → ℕ} {x y : Fin G.nV}

def runSparse (lt rt : List (T n m))
    (left : ∀ t, t ∉ lt → Work (ShoreData G cl x t))
    (right : ∀ t, t ∉ rt → Work (ShoreData G cr y t))
    (s t : T n m) (hs : chooseTag lt rt = some s) (ht : chooseTag rt lt = some t) :
    Work (Outcome G cl cr x y) :=
  (left s (chooseTag_spec hs).1).bind fun L =>
    if eq : L.root false = L.root true then
      (right (L.root false) ((chooseTag_spec hs).2 _ (sameColor (L.far false)))).bind fun R =>
        ⟨.link L R (by intro i; cases i; exact R.far false; simpa only [← eq] using R.far true),0⟩
    else
      (right t (chooseTag_spec ht).1).bind fun R =>
        if duplicate : R.root false = R.root true then
          (left (R.root false) ((chooseTag_spec ht).2 _ (sameColor (R.far false)))).bind fun L' =>
            ⟨.link L' R (by
              intro i
              cases i
              · exact far_symm (L'.far false)
              · simpa only [← duplicate] using far_symm (L'.far true)),0⟩
        else
          ⟨.close (BridgePacketRead.close L eq) (BridgePacketRead.close R duplicate),0⟩

def runSparseRich (lt rt : List (T n m))
    (left : ∀ t, t ∉ lt → Work (ShoreData G cl x t))
    (right : ∀ t, t ∉ rt → Work (ShoreData G cr y t))
    (independent : Unit → Work (Table G cr)) (s : T n m) (hs : chooseTag lt rt = some s) :
    Work (Outcome G cl cr x y) :=
  (left s (chooseTag_spec hs).1).bind fun L =>
    if eq : L.root false = L.root true then
      (right (L.root false) ((chooseTag_spec hs).2 _ (sameColor (L.far false)))).bind fun R =>
        ⟨.link L R (by intro i; cases i; exact R.far false; simpa only [← eq] using R.far true),0⟩
    else
      (independent ()).bind fun R => ⟨.close (BridgePacketRead.close L eq) R,0⟩

/-- Recursive payment of the actual sparse schedule. The opposite shore
is used at most once and the retry is charged only to the first shore. -/
theorem runSparse_ops (lt rt : List (T n m))
    (left : ∀ t, t ∉ lt → Work (ShoreData G cl x t))
    (right : ∀ t, t ∉ rt → Work (ShoreData G cr y t))
    (s t : T n m) (hs : chooseTag lt rt = some s) (ht : chooseTag rt lt = some t)
    (a b : Nat) (hl : ∀ t h, (left t h).ops ≤ a) (hr : ∀ t h, (right t h).ops ≤ b) :
    (runSparse lt rt left right s t hs ht).ops ≤ (a+a)+b := by
  dsimp only [runSparse,Work.bind]
  split
  · simp only [Nat.add_zero]
    exact (Nat.add_le_add (hl _ _) (hr _ _)).trans (by omega)
  · split
    · simp only [Nat.add_zero]
      calc
        _ ≤ a+(b+a) := Nat.add_le_add (hl _ _) (Nat.add_le_add (hr _ _) (hl _ _))
        _ = _ := by omega
    · simp only [Nat.add_zero]
      exact (Nat.add_le_add (hl _ _) (hr _ _)).trans (by omega)

/-- For a rich opposite shore, the independent solve and tagged solve
are mutually exclusive. -/
theorem runSparseRich_ops (lt rt : List (T n m))
    (left : ∀ t, t ∉ lt → Work (ShoreData G cl x t))
    (right : ∀ t, t ∉ rt → Work (ShoreData G cr y t))
    (independent : Unit → Work (Table G cr)) (s : T n m) (hs : chooseTag lt rt = some s)
    (a b d : Nat) (hl : ∀ t h, (left t h).ops ≤ a) (hr : ∀ t h, (right t h).ops ≤ b)
    (hi : (independent ()).ops ≤ d) :
    (runSparseRich lt rt left right independent s hs).ops ≤ a+max b d := by
  dsimp only [runSparseRich,Work.bind]
  split
  · simp only [Nat.add_zero]
    exact Nat.add_le_add (hl _ _) ((hr _ _).trans (Nat.le_max_left _ _))
  · simp only [Nat.add_zero]
    exact Nat.add_le_add (hl _ _) (hi.trans (Nat.le_max_right _ _))

end

/-- On either side ordering, return the actual parent paths in the original
network. The orientation only swaps the two arguments to closed-shore sewing. -/
def finish (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (dual : PinnedDuality G)
    (e : Fin G.nE) (unit : stock e = 1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2) (b : Bool)
    (result : Outcome G (bankCapacity stock e side b) (bankCapacity stock e side (!b))
      (gateVertex e b) (gateVertex e (!b))) : Table G stock := by
  rw [bankCapacity_eq,bankCapacity_eq] at result
  cases result with
  | link L R far => exact BridgePacketRead.link stock nd e unit ord side sep closed b L R far
  | close left right =>
    have opposite : side (gateVertex (G:=G) e (!b)) = !(side (gateVertex e b)) := by
      cases b <;> cases h : side (G.edge e).1 <;> cases j : side (G.edge e).2 <;> simp_all [gateVertex]
    rw [opposite] at right
    cases h : side (gateVertex (G:=G) e b)
    · rw [h] at left right
      exact BridgePacketRead.both stock nd e ord side closed even unit single sep dual left right
    · rw [h] at left right
      exact BridgePacketRead.both stock nd e ord side closed even unit single sep dual right left

end Multiflow.DoubleClique.Island.BridgeCountSchedule
