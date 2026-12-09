import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe

/-! Local call bounds for the compiled adaptive sparse-shore schedule. The
large child occurs once. At most two singleton contractions on its network
are needed even when the initial pair reveals the unique large tight root. -/
namespace Multiflow.DoubleClique.Island.BridgeSparseProbe

open AlgorithmArithmeticSparse BridgeRouting BridgeSew BridgePacketRead BridgeCountSchedule
open private fresh stored absent finishRight retryLeft from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
variable {n m : ℕ} {G : Network n m} {cl cr : Fin G.nE → ℕ} {x y : Fin G.nV}
variable (hn : 2≤n) (hm : 2≤m) (l : List (T n m)) (P : Tight n m) (sp : Sparse P)
  (probe : ∀ t,Probe (P t)) (small : Sparse (·∈l))
  (mono : (∀ i : Fin n, Sum.inl i ∉ l) ∨ (∀ j : Fin m, Sum.inr j ∉ l))
  (left : Read G cl x (·∈l)) (right : Read G cr y P)
  (a b d : Nat) (hl : ∀ t h,(left t h).ops≤a) (hr : ∀ t h,(right t h).ops≤b)
  (hp : ∀ t,(probe t).ops≤d)

include hp in
private theorem fresh_bound (color : Bool) : (fresh hn hm P sp probe color).ops≤d := hp _

include hl hr hp in
private theorem right_bound {s} (L : ShoreData G cl x s) (ne : L.root false≠L.root true) :
    (finishRight hn hm l P sp probe mono left right L ne).ops ≤ d+b+a := by
  dsimp only [finishRight,Work.bind]
  have f := fresh_bound hn hm P sp probe d hp (absent l mono).val
  split
  · simp only [Nat.add_zero]
    exact (Nat.add_le_add f (Nat.add_le_add (hr _ _) (hl _ _))).trans_eq (Nat.add_assoc ..).symm
  · simp only [Nat.add_zero]
    exact (Nat.add_le_add f (hr _ _)).trans (by omega)

include hl hr hp in
private theorem retry_bound (z) (hz : P z) :
    (retryLeft hn hm l P sp probe small mono left right z hz).ops ≤ 2*a+b+d := by
  dsimp only [retryLeft,Work.bind]
  split
  · simp only [Nat.add_zero]
    exact (Nat.add_le_add (hl _ _) (hr _ _)).trans (by omega)
  · exact (Nat.add_le_add (hl _ _) (right_bound hn hm l P sp probe mono left right a b d hl hr hp _ _)).trans (by omega)

include hl hr hp in
/-- The three smaller recursive calls and two scalar probes are maxima.
Each term is charged to a callback which this schedule actually ran. -/
theorem run_bound : (run hn hm l P sp probe small mono left right).ops ≤ 3*a+b+2*d := by
  dsimp only [run,Work.bind]
  split
  · split
    · exact (Nat.add_le_add (hl _ _) (Nat.add_le_add (hp _) (retry_bound hn hm l P sp probe small mono left right a b d hl hr hp _ _))).trans (by omega)
    · exact (Nat.add_le_add (hl _ _) (Nat.add_le_add (hp _) (hr _ _))).trans (by omega)
  · exact (Nat.add_le_add (hl _ _) (right_bound hn hm l P sp probe mono left right a b d hl hr hp _ _)).trans (by omega)

include hp in
theorem versusRich_bound (Q : Tight n m) (color : Bool) (off : ∀ t : T n m,t.isLeft=color → ¬Q t)
    (A : Read G cl x P) (B : Read G cr y Q) (rich : Unit → Work (Table G cr))
    (hA : ∀ t h,(A t h).ops≤a) (hB : ∀ t h,(B t h).ops≤b) (hR : (rich ()).ops≤b) :
    (versusRich hn hm P Q sp probe color off A B rich).ops≤d+a+b := by
  dsimp only [versusRich,Work.bind]
  have f := fresh_bound hn hm P sp probe d hp color
  split
  · simp only [Nat.add_zero]
    exact (Nat.add_le_add f (Nat.add_le_add (hA _ _) (hB _ _))).trans_eq (Nat.add_assoc ..).symm
  · simp only [Nat.add_zero]
    exact (Nat.add_le_add f (Nat.add_le_add (hA _ _) hR)).trans_eq (Nat.add_assoc ..).symm

end Multiflow.DoubleClique.Island.BridgeSparseProbe
