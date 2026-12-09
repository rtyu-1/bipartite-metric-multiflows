import Multiflow.Center.Matchings.DoubleCliquePhysicalEventTraffic

/-! Group the all-sleeve transport by the destination bank record. The
numerical column law follows before choosing the realization of a center
as a seam, neutral island or terminal attachment. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks.SleeveMatching
open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {D : LocalStocks G c}
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  {I : Type} [Fintype I] [DecidableEq I]

/-- A branch is charged to its original record. Unassigned partners form
the center entrances. Zero-mass events can be assigned either way. -/
noncomputable def fromRecord (owner : D.MarkedEnd sleeve → Option I) (i : I)
    (b : D.MarkedEnd sleeve) : ℝ :=
  ∑ a, if owner a = some i then M.traffic a b else 0

noncomputable def fromCenter (owner : D.MarkedEnd sleeve → Option I) (b : D.MarkedEnd sleeve) : ℝ :=
  ∑ a, if owner a = none then M.traffic a b else 0

theorem classified_column (owner : D.MarkedEnd sleeve → Option I) (b : D.MarkedEnd sleeve) :
    M.fromCenter owner b + ∑ i, M.fromRecord owner i b = D.mass b.val := by
  rw [← M.traffic_column b]
  unfold fromRecord fromCenter
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro a
  cases eq : owner a with
  | none => simp
  | some i => simp

/-- An incoming bank port may carry independent labels for its state and
the state of its partner. Both classifications use actual stock positions. -/
noncomputable def between (send receive : D.MarkedEnd sleeve → Option I) (i j : I) : ℝ :=
  ∑ b, if receive b = some j then M.fromRecord send i b else 0

noncomputable def centerInput (send receive : D.MarkedEnd sleeve → Option I) (j : I) : ℝ :=
  ∑ b, if receive b = some j then M.fromCenter send b else 0

noncomputable def received (receive : D.MarkedEnd sleeve → Option I) (j : I) : ℝ :=
  ∑ b, if receive b = some j then D.mass b.val else 0

/-- The full set of column marginals after identifying marked ends with
bank records. Neither the numbers nor the matrix rows must be supplied
by the classification. -/
theorem bank_columns (send receive : D.MarkedEnd sleeve → Option I) (j : I) :
    M.centerInput send receive j + ∑ i, M.between send receive i j = received (D := D) receive j := by
  unfold centerInput between received
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro b
  by_cases h : receive b = some j
  · simpa [h] using M.classified_column send b
  · simp [h]

/-- If state `j` is entered through one physical stock end, its column
has precisely the original undoubled stock mass of that record. -/
theorem bank_column_at (send receive : D.MarkedEnd sleeve → Option I) (j : I)
    (b : D.MarkedEnd sleeve) (unique : ∀ a, receive a = some j ↔ a = b) :
    M.centerInput send receive j + ∑ i, M.between send receive i j = D.mass b.val := by
  classical
  rw [M.bank_columns]
  simp [received,unique]

omit [Fintype I] in
theorem between_nonnegative (send receive : D.MarkedEnd sleeve → Option I) (i j : I) :
    0 ≤ M.between send receive i j := by
  apply Finset.sum_nonneg
  intro a _
  split
  · apply Finset.sum_nonneg
    intro b _
    split <;> first | exact M.traffic_nonnegative _ _ | exact le_rfl
  · exact le_rfl

omit [Fintype I] in
theorem between_reverse (send receive : D.MarkedEnd sleeve → Option I) (i j : I) :
    M.between send receive i j = M.between receive send j i := by
  classical
  unfold between fromRecord
  have spread (p : Prop) [Decidable p] (f : D.MarkedEnd sleeve → ℝ) :
      (if p then ∑ a, f a else 0) = ∑ a, if p then f a else 0 := by
    by_cases hp : p <;> simp [hp]
  simp_rw [spread]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro b
  by_cases h : send a = some i <;> by_cases k : receive b = some j <;>
    simp [h,k,M.traffic_symmetric a b]

theorem bank_rows (send receive : D.MarkedEnd sleeve → Option I) (i : I) :
    M.centerInput receive send i + ∑ j, M.between send receive i j = received (D := D) send i := by
  simp_rw [M.between_reverse send receive]
  exact M.bank_columns receive send i

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks.SleeveMatching
