import Multiflow.Center.Matchings.DoubleCliquePhysicalEventMatching

/-! Transport on the native stock-end indices. Each end receives exactly
its own mass regardless of which orientation the rooted assembly chooses. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {D : LocalStocks G c}
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}

abbrev MarkedEnd (D : LocalStocks G c) (sleeve : Fin G.nE → Bool) :=
  {a : D.End // sleeve (D.port a).edge = true}

namespace SleeveMatching
variable (M : D.SleeveMatching sleeve x good)

noncomputable def oriented :
    (s t : Bool) → D.Side sleeve good s → D.Side sleeve good t → ℝ
  | false, true, a, b => M.w a b
  | true, false, a, b => M.w b a
  | false, false, _, _ | true, true, _, _ => 0

private theorem oriented_row (s : Bool) (a : D.Side sleeve good s) :
    (∑ b : (t : Bool) × D.Side sleeve good t, M.oriented s b.1 a b.2) =
      D.mass (D.forget sleeve good a) := by
  rw [Fintype.sum_sigma,Fintype.sum_bool]
  cases s
  · change (∑ b, M.w a b) + (∑ _ : D.Side sleeve good false, (0 : ℝ)) = _
    rw [Finset.sum_const_zero,add_zero,M.row]
  · change (∑ _ : D.Side sleeve good true, (0 : ℝ)) + (∑ b, M.w b a) = _
    rw [Finset.sum_const_zero,zero_add,M.column]

noncomputable def traffic (a b : D.MarkedEnd sleeve) : ℝ :=
  let A := (D.allSleeveEndsEquiv sleeve good).symm a
  let B := (D.allSleeveEndsEquiv sleeve good).symm b
  M.oriented A.1 B.1 A.2 B.2

private theorem forget_inverse (a : D.MarkedEnd sleeve) :
    D.forget sleeve good ((D.allSleeveEndsEquiv sleeve good).symm a).2 = a.val :=
  congrArg Subtype.val ((D.allSleeveEndsEquiv sleeve good).apply_symm_apply a)

theorem traffic_row (a : D.MarkedEnd sleeve) :
    ∑ b, M.traffic a b = D.mass a.val := by
  let E := D.allSleeveEndsEquiv sleeve good
  let A := E.symm a
  change (∑ b, M.oriented A.1 (E.symm b).1 A.2 (E.symm b).2) = _
  rw [E.symm.sum_comp (fun b => M.oriented A.1 b.1 A.2 b.2),M.oriented_row]
  exact congrArg D.mass (forget_inverse a)

theorem traffic_symmetric (a b : D.MarkedEnd sleeve) : M.traffic a b = M.traffic b a := by
  unfold traffic
  obtain ⟨s,u⟩ := (D.allSleeveEndsEquiv sleeve good).symm a
  obtain ⟨t,v⟩ := (D.allSleeveEndsEquiv sleeve good).symm b
  cases s <;> cases t <;> rfl

theorem traffic_column (b : D.MarkedEnd sleeve) : ∑ a, M.traffic a b = D.mass b.val := by
  simp_rw [M.traffic_symmetric _ b]
  exact M.traffic_row b

theorem traffic_nonnegative (a b : D.MarkedEnd sleeve) : 0 ≤ M.traffic a b := by
  unfold traffic
  obtain ⟨s,u⟩ := (D.allSleeveEndsEquiv sleeve good).symm a
  obtain ⟨t,v⟩ := (D.allSleeveEndsEquiv sleeve good).symm b
  cases s <;> cases t <;> first | exact le_rfl | exact M.nonneg _ _

theorem traffic_physical (a b : D.MarkedEnd sleeve) (positive : 0 < M.traffic a b) :
    (D.port a.val).key = (D.port b.val).key ∧
    (D.port a.val).outside = (D.port b.val).gate.val ∧
    (D.port b.val).outside = (D.port a.val).gate.val := by
  let E := D.allSleeveEndsEquiv sleeve good
  obtain ⟨⟨s,u⟩,rfl⟩ := E.surjective a
  obtain ⟨⟨t,v⟩,rfl⟩ := E.surjective b
  have plain (y z : (side : Bool) × D.Side sleeve good side) :
      M.traffic (E y) (E z) = M.oriented y.1 z.1 y.2 z.2 := by
    change M.oriented (E.symm (E y)).1 (E.symm (E z)).1 (E.symm (E y)).2 (E.symm (E z)).2 = _
    rw [E.symm_apply_apply,E.symm_apply_apply]
  rw [plain] at positive
  cases s <;> cases t
  · exact (lt_irrefl (0 : ℝ) positive).elim
  · exact M.physical D sleeve x good u v positive.ne'
  · obtain ⟨eq,h₁,h₂⟩ := M.physical D sleeve x good v u positive.ne'
    exact ⟨eq.symm,h₂,h₁⟩
  · exact (lt_irrefl (0 : ℝ) positive).elim

/-- Partition the incoming mass at any indexed entry into contributions
from center partners and from root-facing partners. Routing the same
record in the reverse direction leaves this equality intact. -/
theorem incoming_partition (b : D.MarkedEnd sleeve) (center : D.MarkedEnd sleeve → Bool) :
    (∑ a, if center a then M.traffic a b else 0) +
      (∑ a, if center a then 0 else M.traffic a b) = D.mass b.val := by
  rw [← Finset.sum_add_distrib,← M.traffic_column b]
  apply Fintype.sum_congr
  intro a
  cases center a <;> simp

theorem traffic_le_mass (a b : D.MarkedEnd sleeve) : M.traffic a b ≤ D.mass b.val := by
  rw [← M.traffic_column b]
  exact Finset.single_le_sum (fun k _ => M.traffic_nonnegative k b) (Finset.mem_univ a)

/-- Records of zero mass may be discarded before constructing branching
probabilities. Every surviving row and column still has its full mass. -/
theorem positive_column (b : D.MarkedEnd sleeve) :
    (∑ a ∈ Finset.univ.filter (fun a : D.MarkedEnd sleeve => 0 < D.mass a.val), M.traffic a b) =
      D.mass b.val := by
  rw [Finset.sum_filter_of_ne, M.traffic_column]
  intro a _ nz
  exact lt_of_lt_of_le (lt_of_le_of_ne (M.traffic_nonnegative _ _) nz.symm)
    ((M.traffic_symmetric a b).trans_le (M.traffic_le_mass b a))

/-- Select a physical copy and its first original edge endpoint directly
on the ungrouped records. Counting its outgoing pairs gives the prescribed
share once, independently of the orientation chosen for the local route. -/
theorem raw_perCopy (sat : D.Saturated sleeve x) (k : Key (G := G) sleeve) :
    (∑ a : D.MarkedEnd sleeve,
      if (D.port a.val).key = k.val ∧ D.sideOf a.val = false then ∑ b, M.traffic a b else 0) =
      amount (c := c) sleeve x k := by
  classical
  let E := D.allSleeveEndsEquiv sleeve good
  simp_rw [M.traffic_row]
  rw [← E.sum_comp (fun a : D.MarkedEnd sleeve =>
    if (D.port a.val).key = k.val ∧ D.sideOf a.val = false then D.mass a.val else 0)]
  rw [Fintype.sum_sigma,Fintype.sum_bool]
  simp only [E,allSleeveEndsEquiv_val,forget_key,sideOf_forget,Bool.true_eq_false, and_false,
    if_false,Finset.sum_const_zero,zero_add,and_true,Subtype.val_inj]
  exact D.side_mass sleeve x good sat k false

end SleeveMatching
end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
