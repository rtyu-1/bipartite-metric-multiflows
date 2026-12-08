import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryMatch
import Multiflow.Existence.Reassembly.DoubleCliqueRealSewing
import Multiflow.Existence.Splitting.DoubleCliqueSleeveMatching

/-! Real sleeve matching for occurrences of actual stock entries, followed
by the native finite branching system on positively weighted records. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
variable {n m p q p' q' : ℕ} {G : Network n m} {U V : Finset (Fin G.nV)}
  {label : Fin G.nE → Bool → Terminal p q} {label' : Fin G.nE → Bool → Terminal p' q'}

abbrev StockEnd (F : Stock (localNetwork G U label)) (z : Copies G) :=
  (i : Fin F.length) × {b : Bool // ((segmentOf (F.get i).1).arm b).key = z}

noncomputable def StockEnd.port {F : Stock (localNetwork G U label)} {z : Copies G} (i : StockEnd F z) :
    Arm G U := (segmentOf (F.get i.1).1).arm i.2.val

def StockEnd.mass {F : Stock (localNetwork G U label)} {z : Copies G} (i : StockEnd F z) :
    ℝ := (F.get i.1).2

theorem stockEnd_sum (F : Stock (localNetwork G U label)) (z : Copies G)
    (boundary : ¬ ((G.edge z.1).1 ∈ U ∧ (G.edge z.1).2 ∈ U)) :
    ∑ i : StockEnd F z, i.mass = load F (copyId G z) := by
  classical
  rw [← recovered_arm_load F z boundary,Fintype.sum_sigma]
  have one (s : Segment G U) : Fintype.card {b : Bool // (s.arm b).key = z} = s.armCount z := by
    rw [Fintype.card_subtype,Finset.card_filter,Fintype.sum_bool]
    simp [Segment.arm,Segment.armCount,List.count_cons,beq_iff_eq,Nat.add_comm]
  simp only [StockEnd.mass,Finset.sum_const,Finset.card_univ,one,nsmul_eq_mul]
  exact Fin.sum_univ_fun_getElem F (fun a => ((segmentOf a.1).armCount z : ℝ) * a.2)

/-- Split the actual occurrence masses at a single common physical copy,
retaining both row and column sums and restoring the opposite gates. -/
theorem match_real_stocks
    (F : Stock (localNetwork G U label)) (H : Stock (localNetwork G V label'))
    (nonnegF : ∀ a ∈ F, 0 ≤ a.2) (nonnegH : ∀ a ∈ H, 0 ≤ a.2)
    (separate : Disjoint U V) (z : Copies G)
    (hu : ¬ ((G.edge z.1).1 ∈ U ∧ (G.edge z.1).2 ∈ U))
    (hv : ¬ ((G.edge z.1).1 ∈ V ∧ (G.edge z.1).2 ∈ V))
    (same : load F (copyId G z) = load H (copyId G z)) :
    ∃ x : StockEnd F z → StockEnd H z → ℝ, (∀ i j, 0 ≤ x i j) ∧
      (∀ i, ∑ j, x i j = i.mass) ∧ (∀ j, ∑ i, x i j = j.mass) ∧
      ∀ (i : StockEnd F z) (j : StockEnd H z),
        i.port.outside = j.port.gate.val ∧ j.port.outside = i.port.gate.val := by
  classical
  have bal : ∀ u : Unit,
      Sewing.bankMass (fun _ : StockEnd F z => ()) StockEnd.mass u =
      Sewing.bankMass (fun _ : StockEnd H z => ()) StockEnd.mass u := by
    rintro ⟨⟩
    simpa [Sewing.bankMass,stockEnd_sum _ z hu,stockEnd_sum _ z hv] using
      (stockEnd_sum F z hu).trans (same.trans (stockEnd_sum H z hv).symm)
  obtain ⟨x,pos,row,col,_⟩ := Sewing.real_coupling _ _ _ _
    (fun i : StockEnd F z => nonnegF _ (List.get_mem F i.1))
    (fun i : StockEnd H z => nonnegH _ (List.get_mem H i.1)) bal
  exact ⟨x,pos,row,col,fun i j => i.port.opposite j.port separate (i.2.property.trans j.2.property.symm)⟩

variable {c : Fin G.nE → ℕ} {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
  (base : I → Fin G.nV) (seg : (i : I) → Segment G (zeroComponent G c (base i)))
  (root : I → Terminal n m) (d : I → ℕ)

/-- Divide each coupling share by the positive mass of its stock record.
The physical links produce the walks, and the row marginal normalizes
branching at each record to total probability one. -/
noncomputable def realSystemOfMatches (link : ∀ i, A i → PortMatch base seg root d i)
    (mass : I → ℝ) (pos : ∀ i, 0 < mass i) (share : (i : I) → A i → ℝ)
    (nonneg : ∀ i a, 0 ≤ share i a) (row : ∀ i, ∑ a, share i a = mass i) :
    RealSewing.System G I A where
  length := Island.cutLength c
  gate i := (seg i).first.gate.val
  root := root
  distance := d
  step i a := (link i a).toStep base seg root d
  prob i a := share i a / mass i
  nonneg i a := div_nonneg (nonneg i a) (pos i).le
  total i := by rw [← Finset.sum_div,row,div_self (pos i).ne']

/-- Each neutral record has two independently matched sleeves. Pair their
incoming weights through this very record, preserving both endpoint
marginals and the mass of its recovered core walk. -/
theorem neutral_center_shares {L R : Type} [Fintype L] [Fintype R]
    (left : L → ℝ) (right : R → ℝ) (mass : ℝ) (pos : 0 < mass)
    (left_nn : ∀ i, 0 ≤ left i) (right_nn : ∀ j, 0 ≤ right j)
    (left_total : ∑ i, left i = mass) (right_total : ∑ j, right j = mass) :
    let w := fun i j => left i * right j / mass
    (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = left i) ∧
      (∀ j, ∑ i, w i j = right j) ∧ (∑ i, ∑ j, w i j) = mass := by
  dsimp only
  have rows (i : L) : (∑ j, left i * right j / mass) = left i := by
    rw [← Finset.sum_div,← Finset.mul_sum,right_total,mul_div_cancel_right₀ _ pos.ne']
  have cols (j : R) : (∑ i, left i * right j / mass) = right j := by
    rw [← Finset.sum_div,← Finset.sum_mul,left_total,mul_comm,mul_div_cancel_right₀ _ pos.ne']
  exact ⟨fun i j => div_nonneg (mul_nonneg (left_nn i) (right_nn j)) pos.le,
    rows,cols,by simpa only [rows] using left_total⟩

end Multiflow.DoubleClique.CutParity.Recovery
