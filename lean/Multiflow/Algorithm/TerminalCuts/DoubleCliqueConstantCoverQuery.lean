import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCover

/-! The cover oracle uses a strict additive-one accuracy contract. Feasible
rational answers exist for every input, including an empty candidate set. -/
namespace Multiflow.DoubleClique.ConstantCover
open Island Island.EdgePriceQuery Island.BatchPriceQuery OptimizedPricing
open OptimizedPricing.SparseValue
variable {n m : ℕ} {G : Network n m}

abbrev Answer (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) :=
  { a : Point G U // Feasible a ∧ GapOne c a }

theorem answer_exists (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) :
    Nonempty (Answer c U) := by
  let S : Set ℝ := {v | ∃ a : Point G U, Feasible a ∧ v = (objective c a : ℝ)}
  obtain ⟨b,hb,_,_⟩ := comparison_point hn c U (BoundedQuery.labels_minimize hn hm c)
  have inhabited : S.Nonempty := ⟨_,b,hb,rfl⟩
  have bounded : BddAbove S := by
    refine ⟨8 * (U.card : ℝ),?_⟩
    rintro _ ⟨a,ok,rfl⟩
    have bounds : ∑ e, a.z e ≤ (U.card : ℚ) := by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => (ok.2 e).2.1)
    have nn (e : Fin G.nE) : 0 ≤ SparseNewton.length G a.x e := by
      have h := (readPrices a.x ok.1).feasible.1 e
      change (0:ℝ) ≤ (SparseNewton.length G a.x e : ℝ) at h
      exact_mod_cast h
    have nnCost : 0 ≤ rawCost c a.x := Finset.sum_nonneg fun e _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (nn e))
    have nnPenalty : 0 ≤ penalty U.card := by unfold penalty; positivity
    have h : objective c a ≤ 8 * (U.card : ℚ) := by
      unfold objective; linarith only [bounds,mul_nonneg nnPenalty nnCost]
    exact_mod_cast h
  obtain ⟨v,⟨a,ok,rfl⟩,lo⟩ := exists_lt_of_lt_csSup inhabited (show sSup S - 1 < sSup S by linarith)
  refine ⟨⟨a,ok,?_⟩⟩
  intro x hx
  have up := le_csSup bounded (show (objective c x : ℝ) ∈ S from ⟨x,hx,rfl⟩)
  exact_mod_cast (show (objective c x : ℝ) < (objective c a : ℝ) + 1 by linarith)

/-- One invocation supplies the price vector for every subsequent threshold. -/
def run (solve : ∀ (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)), Answer c U)
    (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) : List (Pinned G) :=
  let a := solve c U
  sweep (readPrices a.val.x a.property.1.1) hn hm c

theorem run_correct (solve : ∀ (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)), Answer c U)
    (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE))
    (live : ∀ e ∈ U, 0 < c e) :
    let fs := run solve hn hm c U
    fs.length ≤ 2 * G.nV + 1 ∧ fs ≠ [] ∧ (∀ f ∈ fs, f ∈ minimizers G c) ∧
      ∀ e ∈ U, (e ∈ support c U ↔ ∃ f ∈ fs, 0 < edgeLength f e) :=
  ⟨sweep_length ..,sweep_correct hn hm c U live _ (solve c U).property.1 (solve c U).property.2⟩

end Multiflow.DoubleClique.ConstantCover
