import Multiflow.Optimization.Pricing.DoubleCliqueSparseValue

/-! The capped support LP of Lemma B.5. The original binary-coordinate
rows are reused unchanged. Each candidate adds one reward variable, two
box inequalities, and one inequality involving only its own edge length. -/
namespace Multiflow.DoubleClique.ConstantCover
open Island Island.EdgePriceQuery Island.BatchPriceQuery OptimizedPricing
open AlgorithmArithmeticSparse OptimizedPricing.SparseNewton OptimizedPricing.SparseValue
variable {n m : ℕ} {G : Network n m}

/-- Physical lengths are doubled here, as in the integer-valued labeling bill. -/
def doubled (x : Vec (dim G)) (e : Fin G.nE) : ℚ := 2 * length G x e

def penalty (k : ℕ) : ℚ := 128 * ((k : ℚ) + 1)^3

structure Point (G : Network n m) (U : Finset (Fin G.nE)) where
  x : Vec (dim G)
  z : U → ℚ

def Feasible {U : Finset (Fin G.nE)} (a : Point G U) : Prop :=
  (∀ r ∈ rows G, 0 ≤ slack r a.x) ∧
  ∀ e : U, 0 ≤ a.z e ∧ a.z e ≤ 1 ∧ a.z e ≤ U.card * doubled a.x e

def rawCost (c : Fin G.nE → ℕ) (x : Vec (dim G)) : ℚ :=
  ∑ e, (c e : ℚ) * doubled x e

def objective (c : Fin G.nE → ℕ) {U : Finset (Fin G.nE)} (a : Point G U) : ℚ :=
  8 * ((∑ e, a.z e) - penalty U.card * rawCost c a.x)

/-- The ordinary strict additive-one accuracy contract for this maximization LP. -/
def GapOne (c : Fin G.nE → ℕ) {U : Finset (Fin G.nE)} (a : Point G U) : Prop :=
  ∀ b : Point G U, Feasible b → objective c b < objective c a + 1

private def meanVec {ι : Type*} [Fintype ι] {d : ℕ} (v : ι → Vec d) : Vec d :=
  Vector.ofFn fun j => (∑ i, (v i)[j.val]) / (Fintype.card ι : ℚ)

private theorem row_mean {ι : Type*} [Fintype ι] {d : ℕ} (v : ι → Vec d) (r : Terms d) :
    rowDot r (meanVec v) = (∑ i, rowDot r (v i)) / (Fintype.card ι : ℚ) := by
  simp only [rowDot_eq, meanVec, Vector.getElem_ofFn, mul_div_assoc', Finset.mul_sum,
    div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_mul]

private theorem mean_feasible {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → Vec (dim G))
    (h : ∀ i r, r ∈ rows G → 0 ≤ slack r (v i)) :
    ∀ r ∈ rows G, 0 ≤ slack r (meanVec v) := by
  intro r hr
  have pos : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold slack
  rw [row_mean]
  apply sub_nonneg.mpr
  apply (le_div_iff₀ pos).2
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => sub_nonneg.mp (h i r hr))
  simpa [mul_comm] using le

private theorem len_compare (hn : 0<n) (f : Pinned G) (e : Fin G.nE) :
    doubled (comparison hn f) e = edgeLength f e := by
  simp [doubled,comparison]; ring

private theorem len_mean {ι : Type*} [Fintype ι] (v : ι → Vec (dim G)) (e : Fin G.nE) :
    doubled (meanVec v) e = (∑ i, doubled (v i) e) / (Fintype.card ι : ℚ) := by
  simp [doubled,length,meanVec,Finset.mul_sum,mul_div_assoc']

private theorem cost_compare (hn : 0<n) (c : Fin G.nE → ℕ) (f : Pinned G) :
    rawCost c (comparison hn f) = bill c f := by
  simp [rawCost,bill,len_compare]

private theorem cost_mean {ι : Type*} [Fintype ι] (c : Fin G.nE → ℕ) (v : ι → Vec (dim G)) :
    rawCost c (meanVec v) = (∑ i, rawCost c (v i)) / (Fintype.card ι : ℚ) := by
  simp only [rawCost,len_mean,mul_div_assoc',Finset.mul_sum,div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_mul]

open private mem_support from Multiflow.Optimization.Pricing.DoubleCliqueBatchPriceQuery in
/-- An LP comparison point earns the full cardinality of the true support
at the exact minimum bill. It is used only in the correctness proof. -/
theorem comparison_point (hn : 0<n) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE))
    {f₀ : Pinned G} (optimal : f₀ ∈ minimizers G c) :
    ∃ a : Point G U, Feasible a ∧ rawCost c a.x = bill c f₀ ∧
      ∑ e, a.z e = ((support c U).card : ℚ) := by
  classical
  by_cases empty : U = ∅
  · subst U
    refine ⟨⟨comparison hn f₀, fun _ => 0⟩, ⟨comparison_feasible hn f₀,?_⟩,
      cost_compare hn c f₀,?_⟩
    · intro e; exact False.elim (Finset.not_mem_empty _ e.2)
    · simp [support]
  haveI : Nonempty (↑U) := (Finset.nonempty_iff_ne_empty.mpr empty).to_subtype
  let F := support c U
  have sel (e : U) : ∃ f : Pinned G, f ∈ minimizers G c ∧ (e.val ∈ F → 0 < edgeLength f e) := by
    by_cases he : e.val ∈ F
    · obtain ⟨f,hm,hf⟩ := (mem_support c e).mp ((Finset.mem_filter.mp he).2)
      exact ⟨f,hm,fun _ => hf⟩
    · exact ⟨f₀,optimal,fun h => (he h).elim⟩
  choose f hm hf using sel
  let v (e : U) := comparison hn (f e)
  let a : Point G U := ⟨meanVec v, fun e => if e.val ∈ F then 1 else 0⟩
  have pos : (0:ℚ) < U.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  refine ⟨a,⟨mean_feasible v (fun e => comparison_feasible hn (f e)),?_⟩,?_,?_⟩
  · intro e
    change 0 ≤ (if e.val ∈ F then (1:ℚ) else 0) ∧ _ ∧ _ ≤ U.card * doubled (meanVec v) e
    rw [len_mean,Fintype.card_coe,show (U.card:ℚ) * ((∑ i, doubled (v i) e) / U.card) = ∑ i, doubled (v i) e by field_simp]
    simp only [v,len_compare]
    by_cases h : e.val ∈ F
    · have h1 : (1 : ℚ) ≤ edgeLength (f e) e := by exact_mod_cast hf e h
      have h2 := Finset.single_le_sum (s:=Finset.univ)
        (fun (i : U) _ => Nat.cast_nonneg (α:=ℚ) (edgeLength (f i) e)) (Finset.mem_univ e)
      simpa [a,h] using h1.trans h2
    · simp [a,h,Finset.sum_nonneg fun (i : U) _ => Nat.cast_nonneg (α:=ℚ) (edgeLength (f i) e)]
  · change rawCost c (meanVec v) = _
    rw [cost_mean]
    have b (e : U) : rawCost c (v e) = (bill c f₀ : ℚ) := by
      change rawCost c (comparison hn (f e)) = _
      rw [cost_compare]
      exact_mod_cast le_antisymm ((minimum_iff c _).1 (hm e) f₀) ((minimum_iff c _).1 optimal (f e))
    simp [b]; field_simp
  · change (∑ e : U, if e.val ∈ F then (1:ℚ) else 0) = _
    rw [Finset.sum_coe_sort U (fun e : Fin G.nE => if e ∈ F then (1:ℚ) else 0)]
    have h : U.filter (· ∈ F) = F := by
      ext e; simp [F,support]
    rw [← Finset.sum_filter]; simp only [h,Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

end Multiflow.DoubleClique.ConstantCover
