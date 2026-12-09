import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! Arithmetic-operation bounds for the two precisions in the sparse value
query lemma. The scale is found by rational comparisons and doubling, so the
cost depends on the magnitude of the input, even for unreduced input budgets
or rational objectives of very small magnitude. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.ValueQuery

open Multiflow.AlgorithmArithmeticSparse
open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.pairing_scale
  from Multiflow.Optimization.Pricing.DoubleCliqueSparseGap
open private Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.size_bounds
  Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.log_monomial
  from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget
variable {n m d : ℕ}

def normOne (h : Vec d) : ℚ := ∑ i : Fin d, |h[i.val]|

/-- This ceiling is a parameter of the bound, not an arithmetic primitive
used by the query. -/
def magnitude (h : Vec d) (ε : ℚ) : ℕ := ⌈(1+normOne h)/ε⌉₊

private def upper (z : ℚ) (a : ℕ) (ha : 0 < a) : Work ℕ :=
  if stop : z ≤ (a : ℚ) then ⟨a,1⟩ else
    let next := upper z (a+a) (by omega)
    ⟨next.value,next.ops+2⟩
termination_by ⌈z⌉₊-a
decreasing_by
  have lt : a < ⌈z⌉₊ := (Nat.lt_ceil).2 (lt_of_not_ge stop)
  omega

private theorem upper_spec (z : ℚ) (j a : ℕ) (ha : 0 < a)
    (cap : z ≤ ((a*2^j : ℕ) : ℚ)) :
    z ≤ ((upper z a ha).value : ℚ) ∧ (upper z a ha).value ≤ a*2^j ∧
    (upper z a ha).ops ≤ 2*j+1 := by
  induction j generalizing a with
  | zero =>
    simp only [pow_zero,mul_one] at cap ⊢
    rw [upper, dif_pos cap]
    exact ⟨cap,le_rfl,by simp⟩
  | succ j ih =>
    rw [upper]
    split
    · rename_i stop
      exact ⟨stop,by simpa using Nat.mul_le_mul_left a (Nat.one_le_pow (j+1) 2 (by decide)),by simp⟩
    · have eqn : (a+a)*2^j = a*2^(j+1) := by rw [pow_succ]; ring
      obtain ⟨lo,hi,ops⟩ := ih (a+a) (by omega) (by simpa [eqn] using cap)
      exact ⟨lo,hi.trans_eq eqn,by dsimp; omega⟩

private def parameter (h : Vec d) (ε : ℚ) := upper ((1+normOne h)/ε) 1 (by decide)

private theorem parameter_spec (h : Vec d) (ε : ℚ) :
    (1+normOne h)/ε ≤ ((parameter h ε).value : ℚ) ∧
    (parameter h ε).value ≤ 2^Nat.clog 2 (magnitude h ε) ∧
    (parameter h ε).ops ≤ 2*Nat.clog 2 (magnitude h ε)+1 := by
  let M := magnitude h ε
  have mc : (1+normOne h)/ε ≤ (M:ℚ) := Nat.le_ceil _
  have cap : M ≤ 2^Nat.clog 2 M := Nat.le_pow_clog (by decide : 1<2) M
  have rr : (1+normOne h)/ε ≤ ((2^Nat.clog 2 M : ℕ):ℚ) := mc.trans (by exact_mod_cast cap)
  simpa only [parameter,one_mul,M] using
    upper_spec ((1+normOne h)/ε) (Nat.clog 2 M) 1 (by decide) (by simpa using rr)

private def allowance (d U : ℕ) := 256*(1+d*(2*U)^2)

private theorem scaled_budget (h : Vec d) {ε : ℚ} (pos : 0 < ε) :
    Newton.Schedule.budget (Newton.scale ε⁻¹ h) ≤ (allowance d (parameter h ε).value : ℕ) := by
  let U := (parameter h ε).value
  let p := Newton.scale ε⁻¹ h
  have up : (1+normOne h)/ε ≤ (U:ℚ) := (parameter_spec h ε).1
  have term (i : Fin d) : |h[i.val]| ≤ normOne h :=
    Finset.single_le_sum (f := fun j : Fin d => |h[j.val]|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have single (i : Fin d) : |p[i.val]| ≤ (2*U:ℕ) := by
    simp only [p,Newton.scale,Vector.getElem_ofFn,abs_mul,abs_inv,abs_of_pos pos]
    rw [mul_comm,← div_eq_mul_inv]
    have hle := (div_le_div_iff_of_pos_right pos).2 (by linarith [term i] : |h[i.val]| ≤ 1+normOne h)
    push_cast
    have : (0:ℚ) ≤ U := by positivity
    linarith
  have termSq (i : Fin d) : p[i.val]*p[i.val] ≤ (((2*U:ℕ):ℚ))^2 := by
    calc
      p[i.val]*p[i.val] = |p[i.val]|^2 := by rw [sq_abs,pow_two]
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (single i) 2
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin d) _ => termSq i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  change 256*(1+pairing p p) ≤ ((256*(1+d*(2*U)^2):ℕ):ℚ)
  unfold pairing
  push_cast at sum ⊢
  linarith

/-- Scan the objective, find the integer scaling allowance, build the sparse
rows, solve, and evaluate the original objective. The linear charge includes
absolute values, sums, the scaling and final dot product. -/
def solve (G : Network n m) (h : Vec (dim G)) (ε : ℚ) : Work (Vec (dim G) × ℚ) :=
  let scale := parameter h ε
  let point := Prepared.pricePoint G (Newton.scale ε⁻¹ h) (allowance (dim G) scale.value)
  ⟨(point.value,pairing point.value h),point.ops+scale.ops+7*dim G+16⟩

theorem solve_half (G : Network n m) (h : Vec (dim G)) {ε : ℚ} (pos : 0 < ε) :
    let z := (solve G h ε).value
    Barrier.interior G z.1 ∧ z.2 = pairing z.1 h ∧
    ∀ w, (∀ r ∈ rows G, 0 ≤ slack r w) → z.2 - pairing w h < ε/2 := by
  let B := allowance (dim G) (parameter h ε).value
  let p := Newton.scale ε⁻¹ h
  obtain ⟨inter,near⟩ := Barrier.Schedule.pricePoint_gap G p B (scaled_budget h pos)
  simp only [solve,Prepared.pricePoint_value]
  refine ⟨inter,True.intro,?_⟩
  intro w hw
  specialize near w hw
  dsimp only [p] at near
  rw [Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.pairing_scale,Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.pairing_scale,← mul_sub,mul_comm,← div_eq_mul_inv] at near
  have := (div_lt_iff₀ pos).mp near
  linarith

theorem solve_spec (G : Network n m) (h : Vec (dim G)) {ε : ℚ} (pos : 0 < ε) :
    let z := (solve G h ε).value
    Barrier.interior G z.1 ∧ z.2 = pairing z.1 h ∧
    ∀ w, (∀ r ∈ rows G, 0 ≤ slack r w) → z.2 - pairing w h < ε := by
  obtain ⟨inter,value,bound⟩ := solve_half G h pos
  exact ⟨inter,value,fun w hw => (bound w hw).trans (by linarith)⟩

/-- Uniform magnitude-sensitive count, including compilation, budget search
and evaluation at the returned primal point. -/
theorem solve_ops (G : Network n m) (h : Vec (dim G)) (ε : ℚ) :
    let D := QueryBudget.graphSize G
    (solve G h ε).ops ≤
      1300040*D^2*(D.sqrt+1)*(2+Nat.clog 2 D+Nat.clog 2 (magnitude h ε)) := by
  let D := QueryBudget.graphSize G
  let j := Nat.clog 2 (magnitude h ε)
  let L := 2+Nat.clog 2 D+j
  let A := D^2*(D.sqrt+1)
  let U := (parameter h ε).value
  have logU : Nat.clog 2 (U+1) ≤ j+1 := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
    have p : 1 ≤ 2^j := Nat.one_le_pow j 2 (by decide)
    have cap : U ≤ 2^j := (parameter_spec h ε).2.1
    rw [pow_succ]
    omega
  have logL : QueryBudget.logFactor D U ≤ L := by dsimp [L,QueryBudget.logFactor]; omega
  let point := Prepared.pricePoint G (Newton.scale ε⁻¹ h) (allowance (dim G) U)
  have cost : point.ops ≤ 1300000*A*L := by
    have k := Prepared.pricePoint_bound G (Newton.scale ε⁻¹ h) U (allowance (dim G) U) le_rfl
    change point.ops ≤ _ at k
    calc
      _ ≤ _ := k
      _ ≤ 1300000*D^2*(D.sqrt+1)*L := Nat.mul_le_mul_left _ logL
      _ = _ := by dsimp [A]; ring
  have dpos : 1 ≤ D := (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.size_bounds G).1
  have dsz : dim G ≤ D := (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.size_bounds G).2.1
  have sq : D ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_left D dpos
  have hA : D^2 ≤ A := by
    simpa [A] using Nat.mul_le_mul_left (D^2) (show 1 ≤ D.sqrt+1 by omega)
  have dA : dim G ≤ A := dsz.trans (sq.trans hA)
  have Apos : 1 ≤ A := dpos.trans (sq.trans hA)
  have Lpos : 1 ≤ L := by dsimp [L]; omega
  have AL : A ≤ A*L := by simpa using Nat.mul_le_mul_left A Lpos
  have LL : L ≤ A*L := by simpa using Nat.mul_le_mul_right L Apos
  have jL : j ≤ L := by dsimp [L]; omega
  have scan : (parameter h ε).ops ≤ 2*j+1 := (parameter_spec h ε).2.2
  change point.ops+(parameter h ε).ops+7*dim G+16 ≤ 1300040*D^2*(D.sqrt+1)*L
  calc
    _ ≤ 1300040*(A*L) := by rw [Nat.mul_assoc] at cost; omega
    _ = _ := by dsimp [A]; ring

/-- If the objective norm and inverse accuracy have polynomial magnitude in
D, the operation count is O(D²(sqrt D+1)(1+log D)). -/
theorem polynomial_precision (G : Network n m) (h : Vec (dim G)) (ε : ℚ) (a b : ℕ)
    (cap : magnitude h ε ≤ 2^a*(QueryBudget.graphSize G)^b) :
    let D := QueryBudget.graphSize G
    (solve G h ε).ops ≤ 1300040*D^2*(D.sqrt+1)*(a+b+3)*(1+Nat.clog 2 D) := by
  let D := QueryBudget.graphSize G
  have lg  := Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.log_monomial (magnitude h ε) D 1 a b 0 (by simpa [D] using cap)
  simp only [Nat.zero_mul,Nat.add_zero] at lg
  have bound : 2+Nat.clog 2 D+Nat.clog 2 (magnitude h ε) ≤ (a+b+3)*(1+Nat.clog 2 D) := by
    nlinarith only [lg,Nat.zero_le (a*Nat.clog 2 D),Nat.zero_le b,Nat.zero_le (Nat.clog 2 D)]
  exact (solve_ops G h ε).trans ((Nat.mul_le_mul_left _ bound).trans_eq (by ring))

/-- A soft-linear upper bound on the logarithm of the required magnitude
gives O(D³(sqrt D+1) polylog D) rational arithmetic operations. -/
theorem high_precision (G : Network n m) (h : Vec (dim G)) (ε : ℚ) (a b : ℕ)
    (cap : Nat.clog 2 (magnitude h ε) ≤
      a*QueryBudget.graphSize G*(1+Nat.clog 2 (QueryBudget.graphSize G))^b) :
    let D := QueryBudget.graphSize G
    (solve G h ε).ops ≤ 1300040*D^3*(D.sqrt+1)*(a+2)*(1+Nat.clog 2 D)^(b+1) := by
  let D := QueryBudget.graphSize G
  let L := 1+Nat.clog 2 D
  have dpos : 1 ≤ D := (Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget.size_bounds G).1
  have lpos : 1 ≤ L := by dsimp [L]; omega
  have ppos : 1 ≤ L^b := Nat.one_le_pow b L lpos
  have pl : L^b ≤ L^(b+1) := by rw [pow_succ]; simpa using Nat.mul_le_mul_left (L^b) lpos
  have ll : L ≤ D*L^(b+1) := by
    have lp : L ≤ L^(b+1) := by rw [pow_succ]; simpa using Nat.mul_le_mul_right L ppos
    exact lp.trans (by simpa using Nat.mul_le_mul_right (L^(b+1)) dpos)
  have main := Nat.mul_le_mul_left (a*D) pl
  change Nat.clog 2 (magnitude h ε) ≤ a*D*L^b at cap
  have bound : 2+Nat.clog 2 D+Nat.clog 2 (magnitude h ε) ≤ (a+2)*D*L^(b+1) := by
    have base : 2+Nat.clog 2 D ≤ 2*L := by dsimp [L]; omega
    calc
      _ ≤ 2*L + a*D*L^(b+1) := Nat.add_le_add base (cap.trans main)
      _ ≤ 2*(D*L^(b+1)) + a*D*L^(b+1) := Nat.add_le_add_right (Nat.mul_le_mul_left 2 ll) _
      _ = _ := by ring
  exact (solve_ops G h ε).trans ((Nat.mul_le_mul_left _ bound).trans_eq (by dsimp [L,D]; ring))

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.ValueQuery
