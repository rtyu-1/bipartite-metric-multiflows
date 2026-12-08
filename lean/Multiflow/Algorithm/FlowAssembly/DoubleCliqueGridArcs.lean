import Multiflow.Optimization.Pricing.DoubleCliqueRawPriceProgress
import Multiflow.Existence.Reassembly.DoubleCliqueLeakDecomposition
import Multiflow.Optimization.Pricing.DoubleCliqueRowDualGap

/-! Quantize signed physical edge flows on one graph-bounded grid, by comparisons.
Every edge has two ends, including a loop, so the perturbation of the total
ordinary imbalance can be bounded before summing over coordinates. -/
namespace Multiflow.DoubleClique.OptimizedPricing.GridArcs

open SparseNewton SparseNewton.RowDual
open RawPriceProgress (floorBits floorBits_spec)
variable {n m : ℕ}

def denominator (G : Network n m) : ℕ := 32 * (1 + k n m * (G.nE + 1))

theorem denominator_pos (G : Network n m) : 0 < denominator G := by
  unfold denominator
  positivity

/-- The sign comparison and all dyadic comparisons, together with the signed
integer numerator. The search reads the rational input through ordered-field operations. -/
def quantize (K U : ℕ) (x : ℚ) : ℤ × ℕ :=
  let bits := (K*(U+1)).log2 + 1
  if x < 0 then
    let p := floorBits bits ((K : ℚ)*(-x))
    (-(p.1 : ℤ), p.2 + 1)
  else
    let p := floorBits bits ((K : ℚ)*x)
    ((p.1 : ℤ), p.2 + 1)

def rounded (K U : ℕ) (x : ℚ) : ℚ := ((quantize K U x).1 : ℚ) / K

private theorem magnitude (K U : ℕ) (x : ℚ) (nn : 0 ≤ x) (cap : x ≤ U+1) :
    let p := floorBits ((K*(U+1)).log2+1) ((K : ℚ)*x)
    (p.1 : ℚ) ≤ K*x ∧ K*x < (p.1 : ℚ)+1 ∧ p.2 = (K*(U+1)).log2+1 := by
  have top : (↑(K*(U+1)) : ℚ) < (2 : ℚ)^((K*(U+1)).log2+1) := by
    exact_mod_cast (@Nat.lt_log2_self (K*(U+1)))
  have hi := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℚ) K)
  push_cast at top
  exact floorBits_spec _ _ (mul_nonneg (Nat.cast_nonneg _) nn) (hi.trans_lt top)

theorem quantize_spec (K U : ℕ) (x : ℚ) (positive : 0<K) (cap : |x| ≤ U+1) :
    |rounded K U x| ≤ |x| ∧ |x - rounded K U x| < 1/(K : ℚ) ∧
    (quantize K U x).2 = (K*(U+1)).log2+2 := by
  have hp : (0 : ℚ) < K := by exact_mod_cast positive
  by_cases neg : x < 0
  · let p := floorBits ((K*(U+1)).log2+1) ((K : ℚ)*(-x))
    have h := magnitude K U (-x) (by linarith) (by rwa [abs_of_neg neg] at cap)
    change (p.1 : ℚ) ≤ K*(-x) ∧ K*(-x) < (p.1 : ℚ)+1 ∧ _ at h
    have hn : (0 : ℚ) ≤ p.1 := Nat.cast_nonneg _
    have value : rounded K U x = -((p.1 : ℚ) / K) := by
      simp [rounded,quantize,neg,p,neg_div]
    have hle : (p.1 : ℚ)/K ≤ -x := (div_le_iff₀ hp).2 (by linarith only [h.1])
    have hlt : -x - (p.1 : ℚ)/K < 1/(K : ℚ) := by
      rw [lt_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
      linarith only [h.2.1]
    rw [value,abs_neg,abs_of_nonneg (div_nonneg hn hp.le),abs_of_neg neg,
      abs_of_nonpos (by linarith only [hle] : x - -((p.1 : ℚ)/K) ≤ 0)]
    exact ⟨hle,by linarith only [hlt],by simpa [quantize,neg,p] using h.2.2⟩
  · let p := floorBits ((K*(U+1)).log2+1) ((K : ℚ)*x)
    have nz := le_of_not_gt neg
    have h := magnitude K U x nz (by rwa [abs_of_nonneg nz] at cap)
    change (p.1 : ℚ) ≤ K*x ∧ K*x < (p.1 : ℚ)+1 ∧ _ at h
    have hn : (0 : ℚ) ≤ p.1 := Nat.cast_nonneg _
    have value : rounded K U x = (p.1 : ℚ)/K := by simp [rounded,quantize,neg,p]
    have hle : (p.1 : ℚ)/K ≤ x := (div_le_iff₀ hp).2 (by linarith only [h.1])
    rw [value,abs_of_nonneg (div_nonneg hn hp.le),abs_of_nonneg nz,abs_of_nonneg (sub_nonneg.mpr hle)]
    refine ⟨hle,?_,by simpa [quantize,neg,p] using h.2.2⟩
    rw [lt_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [h.2.1]

variable (G : Network n m) (K U : ℕ)
abbrev Flow (G : Network n m) := Coordinate n m → Fin G.nE → ℚ

def grid (z : Flow G) : Flow G := fun i e => rounded K U (z i e)

def objective (z : Flow G) : ℚ :=
  ∑ i, ∑ e, (terminalPotential (G:=G) i (G.edge e).2 -
    terminalPotential (G:=G) i (G.edge e).1) * z i e

def ordinary (z : Flow G) : ℚ :=
  ∑ i, ∑ v, if fixed G v then 0 else |LeakDecomposition.imbalance G (z i) v|

theorem load_le (z : Flow G) (hK : 0<K) (cap : ∀ i e, |z i e| ≤ U+1) (e) :
    ∑ i, |grid G K U z i e| ≤ ∑ i, |z i e| :=
  Finset.sum_le_sum fun i _ => (quantize_spec K U (z i e) hK (cap i e)).1

private theorem coordinate_card : Fintype.card (Coordinate n m) = k n m :=
  (Fintype.card_congr (number (n:=n) (m:=m))).trans (Fintype.card_fin _)

/-- Aggregate the returned comparison counts over the full physical table. -/
theorem total_comparisons (z : Flow G) (hK : 0<K) (cap : ∀ i e, |z i e| ≤ U+1) :
    ∑ i, ∑ e, (quantize K U (z i e)).2 = k n m * G.nE * ((K*(U+1)).log2+2) := by
  have eq (i e) := (quantize_spec K U (z i e) hK (cap i e)).2.2
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,coordinate_card,
    nsmul_eq_mul,Nat.mul_assoc,Nat.cast_id]

theorem quantize_length (K U : ℕ) (x : ℚ) (hK : 0<K) (cap : |x| ≤ U+1) :
    (quantize K U x).2 ≤ Nat.clog 2 (K*(U+1))+2 := by
  rw [(quantize_spec K U x hK cap).2.2,Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_le_clog ..) 2

private theorem edge_potential (i : Coordinate n m) (e : Fin G.nE) :
    |terminalPotential (G:=G) i (G.edge e).2 - terminalPotential (G:=G) i (G.edge e).1| ≤ 2 := by
  have h := (start_margin G).2.2 i e
  have hz : |startPotential G i (G.edge e).1-startPotential G i (G.edge e).2| ≤ 2 := by omega
  rw [abs_sub_comm]
  unfold terminalPotential
  exact_mod_cast hz

private theorem sum_bound (x : Flow G) (q : ℚ) (h : ∀ i e, x i e ≤ q) :
    ∑ i, ∑ e, x i e ≤ (k n m : ℚ)*G.nE*q := by
  calc
    _ ≤ ∑ _ : Coordinate n m, ∑ _ : Fin G.nE, q :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => h i e
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,coordinate_card,nsmul_eq_mul]; ring

theorem objective_loss (z : Flow G) (hK : 0<K) (cap : ∀ i e, |z i e| ≤ U+1) :
    objective G z ≤ objective G (grid G K U z) + 2*(k n m : ℚ)*G.nE/K := by
  let d := fun (i : Coordinate n m) (e : Fin G.nE) => terminalPotential (G:=G) i (G.edge e).2 -
    terminalPotential (G:=G) i (G.edge e).1
  have b (i) (e) : d i e*(z i e - grid G K U z i e) ≤ 2*(1/(K : ℚ)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (edge_potential G i e) (quantize_spec K U _ hK (cap i e)).2.1.le
      (abs_nonneg _) (by norm_num)
  have total := sum_bound G (fun i e => d i e*(z i e-grid G K U z i e)) _ b
  simp only [mul_sub,Finset.sum_sub_distrib] at total
  change (∑ i, ∑ e, d i e*z i e) ≤ (∑ i, ∑ e, d i e*grid G K U z i e)+_
  rw [show (k n m : ℚ)*G.nE*(2*(1/(K:ℚ))) = 2*(k n m : ℚ)*G.nE/K by ring] at total
  linarith only [total]

private def endCost (e : Fin G.nE) (v : Fin G.nV) (a : ℚ) : ℚ :=
  (if (G.edge e).2 = v then |a| else 0) + (if (G.edge e).1 = v then |a| else 0)

private theorem endCost_nonneg (e : Fin G.nE) (v : Fin G.nV) (a : ℚ) : 0 ≤ endCost G e v a := by
  unfold endCost
  positivity

private theorem incidence (e : Fin G.nE) (v : Fin G.nV) (a : ℚ) :
    |((if (G.edge e).2 = v then (1:ℚ) else 0) -
      (if (G.edge e).1 = v then 1 else 0))*a| ≤ endCost G e v a := by
  by_cases h : (G.edge e).2 = v <;> by_cases t : (G.edge e).1 = v <;>
    simp [endCost,h,t]

private theorem imbalance_diff (x y : Fin G.nE → ℚ) (v) :
    |LeakDecomposition.imbalance G x v-LeakDecomposition.imbalance G y v| ≤
      ∑ e, endCost G e v (x e-y e) := by
  unfold LeakDecomposition.imbalance
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => incidence G e v _)

private theorem axis_ordinary (x y : Fin G.nE → ℚ) :
    (∑ v, if fixed G v then 0 else |LeakDecomposition.imbalance G x v|) ≤
      (∑ v, if fixed G v then 0 else |LeakDecomposition.imbalance G y v|) + ∑ e, 2*|x e-y e| := by
  have one (v) : (if fixed G v then 0 else |LeakDecomposition.imbalance G x v|) ≤
      (if fixed G v then 0 else |LeakDecomposition.imbalance G y v|) + ∑ e, endCost G e v (x e-y e) := by
    split
    · simp only [zero_add]
      exact Finset.sum_nonneg fun e _ => endCost_nonneg G e v _
    · have h := abs_add_le (LeakDecomposition.imbalance G x v-LeakDecomposition.imbalance G y v)
        (LeakDecomposition.imbalance G y v)
      rw [sub_add_cancel] at h
      linarith only [h,imbalance_diff G x y v]
  have all := Finset.sum_le_sum (s:=Finset.univ) fun v _ => one v
  rw [Finset.sum_add_distrib,Finset.sum_comm (f:=fun v e => endCost G e v (x e-y e))] at all
  simpa [endCost,Finset.sum_add_distrib,two_mul] using all

theorem ordinary_loss (z : Flow G) (hK : 0<K) (cap : ∀ i e, |z i e| ≤ U+1) :
    ordinary G (grid G K U z) ≤ ordinary G z + 2*(k n m : ℚ)*G.nE/K := by
  have a := Finset.sum_le_sum (s:=Finset.univ) fun i _ => axis_ordinary G (grid G K U z i) (z i)
  rw [Finset.sum_add_distrib] at a
  have b (i e) : 2*|grid G K U z i e-z i e| ≤ 2*(1/(K : ℚ)) := by
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (quantize_spec K U _ hK (cap i e)).2.1.le (by norm_num)
  have t := sum_bound G _ _ b
  unfold ordinary
  rw [show (k n m : ℚ)*G.nE*(2*(1/(K:ℚ))) = 2*(k n m : ℚ)*G.nE/K by ring] at t
  linarith only [a,t]

/-- Twice the combined terminal and ordinary loss is strictly below one half. -/
theorem doubled_loss_lt_half :
    2*(2*(k n m : ℚ)*G.nE/denominator G + 2*(k n m : ℚ)*G.nE/denominator G) < 1/2 := by
  have hp : (0 : ℚ) < denominator G := by exact_mod_cast denominator_pos G
  rw [←add_div,←mul_div_assoc,div_lt_iff₀ hp]
  unfold denominator
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℚ) (k n m), Nat.cast_nonneg (α:=ℚ) G.nE,
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) (k n m)) (Nat.cast_nonneg (α:=ℚ) G.nE)]

end Multiflow.DoubleClique.OptimizedPricing.GridArcs
