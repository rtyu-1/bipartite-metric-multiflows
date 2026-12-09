import Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
import Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize

/-! The price projector stores a residual together with its signed coefficients
in the original physical columns. At each independent prefix, all those
rationals have the same possible denominator: the Gram determinant of the
original columns. A path column is zero or one, and a slack column is twice
a unit vector. The size bound therefore depends on the edge count and on
the bit length of the target, independently of earlier projection steps. -/
namespace Multiflow.DoubleClique.ProjectionGramBits

open Multiflow.AlgorithmArithmeticCG CapacityRays RawPriceProgress Matrix Submodule
open RawPriceProjection
open private Decomp dot expand Frame frame applyFrame from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private of_rep from Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize
open private inner_height det_pow from Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGHeight

variable {n m : ℕ} {G : Network n m}

private def cols (rs : List (Ray G)) (i : Fin rs.length) : ZVec G.nE :=
  fun e => ((rs.get i).column e : ℤ)

private theorem col_eq (rs : List (Ray G)) (i : Fin rs.length) :
    castVec (cols rs i) = column (rs.get i) := by
  funext e
  simp [castVec,cols,column]

theorem column_le_two (r : Ray G) (e : Fin G.nE) : r.column e ≤ 2 := by
  cases r <;> simp only [Ray.column] <;> split <;> decide

private theorem decomposition (rs : List (Ray G))
    (li : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)))
    (u : ZVec G.nE) (p : Decomp rs (castVec u)) :
    let T := gram 1 (cols rs)
    let b := cramer T (moments u (cols rs))
    T.det ≠ 0 ∧ (∀ i : Fin rs.length, (T.det:ℚ)*(Decomp.coeff p)[i] = (b i:ℚ)) ∧
    ∀ e : Fin G.nE, (T.det:ℚ)*(Decomp.residual p)[e] = (T.det*u e - numerator 1 u (cols rs) e : ℤ) := by
  let X := cols rs
  let T := gram 1 X
  let b := cramer T (moments u X)
  let a := fun i : Fin rs.length => (Decomp.coeff p)[i]
  let y := ∑ i, a i • castVec (X i)
  have val (e : Fin G.nE) : y e = expand rs a e := by
    simp only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X,col_eq,expand]
  have residual (e : Fin G.nE) : castVec u e - y e = (Decomp.residual p)[e] := by
    rw [val]
    have h := Decomp.split p e
    change castVec u e = (Decomp.residual p)[e] + expand rs a e at h
    linarith only [h]
  have ind : LinearIndependent ℚ (fun i => castVec (X i)) := by simpa only [X,col_eq] using li
  have pos : SPD (LinearMap.id : Operator G.nE) := by
    refine ⟨fun _ _ => rfl,fun v hv => lt_of_le_of_ne ?_ (Ne.symm (fun h => hv ((norm_zero _).mp h)))⟩
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have model : IntegralModel (LinearMap.id : Operator G.nE) 1 := fun v => by simp
  have mem : y ∈ span ℚ (Set.range fun i => castVec (X i)) :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨a,rfl⟩
  have orth (i : Fin rs.length) : dotProduct (castVec u - y) (castVec (X i)) = 0 := by
    change (∑ e, (castVec u e-y e) * castVec (X i) e) = 0
    simp only [residual,X,col_eq]
    exact Decomp.orth p _ (List.get_mem ..)
  obtain ⟨nz,clear⟩ := cramer_representation _ _ model pos u X ind y mem orth
  have cleared (e : Fin G.nE) : (T.det:ℚ)*y e = (numerator 1 u X e:ℚ) := congrFun clear e
  have dep : ∑ i, ((T.det:ℚ)*a i-(b i:ℚ)) • castVec (X i) = 0 := by
    funext e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_mul,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    calc
      _ = (T.det:ℚ)*y e := by simp only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
      _ = (numerator 1 u X e:ℚ) := cleared e
      _ = _ := by simp [numerator,b,T,castVec]
  have ac := Fintype.linearIndependent_iff.mp ind _ dep
  refine ⟨nz,fun i => sub_eq_zero.mp (ac i),fun e => ?_⟩
  change (T.det:ℚ)*(Decomp.residual p)[e] = (T.det*u e - numerator 1 u X e : ℤ)
  rw [←residual, mul_sub,cleared]
  push_cast
  rfl

/-- The exponent bounds both the absolute reduced numerator and the
positive reduced denominator by `2^projectionBits d L`. -/
def projectionBits (d L : ℕ) := (d+L+2)*(4*d+3)

private theorem heights (rs : List (Ray G)) (rk : rs.length ≤ G.nE) (u : ZVec G.nE)
    (L : ℕ) (hu : ∀ e, |u e| ≤ 2^L) :
    let T := gram 1 (cols rs)
    let b := cramer T (moments u (cols rs))
    let H := (2:ℤ)^projectionBits G.nE L
    |T.det| ≤ H ∧ (∀ i, |b i| ≤ H) ∧
    ∀ e, |T.det * u e - numerator 1 u (cols rs) e| ≤ H := by
  let d := G.nE
  let k := d+L+2
  let Q := (2:ℤ)^k
  let X := cols rs
  let T := gram 1 X
  let b := cramer T (moments u X)
  have q2 : (2:ℤ) ≤ Q := by
    change (2:ℤ)^1 ≤ 2^k
    apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2); dsimp [k]; omega
  have q1 : 1≤Q := by omega
  have q0 : 0≤Q := by omega
  have dim : (d:ℤ)≤Q := by
    change (d:ℤ) ≤ (2:ℤ)^k
    exact_mod_cast ((Nat.lt_two_pow_self (n:=d)).le.trans (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [k];omega) : 2^d ≤ 2^k))
  have rr : (rs.length:ℤ) ≤ Q := (by exact_mod_cast rk : (rs.length:ℤ) ≤ d).trans dim
  have xb (i e) : |X i e| ≤ Q := by
    have h := column_le_two (rs.get i) e
    change |((rs.get i).column e : ℤ)| ≤ Q
    exact le_trans (by simpa using (show ((rs.get i).column e : ℤ) ≤ 2 by exact_mod_cast h)) q2
  have ub (e) : |u e| ≤ Q := (hu e).trans (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (by dsimp [k]; omega))
  have scalar (v w : ZVec d) (hv : ∀ e, |v e|≤Q) (hw : ∀ e, |w e|≤Q) :
      |dotProduct v w| ≤ Q^3 := by
    exact (inner_height v w dim q0 q0 hv hw).trans_eq (by ring)
  have gramB (i j) : |T i j| ≤ Q^3 := by simpa only [T,gram,one_mulVec] using scalar _ _ (xb i) (xb j)
  have momB (i) : |moments u X i| ≤ Q^3 := scalar _ _ (xb i) ub
  let K := 4*d
  have bound (S : ZMatrix rs.length) (h : ∀ i j, |S i j|≤Q^3) : |S.det|≤Q^K := by
    apply (det_pow q1 rr S 3 h).trans
    apply pow_le_pow_right₀ q1
    exact Nat.mul_le_mul_left 4 rk
  have denB := bound T gramB
  have repB (i) : |b i|≤Q^K := by
    change |(T.updateCol i (moments u X)).det| ≤ Q^K
    apply bound
    intro t j
    by_cases h : j=i
    · subst j; simpa using momB t
    · simpa [updateCol_ne h] using gramB t j
  have numB (e : Fin G.nE) : |numerator 1 u X e| ≤ Q^(K+2) := by
    have h (i) : |b i*X i e| ≤ Q^(K+1) := by
      rw [abs_mul,pow_succ]
      exact mul_le_mul (repB i) (xb i e) (abs_nonneg _) (by positivity)
    exact (boundSum _ _ h).trans ((mul_le_mul_of_nonneg_right rr (by positivity)).trans_eq (by ring))
  have growth : Q^K ≤ Q^(K+3) := pow_le_pow_right₀ q1 (by omega)
  have H : Q^(K+3) = (2:ℤ)^projectionBits G.nE L := by rw [←pow_mul]; rfl
  refine ⟨(denB.trans growth).trans_eq H,fun i => ((repB i).trans growth).trans_eq H,fun e => ?_⟩
  have mult : |T.det*u e| ≤ Q^(K+2) := by
    rw [abs_mul]
    exact (mul_le_mul denB (ub e) (abs_nonneg _) (by positivity)).trans ((pow_succ Q K) ▸ pow_le_pow_right₀ q1 (by omega))
  refine ((abs_sub _ _).trans ((add_le_add mult (numB e)).trans ?_)).trans_eq H
  rw [pow_succ Q (K+2)]
  nlinarith only [mul_le_mul_of_nonneg_left q2 (by positivity : 0≤Q^(K+2))]

/-- Simultaneous bounds for the stored coefficients and residual of a
projection of an integer target, in the physical columns of this frame. -/
theorem decomp_fits (rs : List (Ray G))
    (li : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)))
    (u : ZVec G.nE) (L : ℕ) (hu : ∀ e, |u e|≤2^L) (p : Decomp rs (castVec u)) :
    (∀ i : Fin rs.length, Fits (projectionBits G.nE L) (Decomp.coeff p)[i]) ∧
    ∀ e : Fin G.nE, Fits (projectionBits G.nE L) (Decomp.residual p)[e] := by
  have rk : rs.length≤G.nE := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using li.fintype_card_le_finrank
  obtain ⟨nz,coeff,res⟩ := decomposition rs li u p
  obtain ⟨den,B,N⟩ := heights rs rk u L hu
  have nzq : (((gram 1 (cols rs)).det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nz
  constructor
  · intro i
    apply of_rep nz _ (B i) den
    exact (eq_div_iff nzq).mpr ((mul_comm ..).trans (coeff i))
  · intro e
    apply of_rep nz _ (N e) den
    exact (eq_div_iff nzq).mpr ((mul_comm ..).trans (res e))

/-- The actual cached Gram–Schmidt program on this prefix, applied to
an integral target such as the capacity vector or another physical column. -/
theorem frame_apply_fits (rs : List (Ray G))
    (li : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)))
    (u : ZVec G.nE) (L : ℕ) (hu : ∀ e, |u e|≤2^L) :
    let p := (applyFrame (frame rs).1 (castVec u)).1
    (∀ i : Fin rs.length, Fits (projectionBits G.nE L) (Decomp.coeff p)[i]) ∧
    ∀ e : Fin G.nE, Fits (projectionBits G.nE L) (Decomp.residual p)[e] :=
  decomp_fits rs li u L hu _

/-- Each cached pivot is such a decomposition of a physical column,
including the proof transport applied by the construction of `frame`. -/
theorem pivot_fits (rs : List (Ray G))
    (li : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)))
    (r : Ray G) (L : ℕ) (hL : 1 ≤ L) (p : Decomp rs (column r)) :
    (∀ i : Fin rs.length, Fits (projectionBits G.nE L) (Decomp.coeff p)[i]) ∧
    ∀ e : Fin G.nE, Fits (projectionBits G.nE L) (Decomp.residual p)[e] := by
  let u : ZVec G.nE := fun e => (r.column e : ℤ)
  have eq : castVec u = column r := by funext e; simp [castVec,u,column]
  have bound (e) : |u e| ≤ (2:ℤ)^L := by
    have le : (r.column e : ℤ) ≤ 2 := by exact_mod_cast column_le_two r e
    apply le_trans (by simpa [u] using le : |u e| ≤ (2:ℤ)^1)
    exact pow_le_pow_right₀ (by decide : (1:ℤ)≤2) hL
  generalize hx : column r = x at p
  have eq' : castVec u = x := eq.trans hx
  subst x
  exact decomp_fits rs li u L bound p

end Multiflow.DoubleClique.ProjectionGramBits
