import Multiflow.Optimization.SupportReduction.DoubleCliqueKernelSnap
import Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection

/-! A protected-first right inverse from two independent-column readers.
The dense matrix in the certificate is never computed by the algorithm. -/
namespace Multiflow.DoubleClique.SignReader
open Matrix Finset KernelSnap AlgorithmArithmeticCG AlgorithmArithmetic.InitialBox
open Physical.ProjectedBasis
open private expand expand_at expand_off expand_apply from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjectedBasis
variable {E d r : ℕ}
private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ

private def extract (C : ZMatrix E d) (y : Fin E → ℚ) : Work (Vector ℚ d) :=
  let b := selectWork (rational C) (Function.Embedding.refl (Fin E))
  let sol := Projection.coefficients b.value.directions y
  let w := Vector.ofFn (expand b.value.selected (coordinates sol.value))
  ⟨w,b.ops+sol.ops+2*d*b.value.rank⟩

private theorem inverse_coeff (B : Mat E r) (ind : Projection.independent B) :
    ∃ T : Mat r E, ∀ y, coordinates (Projection.coefficients B y).value = T.mulVec y := by
  let H := B.transpose*B
  have hinj : Function.Injective H.mulVec := by
    change Function.Injective H.mulVecLin
    rw [←LinearMap.ker_eq_bot,Matrix.ker_mulVecLin_transpose_mul_self]
    exact Matrix.ker_mulVecLin_eq_bot_iff.mpr ind
  have unit := H.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  refine ⟨H⁻¹ * B.transpose,fun y => ?_⟩
  let x := coordinates (Projection.coefficients B y).value
  have sys := Projection.normal_eq B ind y
  rw [Projection.foot,Matrix.mulVec_sub,sub_eq_zero,Matrix.mulVec_mulVec] at sys
  change x = _
  rw [←Matrix.mulVec_mulVec,sys,Matrix.mulVec_mulVec,H.nonsing_inv_mul unit,Matrix.one_mulVec]

private theorem extract_spec (C : ZMatrix E d) (M : ℕ) (sm : ∀ i j, |C i j| ≤ M) :
    ∃ U : Mat d E,
      (∀ y, coordinates (extract C y).value = U.mulVec y) ∧
      (∀ y, (∃ w, (rational C).mulVec w = y) → (rational C).mulVec (U.mulVec y) = y) ∧
      (∀ i, (∀ e, C e i = 0) → ∀ y, U.mulVec y i = 0) ∧
      ∀ y δ, 0 ≤ δ → (∀ e, |y e| ≤ δ) → ∀ j, |U.mulVec y j| ≤ (factor E M : ℚ)*δ := by
  let A := rational C
  let keep := Function.Embedding.refl (Fin E)
  let s := (selectWork A keep).value
  let B := s.directions
  let Z : ZMatrix E s.rank := fun e j => C e (s.selected j)
  have same (i j) : B i j = A i (s.selected j) := s.entry i j
  have eqB : rational Z = B := Matrix.ext fun i j => (same i j).symm
  have lin : LinearIndependent ℚ B.col := Matrix.mulVec_injective_iff.mp
    (show Function.Injective B.mulVecLin from
      LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr s.independent))
  obtain ⟨T,hT⟩ := inverse_coeff B s.independent
  let P : Mat d s.rank := fun i j => if s.selected j = i then 1 else 0
  let U := P*T
  let x (y : Fin E → ℚ) := coordinates (Projection.coefficients B y).value
  have act (y : Fin E → ℚ) : U.mulVec y = expand s.selected (x y) := by
    rw [show U.mulVec y = P.mulVec (T.mulVec y) from (Matrix.mulVec_mulVec ..).symm,←hT]
    funext i
    simp [Matrix.mulVec,dotProduct,P,expand,x,ite_mul]
  refine ⟨U,?_,?_,?_,?_⟩
  · intro y
    rw [act]
    exact funext fun i => Vector.getElem_ofFn i.isLt
  · intro y hy
    rw [act,expand_apply,←show B = _ from Matrix.ext same]
    exact exact_coordinates B s.independent y ((s.spans y).mp hy)
  · intro i zero y
    rw [act]
    apply expand_off
    intro j hj
    apply lin.ne_zero j
    funext e
    change B e j = 0
    rw [same,hj]
    change (C e i : ℚ) = 0
    exact_mod_cast zero e
  · intro y δ pos hy j
    rw [act]
    by_cases mem : ∃ i, s.selected i=j
    · obtain ⟨i,rfl⟩ := mem
      rw [expand_at]
      have sys := Projection.normal_eq B s.independent y
      rw [Projection.foot,Matrix.mulVec_sub,sub_eq_zero,Matrix.mulVec_mulVec] at sys
      exact coefficient_bound_normal Z M (fun e k => sm e (s.selected k)) (eqB.symm ▸ lin)
        (x y) y (eqB.symm ▸ sys.symm) δ pos hy i
    · rw [expand_off _ _ _ (fun i h => mem ⟨i,h⟩),abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) pos

private def protectedColumns (C : ZMatrix E d) (I : Finset (Fin d)) : ZMatrix E d :=
  fun e j => if j ∈ I then 0 else C e j

private theorem extract_work (C : ZMatrix E d) (y : Fin E → ℚ) :
    (extract C y).ops ≤ 40*(1+E+d)^3 := by
  let A := rational C
  let keep := Function.Embedding.refl (Fin E)
  let s := (selectWork A keep).value
  have rank : s.rank ≤ d := (s.rank_le A keep).trans (min_le_right ..)
  have chk := selectWork_le A keep
  have solve := Projection.coefficients_ops s.directions y
  simp only [Fintype.card_fin] at solve
  change (selectWork A keep).ops + (Projection.coefficients s.directions y).ops + 2*d*s.rank ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add chk solve) _).trans
  calc
    _ ≤ E*(4*d^2+2*d+1)+d^2+(2*E*d*(d+1)+2*d+d*(2*d*d+10*d+3))+2*d*d := by gcongr
    _ ≤ _ := by
      nlinarith only [Nat.zero_le E,Nat.zero_le d,Nat.zero_le (E*d),Nat.zero_le (E^2),
        Nat.zero_le (d^2),Nat.zero_le (E^3),Nat.zero_le (d^3),Nat.zero_le (E*d^2),Nat.zero_le (E^2*d)]

/-- A signed preimage from an arbitrary rational right-hand side in the
image. Feasibility information is needed only by the proof of exactness. -/
def signedAnchor (C : ZMatrix E d) (b : Fin E → ℚ) := extract C b

theorem signedAnchor_spec (C : ZMatrix E d) (M : ℕ) (small : ∀ e i, |C e i| ≤ M)
    (b : Fin E → ℚ) (feasible : ∃ x, (rational C).mulVec x=b) :
    (rational C).mulVec (coordinates (signedAnchor C b).value) = b := by
  obtain ⟨U,computed,onRange,_,_⟩ := extract_spec C M small
  exact (congrArg (rational C).mulVec (computed b)).trans (onRange b feasible)

theorem signedAnchor_work (C : ZMatrix E d) (b : Fin E → ℚ) :
    (signedAnchor C b).ops ≤ 40*(1+E+d)^3 := extract_work C b

/-- The first solve uses only protected columns. The second solve handles
the residual in all columns. Three materialized vectors share intermediate values. -/
def readWork (C : ZMatrix E d) (I : Finset (Fin d)) (y : Fin E → ℚ) : Work (Vector ℚ d) :=
  let input := Vector.ofFn y
  let a := extract (protectedColumns C I) (coordinates input)
  let residual := Vector.ofFn (fun i : Fin E => input[i]-(rational C).mulVec (coordinates a.value) i)
  let b := extract C (coordinates residual)
  ⟨Vector.ofFn (fun j : Fin d => a.value[j]+b.value[j]),a.ops+b.ops+2*E*d+E+d⟩

theorem readWork_le (C : ZMatrix E d) (I : Finset (Fin d)) (y : Fin E → ℚ) :
    (readWork C I y).ops ≤ 84*(1+E+d)^3 := by
  unfold readWork
  dsimp only
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (extract_work ..) (extract_work ..)) _) _) _).trans
  nlinarith only [Nat.zero_le E,Nat.zero_le d,Nat.zero_le (E*d),Nat.zero_le (E^2),
    Nat.zero_le (d^2),Nat.zero_le (E^3),Nat.zero_le (d^3),Nat.zero_le (E*d^2),Nat.zero_le (E^2*d)]

def height (E d M : ℕ) := factor E M*M + factor E M*(M+d*(M*(factor E M*M)))

private theorem row_bound (A : Mat E d) (w : Fin d → ℚ) (e : Fin E) (a b : ℚ)
    (ha : ∀ i, |A e i| ≤ a) (wa : ∀ i, |w i| ≤ b) (ap : 0 ≤ a) :
    |A.mulVec w e| ≤ d*(a*b) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin d,(a*b) := sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul (ha i) (wa i) (abs_nonneg _) ap
    _ = _ := by simp

/-- The right inverse is a proof witness; the executable reader runs only
the two projection solves on its actual vector argument. -/
def build (C : ZMatrix E d) (I : Finset (Fin d)) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) :
    SignProtection.Reader (rational C) I (height E d M : ℚ) := by
  refine ⟨fun y => (readWork C I y).value,?_⟩
  let A := rational C
  let P := protectedColumns C I
  let B := rational P
  have psmall (e j) : |P e j| ≤ M := by
    by_cases h : j ∈ I <;> simp [P,protectedColumns,h,small]
  obtain ⟨U,a0,a1,a2,a3⟩ := extract_spec P M psmall
  obtain ⟨V,b0,b1,_,b3⟩ := extract_spec C M small
  let W := U + V*(1-A*U)
  have action (y : Fin E → ℚ) :
      W.mulVec y = U.mulVec y + V.mulVec (y-A.mulVec (U.mulVec y)) := by
    simp only [W,Matrix.add_mulVec,←Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
  have zeros (j : Fin d) (h : j ∈ I) (y : Fin E → ℚ) : U.mulVec y j = 0 :=
    a2 j (fun e => by simp [P,protectedColumns,h]) y
  have transfer (y : Fin E → ℚ) : A.mulVec (U.mulVec y) = B.mulVec (U.mulVec y) := by
    funext e
    change (∑ j, A e j*(U.mulVec y j)) = ∑ j, B e j*(U.mulVec y j)
    apply sum_congr rfl
    intro j _
    by_cases h : j ∈ I
    · simp only [zeros j h,mul_zero]
    · simp [A,B,P,rational,protectedColumns,h]
  have boundCol (j e) : |A.col j e| ≤ (M:ℚ) := by
    change |(C e j : ℚ)| ≤ (M:ℚ)
    exact_mod_cast small e j
  have fixes (j : Fin d) : A.mulVec (W.mulVec (A.col j)) = A.col j := by
    let y := A.col j
    let t := U.mulVec y
    have reachable : A.mulVec (Pi.single j 1 - t) = y-A.mulVec t := by
      rw [Matrix.mulVec_sub,Matrix.mulVec_single_one]; rfl
    rw [action,Matrix.mulVec_add]
    change A.mulVec t + A.mulVec (V.mulVec (y-A.mulVec t)) = _
    rw [b1 _ ⟨_,reachable⟩]
    abel
  refine ⟨W,?_,?_,?_,?_⟩
  · intro y
    let input := Vector.ofFn y
    have hy : coordinates input = y := funext fun i => Vector.getElem_ofFn i.isLt
    let a := extract P (coordinates input)
    have eq : coordinates a.value = U.mulVec y := (a0 _).trans (congrArg U.mulVec hy)
    let residual := Vector.ofFn (fun i : Fin E => input[i]-A.mulVec (coordinates a.value) i)
    have hd : coordinates residual = y-A.mulVec (U.mulVec y) := by
      funext i
      change residual[i] = _
      simp only [residual,input,Fin.getElem_fin,Vector.getElem_ofFn,eq,Pi.sub_apply]
    have last := (b0 (coordinates residual)).trans (congrArg V.mulVec hd)
    rw [action]
    funext j
    change (Vector.ofFn (fun i : Fin d => a.value[i]+(extract C (coordinates residual)).value[i]))[j] = _
    simp only [Fin.getElem_fin,Vector.getElem_ofFn,Pi.add_apply]
    exact congrArg₂ (·+·) (congrFun eq j) (congrFun last j)
  · ext e j
    exact congrFun (fixes j) e
  · intro i hi j hj
    change W.mulVec (A.col j) i = 0
    have col : B.col j = A.col j := by funext e; simp [A,B,P,rational,protectedColumns,Matrix.col,hj]
    have fit : A.mulVec (U.mulVec (A.col j)) = A.col j := (transfer _).trans (a1 _
      ⟨Pi.single j 1,(Matrix.mulVec_single_one B j).trans col⟩)
    rw [action,fit,sub_self,Matrix.mulVec_zero,add_zero,zeros _ hi]
  · intro i j
    let y := A.col j
    let w := U.mulVec y
    let K : ℚ := factor E M
    have first (k) : |w k| ≤ K*M := a3 y M (Nat.cast_nonneg _) (boundCol j) k
    have step (e) : |A.mulVec w e| ≤ d*((M:ℚ)*(K*M)) :=
      row_bound A w e M (K*M) (fun j => boundCol j e) first (Nat.cast_nonneg _)
    let D : ℚ := M+d*((M:ℚ)*(K*M))
    have rest (e) : |(y-A.mulVec w) e| ≤ D :=
      (abs_sub _ _).trans (add_le_add (boundCol j e) (step e))
    have cur := b3 _ D (by dsimp [D,K]; positivity) rest i
    change |W.mulVec y i| ≤ _
    rw [action,Pi.add_apply]
    apply (abs_add_le ..).trans
    exact (add_le_add (first i) cur).trans_eq (by simp [height,D,K])

@[simp] theorem build_apply (C : ZMatrix E d) (I : Finset (Fin d)) (M : ℕ)
    (small : ∀ e j, |C e j| ≤ M) (y : Fin E → ℚ) :
    (build C I M small).apply y = (readWork C I y).value := rfl

end Multiflow.DoubleClique.SignReader
