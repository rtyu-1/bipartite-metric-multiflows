import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisWeights
import Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

/-! The compact certificate computes an integer Gram determinant by rational
Gaussian elimination. Even after a row exchange, every minor of the remaining
table is a minor of the input divided by the same nonzero integer. This also
controls the fractions used to form the next table and the products on return. -/
namespace Multiflow.DoubleClique.CompactRecoveryBits

open Matrix Multiflow.AlgorithmArithmetic Multiflow.AlgorithmArithmeticCG
open private Rows entries trailing eliminateRows firstPivot expand from Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorDet
open private det_pow from Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGHeight
open private of_rep from Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize

private def MinorBound {n : ℕ} (A : MinorDet.Square n) (D : ℤ) (B : ℕ) : Prop :=
  D ≠ 0 ∧ |D| ≤ 2^B ∧ ∀ t ≤ n, ∀ i j : Fin t → Fin n,
    ∃ z : ℤ, (D:ℚ)*(A.submatrix i j).det = z ∧ |z| ≤ 2^B

private theorem entry_rep {n B : ℕ} {A : MinorDet.Square n} {D : ℤ}
    (h : MinorBound A D B) (i j : Fin n) :
    ∃ z : ℤ, (D:ℚ)*A i j = z ∧ |z| ≤ 2^B := by
  simpa only [det_fin_one,submatrix_apply] using
    h.2.2 1 (by have := i.isLt; omega) (fun _ => i) (fun _ => j)

private theorem fits_of_clear {z : ℚ} {a D : ℤ} {B : ℕ} (nz : D ≠ 0)
    (eq : (D:ℚ)*z = a) (ha : |a|≤2^B) (hd : |D|≤2^B) : Fits B z :=
  of_rep nz ((eq_div_iff (by exact_mod_cast nz : (D:ℚ) ≠ 0)).mpr ((mul_comm ..).trans eq)) ha hd

/-- Removing the pivot row and column retains *all* the remaining minor
bounds, without multiplying a bit bound at each recursion level. -/
private theorem advance {n B : ℕ} {A : MinorDet.Square (n+1)} {D : ℤ}
    (h : MinorBound A D B) (p : Fin (n+1)) (hp : A p 0 ≠ 0) :
    ∃ D' : ℤ, MinorBound (entries (trailing A p)) D' B := by
  obtain ⟨D',hD',bD'⟩ := entry_rep h p 0
  have qnz : (D:ℚ)≠0 := by exact_mod_cast h.1
  have nz : D' ≠ 0 := by
    intro e
    apply mul_ne_zero qnz hp
    simpa [e] using hD'
  refine ⟨D',nz,bD',?_⟩
  intro t ht i j
  let row : Fin (t+1) → Fin (n+1) := Fin.cases p (fun k => p.succAbove (i k))
  let col : Fin (t+1) → Fin (n+1) := Fin.cases 0 (fun k => (j k).succ)
  let S := A.submatrix row col
  have zero : S 0 0 = A p 0 := by simp [S,row,col]
  have nonzero : S 0 0 ≠ 0 := zero ▸ hp
  have next : entries (trailing S 0) = (entries (trailing A p)).submatrix i j := by
    ext a b
    simp [trailing,entries,S,row,col,submatrix_apply]
  have step : S.det = A p 0 * ((entries (trailing A p)).submatrix i j).det := by
    simpa only [Fin.val_zero,pow_zero,one_mul,zero,next] using expand S 0 nonzero
  obtain ⟨z,eq,bound⟩ := h.2.2 (t+1) (by omega) row col
  refine ⟨z,?_,bound⟩
  change (D:ℚ)*S.det = z at eq
  rw [←hD',mul_assoc,←step,eq]

/-- Read the same pivot tests and recursive tables as `MinorDet.integer`.
The second field in a nonempty call tracks its returned determinant. In
a successful pivot, the last three groups cover the row divisions, their
products with pivot entries, and the signed determinant accumulation. -/
def EliminationFits (B : ℕ) : (n : ℕ) → Rows n → Prop
  | 0,t => Fits B (eliminateRows 0 t).value
  | n+1,t =>
    let A := entries t
    (∀ i j, Fits B (A i j)) ∧ Fits B (eliminateRows (n+1) t).value ∧
    match firstPivot A with
    | none => True
    | some p =>
      (∀ i : Fin n, Fits (B+B) (A (p.succAbove i) 0 / A p 0)) ∧
      (∀ i j : Fin n, Fits (B+B+B) ((A (p.succAbove i) 0 / A p 0)*A p j.succ)) ∧
      Fits (B+B) (A p 0*(eliminateRows n (trailing A p)).value) ∧
      EliminationFits B n (trailing A p)

open private eliminateRows_value from Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorDet

private theorem return_fits {B n : ℕ} (t : Rows n) {D : ℤ} (h : MinorBound (entries t) D B) :
    Fits B (eliminateRows n t).value := by
  obtain ⟨z,eq,b⟩ := h.2.2 n le_rfl id id
  rw [eliminateRows_value]
  exact fits_of_clear h.1 (by simpa using eq) b h.2.1

private theorem trace (B n : ℕ) (t : Rows n) (D : ℤ) (h : MinorBound (entries t) D B) :
    EliminationFits B n t := by
  induction n generalizing D with
  | zero => exact return_fits t h
  | succ n ih =>
    let A := entries t
    have values (i j) : Fits B (A i j) := by
      obtain ⟨a,eq,b⟩ := entry_rep h i j
      exact fits_of_clear h.1 eq b h.2.1
    refine ⟨values,return_fits t h,?_⟩
    split
    · trivial
    · rename_i p eq
      have hp : A p 0 ≠ 0 := of_decide_eq_true
        (List.find?_some (p := fun i => decide (A i 0 ≠ 0)) eq)
      obtain ⟨D',bound⟩ := advance h p hp
      have ratio (i : Fin n) := Fits.quotient (values (p.succAbove i) 0) (values p 0)
      exact ⟨ratio,fun i j => Fits.product (ratio i) (values p j.succ),
        Fits.product (values p 0) (return_fits _ bound),ih _ D' bound⟩

/-- The exponent bounds the initial minors by the Leibniz expansion; it
is polynomial in matrix dimension and bit length of its integer entries. -/
def determinantBits (n L : ℕ) := (n+L+1)*(2*n+1)

/-- All the intermediate rationals in the actual pivoted determinant
routine for an integer matrix, including early singular termination. -/
theorem integer_elimination_fits {n : ℕ} (A : ZMatrix n) (L : ℕ)
    (small : ∀ i j, |A i j| ≤ 2^L) :
    EliminationFits (determinantBits n L) n
      (Vector.ofFn (fun i => Vector.ofFn (fun j => (A i j : ℚ)))) := by
  let t : Rows n := Vector.ofFn fun i => Vector.ofFn fun j => (A i j : ℚ)
  let k := n+L+1
  let Q := (2:ℤ)^k
  have pos : 1 ≤ Q := one_le_pow₀ (by decide : (1:ℤ)≤2)
  have size : (n:ℤ)≤Q := by
    change (n:ℤ) ≤ (2:ℤ)^k
    exact_mod_cast ((Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [k]; omega) : 2^n ≤ 2^k))
  apply trace _ _ t 1
  refine ⟨by decide,by simpa only [abs_one] using (one_le_pow₀ (n:=determinantBits n L) (by decide : (1:ℤ)≤2)),?_⟩
  intro v hv i j
  let S := A.submatrix i j
  refine ⟨S.det,?_,?_⟩
  · have mapped : (entries t).submatrix i j = S.map (Int.castRingHom ℚ) := by ext x y; simp [S,t,entries]
    rw [mapped,Int.cast_one,one_mul]
    exact ((Int.castRingHom ℚ).map_det S).symm
  · have rk : (v:ℤ)≤Q := (by exact_mod_cast hv : (v:ℤ) ≤ n).trans size
    have lim (a b) : |S a b|≤Q^1 := (small (i a) (j b)).trans (by
      rw [pow_one]; apply pow_le_pow_right₀ (by decide : (1:ℤ)≤2); dsimp [k];omega)
    have all := det_pow pos rk S 1 lim
    change |S.det| ≤ (2:ℤ)^(k*(2*n+1))
    rw [pow_mul]
    exact all.trans (pow_le_pow_right₀ pos (by omega))

private theorem gram_entry_le {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (unit : ∀ i j, |A i j|≤1)
    (i j : Fin r) : |(A.transpose*A) i j| ≤ (E:ℤ) := by
  change |∑ e, A e i * A e j| ≤ _
  have limit := boundSum (fun e => A e i * A e j) 1 (fun e => by
    rw [abs_mul]; exact (mul_le_mul (unit e i) (unit e j) (abs_nonneg _) (by decide)).trans_eq (by decide))
  simpa only [mul_one] using limit

open private store store_eq from Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer

/-- `CompactBasisWeights.encode` calls `GramAnswer.weights` on the columns
of its independent basis. Its stored determinant input is exactly this
integer Gram matrix. Unit-bounded original coefficients give the stated
size without a hypothesis on the output of elimination. -/
theorem compact_gram_elimination {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ)
    (unit : ∀ i j, |A i j| ≤ 1) :
    let H := store (A.transpose*A)
    EliminationFits (determinantBits r (E+1)) r
      (Vector.ofFn (fun i => Vector.ofFn (fun j => (H i j : ℚ)))) := by
  dsimp only
  rw [store_eq]
  apply integer_elimination_fits
  intro i j
  have le : |(A.transpose*A) i j| ≤ (E:ℤ) := gram_entry_le A unit i j
  exact le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=E)).le.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ E)))


open private gram_spd multiply unitSolve from Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer

private theorem int_fits (z : ℤ) (k : ℕ) (h : |z| ≤ 2^k) : Fits k (z:ℚ) :=
  of_rep (d:=1) one_ne_zero (by simp) h (by simpa using (one_le_pow₀ (n:=k) (by decide : (1:ℤ)≤2)))

private theorem power_le {a k : ℕ} (h : a ≤ k) : a ≤ 2^k :=
  (Nat.lt_two_pow_self (n:=a)).le.trans (Nat.pow_le_pow_right (by decide : 0<2) h)

/-- Each unit solve in the actual adjugate computation acts on this
stored positive definite Gram matrix. Bounded matrix entries and the
literal coordinate unit vector supply the hypotheses for every CG step. -/
theorem compact_unit_input {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (unit : ∀ i j, |A i j|≤1)
    (ind : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col) (j : Fin r) :
    let H := store (A.transpose*A)
    let R := H.map (Int.castRingHom ℚ)
    TraceBits.Input (multiply H) R.mulVecLin R (Vector.ofFn (Pi.single j 1)) (E+r+1) := by
  dsimp only
  rw [store_eq]
  let k := E+r+1
  refine ⟨fun v => ?_,fun _ => rfl,gram_spd A ind,power_le (by omega),?_,?_⟩
  · funext i; simp [multiply,coordinates]
  · intro i l
    apply int_fits
    exact (gram_entry_le A unit i l).trans (by exact_mod_cast power_le (a:=E) (k:=E+r+1) (by omega))
  · intro i
    simp only [coordinates,Fin.getElem_fin,Vector.getElem_ofFn,Pi.single_apply]
    split
    · simpa using int_fits 1 (E+r+1) (by simpa only [abs_one] using (one_le_pow₀ (n:=E+r+1) (by decide : (1:ℤ)≤2)))
    · simpa using int_fits 0 (E+r+1) (by simp)

/-- All active state updates of each CG solve from which `cofactors`
forms and extracts its exact integer adjugate entries. -/
theorem compact_unit_step {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (unit : ∀ i j, |A i j|≤1)
    (ind : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col) (j : Fin r) (k : ℕ) (hk : k+1 ≤ r) :
    let H := store (A.transpose*A)
    let v := Vector.ofFn (Pi.single j (1:ℚ))
    let s := TraceBits.run (multiply H) v k
    s.rho ≠ 0 → TraceBits.StepTrace (multiply H) s (TraceBits.traceBits r r (E+r+1)) :=
  TraceBits.active_step_trace (compact_unit_input A unit ind j) hk

/-- The integer Gram determinant scaling the computed inverse entry also
has bounded bit size before the program extracts the integer numerator. -/
theorem compact_cofactor_product {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (unit : ∀ i j, |A i j|≤1)
    (ind : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col) (i j : Fin r) :
    let H := store (A.transpose*A)
    let D := (MinorDet.integer H).value
    Fits (determinantBits r (E+1) + TraceBits.solutionBits r r (E+r+1))
      ((D:ℚ)*(unitSolve H j).value[i]) := by
  dsimp only
  let H := store (A.transpose*A)
  have sys := compact_unit_input A unit ind j
  have sol := TraceBits.solution_fits sys (k:=r) (K:=r) le_rfl i
  have det : Fits (determinantBits r (E+1)) (((MinorDet.integer H).value :ℤ):ℚ) := by
    let t : Rows r := Vector.ofFn (fun i => Vector.ofFn (fun j => (H i j : ℚ)))
    have w := compact_gram_elimination A unit
    have ret {n : ℕ} (u : Rows n) (B : ℕ) (fit : EliminationFits B n u) : Fits B (eliminateRows n u).value := by
      cases n with
      | zero => exact fit
      | succ _ => exact fit.2.1
    have value := ret t _ w
    have mat : entries t = H.map (Int.castRingHom ℚ) := by ext a b; simp [t,entries]
    rw [eliminateRows_value,mat] at value
    rw [MinorDet.integer_value]
    have eq : (H.det:ℚ) = (H.map (Int.castRingHom ℚ)).det := (Int.castRingHom ℚ).map_det H
    rw [eq]; exact value
  exact Fits.product det sol

/-- The dense matrix-vector multiply inside each unit solve, including
any partial row sum and the individual entries multiplied in that sum. -/
theorem compact_unit_matvec {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (unit : ∀ i j, |A i j|≤1)
    (ind : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col) (j : Fin r) (k : ℕ) (hk : k ≤ r)
    (i : Fin r) (xs : List (Fin r)) (length : xs.length ≤ r) :
    let H := store (A.transpose*A)
    let v := Vector.ofFn (Pi.single j (1:ℚ))
    let p := (TraceBits.run (multiply H) v k).p
    let L := E+r+1
    let b := L + TraceBits.searchBits r r L
    let term := fun l : Fin r => (H i l : ℚ)*coordinates p l
    (∀ l, Fits b (term l)) ∧ Fits ((b+1)*r) ((xs.map term).sum) := by
  dsimp only
  have I := compact_unit_input A unit ind j
  have cell (l : Fin r) := Fits.product (I.matrixFits i l) (TraceBits.search_fits I hk l)
  refine ⟨cell,?_⟩
  exact (Fits.listSum xs _ _ (fun l _ => cell l)).widen (Nat.mul_le_mul_left _ length)

private theorem subset_sum_le {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℤ) (Z : ℤ)
    (nn : 0≤Z) (bound : ∀ i, |f i|≤Z) : |∑ i ∈ s, f i| ≤ n*Z := by
  have size : (s.card:ℤ) ≤ n := by exact_mod_cast (by simpa using s.card_le_univ : s.card ≤ n)
  refine (Finset.abs_sum_le_sum_abs f s).trans ?_
  exact (Finset.sum_le_sum (fun i (_ : i∈s) => bound i)).trans
    ((by simp : (∑ _i ∈ s, Z) = (s.card:ℤ)*Z).le.trans (mul_le_mul_of_nonneg_right size nn))

/-- Integer arithmetic after the unit solves: each partial sum forming
`Aᵀb`, each adjugate entry, each partial sum of `adj (AᵀA) (Aᵀb)`,
and the nonnegative denominator and weights emitted by the serializer. -/
def weightBits (E r L : ℕ) := (E+r+L+2)*(2*r+3)

theorem weights_readout_bits {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (unit : ∀ i j, |A i j|≤1)
    (ind : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col) (c : Fin E → ℕ) (L : ℕ)
    (hc : ∀ e,c e≤2^L) :
    let Z := (GramAnswer.cofactors A).value.adj
    let y := A.transpose.mulVec (fun e => (c e:ℤ))
    let H := (2:ℤ)^weightBits E r L
    (∀ i (s : Finset (Fin E)), |∑ e ∈ s, A e i*(c e:ℤ)| ≤ H) ∧
    (∀ i j, |Z i j| ≤ H) ∧ (∀ i (s : Finset (Fin r)), |∑ j ∈ s, Z i j*y j| ≤ H) ∧
    ((GramAnswer.weights A c).value.den : ℤ) ≤ H ∧
    ∀ i : Fin r, ((GramAnswer.weights A c).value.units[i] : ℤ) ≤ H := by
  let k := E+r+L+2
  let Q := (2:ℤ)^k
  let T := A.transpose*A
  let Z := (GramAnswer.cofactors A).value.adj
  let y := A.transpose.mulVec (fun e => (c e:ℤ))
  let H := Q^(2*r+3)
  have pos : 1≤Q := one_le_pow₀ (by decide : (1:ℤ)≤2)
  have zero : 0≤Q := by omega
  have leQ (a : ℕ) (b : a≤k) : (a:ℤ)≤Q := by
    change (a:ℤ)≤(2:ℤ)^k
    exact_mod_cast power_le b
  have eQ := leQ E (by dsimp [k];omega)
  have rQ := leQ r (by dsimp [k];omega)
  have small (i j) : |T i j| ≤ Q := (gram_entry_le A unit i j).trans eQ
  have minor (S : ZMatrix r) (h : ∀ i j, |S i j|≤Q) : |S.det|≤Q^(2*r) :=
    det_pow pos rQ S 1 (by simpa using h)
  obtain ⟨det,adj,_⟩ := GramAnswer.cofactors_spec A ind
  have zb (i j : Fin r) : |Z i j| ≤ Q^(2*r) := by
    change |(GramAnswer.cofactors A).value.adj i j| ≤ _
    rw [adj,Matrix.adjugate_apply]
    apply minor
    intro u v
    by_cases eq : u=j
    · subst u; simp only [Matrix.updateRow_self,Pi.single_apply]; split <;> simp_all
    · rw [Matrix.updateRow_ne eq]; exact small _ _
  have input (e) : (c e:ℤ) ≤ Q := (by exact_mod_cast hc e : (c e:ℤ) ≤ (2:ℤ)^L).trans
    (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (by dsimp [k];omega))
  have first (i) (s : Finset (Fin E)) : |∑ e ∈ s, A e i*(c e:ℤ)| ≤ Q^2 := by
    have part := subset_sum_le s (fun e => A e i * (c e:ℤ)) Q zero (fun e => by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(c e:ℤ))]
      exact (mul_le_mul (unit e i) (input e) (by positivity) (by decide)).trans_eq (one_mul Q))
    exact part.trans ((mul_le_mul_of_nonneg_right eQ zero).trans_eq (by ring))
  have yb (i) : |y i|≤Q^2 := first i Finset.univ
  have second (i) (s : Finset (Fin r)) : |∑ j ∈ s, Z i j*y j|≤H := by
    have term (j) : |Z i j*y j| ≤ Q^(2*r+2) := by
      rw [abs_mul,pow_add]
      exact mul_le_mul (zb i j) (yb j) (abs_nonneg _) (by positivity)
    exact (subset_sum_le s _ _ (by positivity) term).trans
      ((mul_le_mul_of_nonneg_right rQ (by positivity)).trans_eq (by dsimp [H]; ring))
  have eqH : (2:ℤ)^weightBits E r L = H := by dsimp [H,Q,k,weightBits];rw [pow_mul]
  dsimp only
  rw [eqH]
  have sub (v : ℕ) (hv : v≤2*r+3) : Q^v ≤ H := pow_le_pow_right₀ pos hv
  refine ⟨fun i s => (first i s).trans (sub 2 (by omega)),fun i j => (zb i j).trans (sub _ (by omega)),second,?_,?_⟩
  · change ((GramAnswer.cofactors A).value.det.natAbs:ℤ)≤H
    rw [Int.natCast_natAbs,det]
    exact (minor T small).trans (sub _ (by omega))
  · intro i
    simp only [GramAnswer.weights,Fin.getElem_fin,Vector.getElem_ofFn,Int.natCast_natAbs]
    exact second i Finset.univ

private theorem unpackAnd {P Q : Prop} {R : P ∧ Q → Sort u}
    (f : (p : P) → (q : Q) → R ⟨p,q⟩) (h : P∧Q) :
    @And.rec P Q R f h = f h.1 h.2 := by cases h; rfl

private def Canonical {E d : ℕ} {C : Matrix (Fin E) (Fin d) ℤ} {b : Fin E → ℕ}
    (out : CompactBasisWeights.Basis C b) : Prop :=
  let A : Matrix (Fin E) (Fin out.rank) ℤ := fun e i => C e (out.col i)
  out.den = (GramAnswer.weights A b).value.den ∧ out.units = (GramAnswer.weights A b).value.units

/-- The particular support selected by the compact serializer, starting
from any nonnegative feasible rational point. The cofactor bounds are
independent of the numerator and denominator used to present that point. -/
theorem compact_encode_bits {E d : ℕ} (C : Matrix (Fin E) (Fin d) ℤ)
    (unit : ∀ e i, |C e i|≤1) (b : Fin E → ℕ) (L : ℕ) (small : ∀ e,b e≤2^L)
    (x : Fin d → ℚ) (ok : (C.map (Int.castRingHom ℚ)).mulVec x = fun e => (b e:ℚ))
    (nn : ∀ i, 0≤x i) :
    let out := (CompactBasisWeights.encode C b x ok nn).val.value
    let A : Matrix (Fin E) (Fin out.rank) ℤ := fun e i => C e (out.col i)
    let H := store (A.transpose*A)
    EliminationFits (determinantBits out.rank (E+1)) out.rank
      (Vector.ofFn (fun i => Vector.ofFn (fun j => (H i j : ℚ)))) ∧
    (out.den:ℤ) ≤ 2^weightBits E d L ∧ ∀ i : Fin out.rank, (out.units[i]:ℤ) ≤ 2^weightBits E d L := by
  let out := (CompactBasisWeights.encode C b x ok nn).val.value
  let A : Matrix (Fin E) (Fin out.rank) ℤ := fun e i => C e (out.col i)
  have U (e i) : |A e i|≤1 := unit e (out.col i)
  have ind : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col := out.independent
  have rd : out.rank ≤ d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ out.col.injective
  have bound : (2:ℤ)^weightBits E out.rank L ≤ 2^weightBits E d L := by
    apply pow_le_pow_right₀ (by decide : (1:ℤ)≤2)
    unfold weightBits
    gcongr
  have w := weights_readout_bits A U ind b L small
  have canonical : Canonical out := by
    unfold out CompactBasisWeights.encode
    simp only [unpackAnd]
    exact ⟨rfl,rfl⟩
  have den : out.den = (GramAnswer.weights A b).value.den := canonical.1
  have num : out.units = (GramAnswer.weights A b).value.units := canonical.2
  refine ⟨compact_gram_elimination A U,?_,?_⟩
  · change (out.den:ℤ) ≤ _
    rw [den]
    exact w.2.2.2.1.trans bound
  · intro i
    change (out.units[i]:ℤ) ≤ _
    rw [num]
    exact (w.2.2.2.2 i).trans bound

end Multiflow.DoubleClique.CompactRecoveryBits
