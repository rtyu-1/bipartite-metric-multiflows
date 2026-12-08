import Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize

/-! Polynomial bounds for the arithmetic state of the conjugate-gradient
iteration, including the search vector and scalar coefficients. -/

namespace Multiflow.AlgorithmArithmeticCG.TraceBits

variable {d : ℕ}

/-- State observed after at most `k` active steps of the actual solver. -/
abbrev run (h : Product d) (v : Vec d) (k : ℕ) :=
  (iterate h k (initial v).value).value

private def advance (h : Product d) (s : State d) : State d :=
  if s.rho = 0 then s else (step h s).value

private theorem iterate_succ (h : Product d) (s : State d) (k : ℕ) :
    (iterate h (k+1) s).value = advance h (iterate h k s).value := by
  induction k generalizing s with
  | zero =>
    by_cases hz : s.rho = 0 <;> simp [iterate,advance,hz]
  | succ k ih =>
    by_cases hz : s.rho = 0
    · simp [iterate,advance,hz]
    · simpa only [iterate, if_neg hz] using ih (step h s).value

private theorem tracks (h : Product d) (A : Operator d) (ha : Realizes h A)
    (v : Vec d) (k : ℕ) : Tracks A (coordinates v) (run h v k) := by
  induction k with
  | zero =>
    have z : coordinates (Vector.replicate d (0 : ℚ)) = 0 := by
      funext i
      simp [coordinates]
    constructor
    · change coordinates v + A (coordinates (Vector.replicate d 0)) = coordinates v
      simp [z]
    · exact dot_value _ _
  | succ k ih =>
    change Tracks A (coordinates v) (iterate h (k+1) (initial v).value).value
    rw [iterate_succ]
    unfold advance
    split
    · exact ih
    · exact ih.step_tracks h A ha

private theorem sumFits (f : Fin d → ℚ) (b : ℕ) (bits : ∀ i, Fits b (f i)) :
    Fits ((b+1)*d) (∑ i, f i) := by
  rw [← List.toFinset_finRange d, List.sum_toFinset _ (List.nodup_finRange _)]
  simpa only [List.length_finRange] using Fits.listSum (List.finRange d) f b (fun i _ => bits i)

def solutionBits (d K L : ℕ) := L*(d*d+d+1)*(10*(K+1)^2)+1
def residualBits (d K L : ℕ) := L + (L+solutionBits d K L+1)*d + 1
def normBits (d K L : ℕ) := (residualBits d K L + residualBits d K L + 1)*d

/-- Input assumption on the encoded matrix and right-hand side, shared by the
bounds for all active states within one linear solve. -/
structure Input (h : Product d) (A : Operator d)
    (R : Matrix (Fin d) (Fin d) ℚ) (v : Vec d) (L : ℕ) : Prop where
  realizes : Realizes h A
  matrix : ∀ y, A y = R.mulVec y
  positive : SPD A
  dimension : d ≤ 2^L
  matrixFits : ∀ i j, Fits L (R i j)
  rhsFits : ∀ i, Fits L (coordinates v i)

variable {h : Product d} {A : Operator d} {R : Matrix (Fin d) (Fin d) ℚ}
    {v : Vec d} {L : ℕ}

private theorem from_sizes {z : ℚ} {b : ℕ}
    (bn : z.num.natAbs.size ≤ b) (bd : z.den.size ≤ b) : Fits b z := by
  constructor
  · rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.size_le.mp bn).le
  · exact (Nat.size_le.mp bd).le

theorem solution_fits (I : Input h A R v L) {k K : ℕ} (hk : k ≤ K) (i : Fin d) :
    Fits (solutionBits d K L) (coordinates (run h v k).x i) := by
  classical
  have eb : ∀ j, Fits L (systemEntry R v j) := by
    rintro (⟨a,b⟩ | b)
    · exact I.matrixFits a b
    · exact I.rhsFits b
  obtain ⟨num, den⟩ := intermediate_encoding_rational h A I.realizes R I.matrix I.positive v
    Finset.univ k L I.dimension (by simp) eb i
  have bound := from_sizes num den
  simp only [Finset.card_univ, Entry, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at bound
  exact bound.widen (by unfold solutionBits; gcongr)

theorem residual_fits (I : Input h A R v L) {k K : ℕ} (hk : k ≤ K) (i : Fin d) :
    Fits (residualBits d K L) (coordinates (run h v k).r i) := by
  have eq := congrFun (eq_sub_of_add_eq (tracks h A I.realizes v k).residual) i
  rw [I.matrix] at eq
  rw [eq]
  change Fits _ (coordinates v i - ∑ j, R i j * coordinates (run h v k).x j)
  have b := sumFits _ _ (fun j => Fits.product (I.matrixFits i j) (solution_fits I hk j))
  simpa only [residualBits,sub_eq_add_neg] using Fits.addends (I.rhsFits i) (Fits.opposite b)

theorem norm_fits (I : Input h A R v L) {k K : ℕ} (hk : k ≤ K) :
    Fits (normBits d K L) (run h v k).rho := by
  rw [(tracks h A I.realizes v k).squared]
  exact sumFits _ _ (fun i => Fits.product (residual_fits I hk i) (residual_fits I hk i))

private theorem frozen (k : ℕ) (z : (run h v k).rho = 0) :
    run h v (k+1) = run h v k := by
  change (iterate h (k+1) (initial v).value).value = _
  rw [iterate_succ, advance, if_pos z]

private theorem active (k : ℕ) (nz : (run h v k).rho ≠ 0) :
    run h v (k+1) = (step h (run h v k)).value := by
  change (iterate h (k+1) (initial v).value).value = _
  rw [iterate_succ, advance, if_neg nz]

private theorem next_direction (k : ℕ) (i : Fin d) (live : (run h v k).rho ≠ 0) :
    coordinates (run h v (k+1)).p i = coordinates (run h v (k+1)).r i +
      ((run h v (k+1)).rho / (run h v k).rho) * coordinates (run h v k).p i := by
  rw [active k live]
  simp only [step, axpy_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem direction_zero (I : Input h A R v L) (k : ℕ)
    (z : (run h v k).rho = 0) : coordinates (run h v k).p = 0 := by
  induction k with
  | zero =>
    change (dot v v).value = 0 at z
    exact (norm_zero _).mp (by simpa only [dot_value] using z)
  | succ k ih =>
    by_cases old : (run h v k).rho = 0
    · rw [frozen k old]
      exact ih old
    · have rz := (norm_zero _).mp ((tracks h A I.realizes v (k+1)).squared ▸ z)
      funext i
      rw [next_direction k i old, rz, z]
      simp

def increment (d K L : ℕ) := residualBits d K L + normBits d K L + 1

/-- Dividing the search direction by its residual norm removes the product
of consecutive CG coefficients. At every live step the normalized directions
differ by just the new normalized residual. -/
private theorem normalized_direction (I : Input h A R v L) {k K : ℕ} (hk : k ≤ K) (i : Fin d) :
    Fits ((k+1)*increment d K L)
      (coordinates (run h v k).p i / (run h v k).rho) := by
  induction k with
  | zero =>
    have b := Fits.quotient (residual_fits I hk i) (norm_fits I hk)
    change Fits ((0+1)*increment d K L) (coordinates (run h v 0).r i / (run h v 0).rho)
    exact b.widen (by simp [increment])
  | succ k ih =>
    by_cases nz : (run h v (k+1)).rho = 0
    · rw [nz,div_zero]
      exact (show Fits 0 0 by norm_num [Fits]).widen (Nat.zero_le _)
    · have old : (run h v k).rho ≠ 0 := fun z => nz (frozen k z ▸ z)
      have eqn :
          coordinates (run h v (k+1)).p i / (run h v (k+1)).rho =
          coordinates (run h v (k+1)).r i / (run h v (k+1)).rho +
            coordinates (run h v k).p i / (run h v k).rho := by
        rw [next_direction k i old]
        field_simp
        ring
      rw [eqn]
      have b := Fits.addends (Fits.quotient (residual_fits I hk i) (norm_fits I hk))
        (ih (by omega))
      exact b.widen (by unfold increment; apply le_of_eq; ring)

def searchBits (d K L : ℕ) := (K+1)*increment d K L + normBits d K L

theorem search_fits (I : Input h A R v L) {k K : ℕ} (hk : k ≤ K) (i : Fin d) :
    Fits (searchBits d K L) (coordinates (run h v k).p i) := by
  by_cases z : (run h v k).rho = 0
  · rw [direction_zero I k z]
    exact (show Fits 0 0 by norm_num [Fits]).widen (Nat.zero_le _)
  · have b := Fits.product (normalized_direction I hk i) (norm_fits I hk)
    rw [div_mul_cancel₀ _ z] at b
    exact b.widen (by unfold searchBits; gcongr)

def productBits (d K L : ℕ) := (L + searchBits d K L + 1) * d
def denominatorBits (d K L : ℕ) := (searchBits d K L + productBits d K L + 1) * d

theorem matrix_product_fits (I : Input h A R v L) {k K : ℕ} (hk : k ≤ K) (i : Fin d) :
    Fits (productBits d K L) (coordinates (h (run h v k).p).value i) := by
  rw [I.realizes, I.matrix]
  exact sumFits _ _ (fun j => Fits.product (I.matrixFits i j) (search_fits I hk j))

theorem denominator_fits (I : Input h A R v L) {k K : ℕ} (hk : k ≤ K) :
    let s := run h v k
    Fits (denominatorBits d K L) (dot s.p (h s.p).value).value := by
  dsimp only
  rw [dot_value]
  exact sumFits _ _ (fun i => Fits.product (search_fits I hk i) (matrix_product_fits I hk i))

/-- The two divisions in an actually executed CG step. Each bound is a
polynomial in the system dimension, iteration horizon and input precision. -/
theorem coefficients_fits (I : Input h A R v L) {k K : ℕ} (hk : k+1 ≤ K)
    (live : (run h v k).rho ≠ 0) :
    let s := run h v k
    Fits (normBits d K L + denominatorBits d K L) (s.rho / (dot s.p (h s.p).value).value) ∧
    Fits (normBits d K L + normBits d K L) ((step h s).value.rho / s.rho) := by
  have le : k ≤ K := by omega
  exact ⟨Fits.quotient (norm_fits I le) (denominator_fits I le),
    Fits.quotient (active k live ▸ norm_fits I hk) (norm_fits I le)⟩

def reserve (d K L : ℕ) := solutionBits d K L + residualBits d K L + normBits d K L +
  searchBits d K L + productBits d K L + denominatorBits d K L

/-- One polynomial exponent for a state and for the field operations in one
CG step, apart from the separately specified matrix-vector multiply. -/
def traceBits (d K L : ℕ) := (3 * reserve d K L + 1) * (d+1)

/-- Entries multiplied in a dot product and partial sums in its actual list loop. -/
structure DotTrace (x y : Vec d) (B : ℕ) : Prop where
  product : ∀ i : Fin d, Fits B (coordinates x i * coordinates y i)
  partialSum : ∀ l : List (Fin d), l.length ≤ d → Fits B (dotList x y l).value

private theorem dotTrace (x y : Vec d) {a : ℕ}
    (bx : ∀ i, Fits a (coordinates x i)) (byv : ∀ i, Fits a (coordinates y i)) :
    DotTrace x y ((3*a+1)*(d+1)) := by
  have product (i) := Fits.product (bx i) (byv i)
  have up : 3*a+1 ≤ (3*a+1)*(d+1) := Nat.le_mul_of_pos_right _ (by omega)
  constructor
  · exact fun i => (product i).widen ((by omega : a+a ≤ 3*a+1).trans up)
  · intro l len
    have eqn : (dotList x y l).value = (l.map fun i => coordinates x i * coordinates y i).sum := by
      induction l with
      | nil => rfl
      | cons j js ih =>
        simp only [dotList, List.map_cons, List.sum_cons]
        rw [ih (by simp at len; omega)]
        rfl
    rw [eqn]
    exact (Fits.listSum l _ (a+a) (fun i _ => product i)).widen
      (Nat.mul_le_mul (by omega) (by omega))

/-- The values appearing on the right-hand sides of the scalar and vector
updates in `step`. The elementwise additions and subtractions are the stored
coordinates of the next state. -/
structure StepTrace (h : Product d) (s : State d) (B : ℕ) : Prop where
  matvec : ∀ i, Fits B (coordinates (h s.p).value i)
  inner : DotTrace s.p (h s.p).value B
  norm : DotTrace (step h s).value.r (step h s).value.r B
  alpha : Fits B (s.rho / (dot s.p (h s.p).value).value)
  beta : Fits B ((step h s).value.rho / s.rho)
  scaledSearch : ∀ i, Fits B ((s.rho / (dot s.p (h s.p).value).value) * coordinates s.p i)
  scaledImage : ∀ i, Fits B ((s.rho / (dot s.p (h s.p).value).value) * coordinates (h s.p).value i)
  recurrentTerm : ∀ i, Fits B (((step h s).value.rho / s.rho) * coordinates s.p i)
  updatedX : ∀ i, Fits B (coordinates (step h s).value.x i)
  updatedR : ∀ i, Fits B (coordinates (step h s).value.r i)
  updatedP : ∀ i, Fits B (coordinates (step h s).value.p i)

theorem active_step_trace (I : Input h A R v L) {k K : ℕ} (hk : k+1 ≤ K)
    (live : (run h v k).rho ≠ 0) :
    StepTrace h (run h v k) (traceBits d K L) := by
  let a := reserve d K L
  have le : k ≤ K := by omega
  have up : 3*a+1 ≤ traceBits d K L := Nat.le_mul_of_pos_right _ (by omega)
  have pa (i) : Fits a (coordinates (run h v k).p i) :=
    (search_fits I le i).widen (by dsimp [a,reserve]; omega)
  have ha (i) : Fits a (coordinates (h (run h v k).p).value i) :=
    (matrix_product_fits I le i).widen (by dsimp [a,reserve]; omega)
  have ra (i) : Fits a (coordinates (step h (run h v k)).value.r i) :=
    active k live ▸ (residual_fits I hk i).widen (by dsimp [a,reserve]; omega)
  obtain ⟨alpha,beta⟩ := coefficients_fits I hk live
  have aa := alpha.widen (show normBits d K L + denominatorBits d K L ≤ a + a by dsimp [a,reserve]; omega)
  have ba := beta.widen (show normBits d K L + normBits d K L ≤ a + a by dsimp [a,reserve]; omega)
  have le1 : a ≤ traceBits d K L := (by omega : a ≤ 3*a+1).trans up
  have le2 : a+a ≤ traceBits d K L := (by omega : a+a ≤ 3*a+1).trans up
  have le3 : a+a+a ≤ traceBits d K L := (by omega : a+a+a ≤ 3*a+1).trans up
  refine ⟨fun i => (ha i).widen le1, dotTrace _ _ pa ha, dotTrace _ _ ra ra,
    aa.widen le2, ba.widen le2, fun i => (Fits.product aa (pa i)).widen le3,
    fun i => (Fits.product aa (ha i)).widen le3, fun i => (Fits.product ba (pa i)).widen le3,
    ?_, fun i => (ra i).widen le1, ?_⟩
  · intro i; rw [← active k live]
    exact (solution_fits I hk i).widen ((by dsimp [a,reserve]; omega : _ ≤ a).trans le1)
  · intro i; rw [← active k live]
    exact (search_fits I hk i).widen ((by dsimp [a,reserve]; omega : _ ≤ a).trans le1)

end Multiflow.AlgorithmArithmeticCG.TraceBits

namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton

open Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmeticSparse

/-- An input state of the Newton pricing routine induces the encoded rational
system used throughout its sparse CG call. -/
theorem cgTraceInput (G : Network n m) (x q : AlgorithmArithmeticSparse.Vec (dim G)) (L : ℕ)
    (inside : Barrier.interior G x) (dimension : dim G ≤ 2^L)
    (hx : ∀ j : Fin (dim G), Fits L (x[j.val])) (hq : ∀ j : Fin (dim G), Fits L (q[j.val])) :
    let rs := cgRows G x
    TraceBits.Input (Newton.realize rs) (Newton.operator rs) (hessian rs)
      (Newton.rhs rs q).value (systemBits (rows G).length L) := by
  let bits := systemFits_of_input G x q L dimension hx hq
  exact ⟨Newton.realizes _, fun _ => rfl, matrix_spd G x inside, bits.1, bits.2.1, bits.2.2⟩

/-- The initialization `rho := dot rhs rhs` uses the same precision bound as
subsequent iterations, including its products and all accumulation suffixes. -/
theorem pricing_cg_initial_dot (G : Network n m) (x q : AlgorithmArithmeticSparse.Vec (dim G))
    (L : ℕ) (dimension : dim G ≤ 2^L) (hx : ∀ j : Fin (dim G), Fits L (x[j.val]))
    (hq : ∀ j : Fin (dim G), Fits L (q[j.val])) :
    let rhs := (Newton.rhs (cgRows G x) q).value
    let ℓ := systemBits (rows G).length L
    TraceBits.DotTrace rhs rhs ((3*ℓ+1)*(dim G+1)) := by
  let b := systemFits_of_input G x q L dimension hx hq
  exact TraceBits.dotTrace _ _ b.2.2 b.2.2

/-- The scalar updates, both dot-product loops and the coordinate arithmetic
of the active CG steps in the pricing code obey one polynomial bit bound. -/
theorem pricing_cg_step_bits (G : Network n m) (x q : AlgorithmArithmeticSparse.Vec (dim G)) (L k : ℕ)
    (inside : Barrier.interior G x) (dimension : dim G ≤ 2^L)
    (hx : ∀ j : Fin (dim G), Fits L (x[j.val])) (hq : ∀ j : Fin (dim G), Fits L (q[j.val]))
    (hk : k+1 ≤ dim G) :
    let rs := cgRows G x
    let h := Newton.realize rs
    let s := TraceBits.run h (Newton.rhs rs q).value k
    s.rho ≠ 0 → TraceBits.StepTrace h s (TraceBits.traceBits (dim G) (dim G) (systemBits (rows G).length L)) :=
  TraceBits.active_step_trace (cgTraceInput G x q L inside dimension hx hq) hk

/-- The matrix-vector product called inside the same active step has polynomial
bit complexity at the level of its actual gathers, divisions and scatters.
The incoming vector is the search direction of the actual CG run. -/
theorem pricing_cg_hessian_bits (G : Network n m) (x q : AlgorithmArithmeticSparse.Vec (dim G)) (L k : ℕ)
    (inside : Barrier.interior G x) (dimension : dim G ≤ 2^L)
    (hx : ∀ j : Fin (dim G), Fits L (x[j.val])) (hq : ∀ j : Fin (dim G), Fits L (q[j.val]))
    (hk : k ≤ dim G) (r : Constraint (dim G)) (hr : r ∈ rows G) (u t : ℕ) (j : Fin (dim G)) :
    let rows' := cgRows G x
    let h := Newton.realize rows'
    let v := (TraceBits.run h (Newton.rhs rows' q).value k).p
    let K := TraceBits.searchBits (dim G) (dim G) (systemBits (rows G).length L)
    let sq := (times (slack r x) (slack r x)).value
    let w := (quotient (gather v r.terms 0).value sq).value
    let y := (Newton.realize ((prepare x (rows G)).value.take u) v).value
    let B := ((rows G).length+1)*(4+3*(K+1)+2*(3*(L+1)+6))+1
    Fits B (gather v (r.terms.take t) 0).value ∧ Fits B sq ∧ Fits B w ∧
      Fits B y[j.val] ∧ Fits B (scatter w (r.terms.take t) y).value[j.val] := by
  let I := cgTraceInput G x q L inside dimension hx hq
  exact hessian_product_intermediate_fits G x _ L _ hx (fun i => TraceBits.search_fits I hk i) r hr u t j

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton
