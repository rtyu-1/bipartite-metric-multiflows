import Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
import Multiflow.Complexity.Recursion.DoubleCliquePhysicalFrameSetup

/-! The lattice frame computes the adjugate by solving one positive
definite Gram system per row of the integral basis. Bound the exact
column right-hand sides and the matrix actually stored by the frame
before bounding its CG steps and determinant scaling. -/
namespace Multiflow.DoubleClique.FastFrameBits
open Matrix Algorithm.ArithmeticCone Multiflow.AlgorithmArithmeticCG Multiflow.AlgorithmArithmetic
open CompactRecoveryBits CapacityRays
open private solveColumn fastAdj fastAdj_eq cast_columns column_spec from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueFastFrame
open private gram_spd multiply from Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer
open private int_fits from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private dotTrace from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private basisMatrix basis_nonsingular from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityStart
open private rayHeight from Multiflow.Complexity.Recursion.DoubleCliquePhysicalFrameBudget
open private Rows entries eliminateRows eliminateRows_value from Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorDet
variable {p n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {l : Fin G.nE→ℝ}

def gramBits (p L : ℕ) := p+L+L+1
abbrev gram (A : Mat p) := storeMatrix (A.transpose*A)
abbrev column (A : Mat p) (j : Fin p) := Vector.ofFn (fun k => (A j k:ℚ))

private theorem gram_bound (A : Mat p) {L : ℕ} (height : ∀i j, |A i j|≤2^L) (i j : Fin p) :
    |gram A i j|≤2^gramBits p L := by
  rw [gram,storeMatrix_eq]
  have bound := boundSum (fun k => A k i*A k j) ((2:ℤ)^L*2^L) (fun k => by
    rw [abs_mul];exact mul_le_mul (height k i) (height k j) (abs_nonneg _) (by positivity))
  change |∑k,A k i*A k j|≤_
  have pwr : (p:ℤ)≤2^p := by exact_mod_cast (Nat.lt_two_pow_self (n:=p)).le
  refine bound.trans ((mul_le_mul_of_nonneg_right pwr (by positivity)).trans ?_)
  unfold gramBits
  rw [←mul_assoc,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (by omega)

theorem gram_registers (A : Mat p) {L : ℕ} (height : ∀i j, |A i j|≤2^L) (i j : Fin p)
    (xs : List (Fin p)) (len : xs.length≤p) :
    let term := fun k => (A k i : ℚ)*(A k j : ℚ)
    (∀k,Fits (L+L) (term k)) ∧ Fits ((L+L+1)*p) ((xs.map term).sum) ∧
      Fits (gramBits p L) (gram A i j : ℚ) := by
  have h k := Fits.product (int_fits _ _ (height k i)) (int_fits _ _ (height k j))
  exact ⟨h,(Fits.listSum xs _ _ (fun k _ => h k)).widen (Nat.mul_le_mul_left _ len),
    int_fits _ _ (gram_bound A height i j)⟩

theorem column_input (A : Mat p) (nz : A.det≠0) {L : ℕ} (height : ∀i j, |A i j|≤2^L)
    (j : Fin p) :
    let H := gram A
    let R := H.map (Int.castRingHom ℚ)
    TraceBits.Input (multiply H) R.mulVecLin R (column A j) (gramBits p L) := by
  dsimp only
  refine ⟨fun v => ?_,fun _ => rfl,?_,?_,fun i k => int_fits _ _ (gram_bound A height i k),?_⟩
  · funext i; simp [multiply,coordinates]
  · rw [gram,storeMatrix_eq]
    exact gram_spd A (cast_columns A nz)
  · exact (Nat.lt_two_pow_self (n:=p)).le.trans (Nat.pow_le_pow_right (by decide : 0<2)
      (by unfold gramBits; omega))
  · intro i
    simp only [column,coordinates,Fin.getElem_fin,Vector.getElem_ofFn]
    exact (int_fits _ _ (height j i)).widen (by unfold gramBits; omega)

theorem cg_registers (A : Mat p) (nz : A.det≠0) {L : ℕ} (height : ∀i j, |A i j|≤2^L)
    (j : Fin p) (k : ℕ) (len : k+1≤p) :
    let op := multiply (gram A)
    let v := column A j
    let s := TraceBits.run op v k
    TraceBits.DotTrace v v ((3*gramBits p L+1)*(p+1)) ∧
      (s.rho≠0 → TraceBits.StepTrace op s (TraceBits.traceBits p p (gramBits p L))) := by
  have I := column_input A nz height j
  exact ⟨dotTrace _ _ I.rhsFits I.rhsFits,TraceBits.active_step_trace I len⟩

theorem row_registers (A : Mat p) (nz : A.det≠0) {L : ℕ} (height : ∀i j, |A i j|≤2^L)
    (j i : Fin p) (k : ℕ) (len : k≤p) (xs : List (Fin p)) (short : xs.length≤p) :
    let s := TraceBits.run (multiply (gram A)) (column A j) k
    let term := fun e => (gram A i e : ℚ)*coordinates s.p e
    let B := gramBits p L+TraceBits.searchBits p p (gramBits p L)
    (∀e,Fits B (term e)) ∧ Fits ((B+1)*p) ((xs.map term).sum) := by
  have I := column_input A nz height j
  have bound e := Fits.product (I.matrixFits i e) (TraceBits.search_fits I len e)
  exact ⟨bound,(Fits.listSum xs _ _ (fun e _ => bound e)).widen (Nat.mul_le_mul_left _ short)⟩

private theorem det_fits (A : Mat p) {L : ℕ} (height : ∀i j, |A i j|≤2^L) :
    Fits (determinantBits p L) (((MinorDet.integer A).value :ℤ):ℚ) := by
  let t : Rows p := Vector.ofFn (fun i => Vector.ofFn (fun j => (A i j:ℚ)))
  have work := integer_elimination_fits A L height
  have result {r : ℕ} (u : Rows r) (b : ℕ) (h : EliminationFits b r u) : Fits b (eliminateRows r u).value := by
    cases r with
    | zero => exact h
    | succ r => exact h.2.1
  have bound := result t _ work
  have mat : entries t=A.map (Int.castRingHom ℚ) := by ext i j; simp [t,entries]
  rw [eliminateRows_value,mat] at bound
  rw [MinorDet.integer_value]
  have same : (A.det:ℚ)=(A.map (Int.castRingHom ℚ)).det := (Int.castRingHom ℚ).map_det A
  rw [same]; exact bound

def resultBits (p L : ℕ) := determinantBits p L+TraceBits.solutionBits p p (gramBits p L)

/-- The result of the actual determinant-times-column multiplication is
already an integer. Its numerator is precisely what the frame stores. -/
theorem adjugate_registers (A : Mat p) (nz : A.det≠0) {L : ℕ} (height : ∀i j, |A i j|≤2^L)
    (i j : Fin p) :
    let det := (MinorDet.integer A).value
    let x := (solveColumn (gram A) A j).value[i]
    Fits (resultBits p L) ((det:ℚ)*x) ∧
      ((det:ℚ)*x).num=(fastAdj A det).value i j ∧
      Fits (resultBits p L) (((fastAdj A det).value i j:ℤ):ℚ) := by
  dsimp only
  have s := TraceBits.solution_fits (column_input A nz height j) (k:=p) (K:=p) le_rfl i
  have held := Fits.product (det_fits A height) s
  have prod : Fits (resultBits p L) (((MinorDet.integer A).value:ℚ)*(solveColumn (gram A) A j).value[i]) := held
  have same : (((MinorDet.integer A).value:ℚ)*(solveColumn (gram A) A j).value[i])=
      ((fastAdj A (MinorDet.integer A).value).value i j:ℚ) := by
    rw [MinorDet.integer_value,fastAdj_eq A nz,gram,storeMatrix_eq]
    exact column_spec A nz j i
  exact ⟨prod,by rw [same,Rat.num_intCast],same ▸ prod⟩

open Algorithm.ArithmeticDivision
open private orientation residues from Multiflow.Optimization.Pricing.AlgorithmArithmeticModelIIMatrixFrame

/-- Exactly the recursive descent of the counted positive-divisor routine:
a doubled divisor is reached only when the previous one fits the dividend. -/
inductive DivisorAt (a start : ℕ) : ℕ → Prop where
  | initial : DivisorAt a start start
  | next {d} : DivisorAt a start d → d≤a → DivisorAt a start (d+d)

structure SignedTrace (a b : ℤ) (K : ℕ) : Prop where
  inputs : magnitude a≤2^K ∧ magnitude b≤2^K
  digits : ∀d,DivisorAt (magnitude a) (magnitude b) d → ∀ pos : 0<d,
    let z := positive (magnitude a) d pos
    d≤2^(K+1) ∧ z.quot≤2^K ∧ z.rem≤2^K ∧
      z.quot+z.quot≤2^(K+1) ∧ z.quot+z.quot+1≤2^(K+2) ∧ z.rem-d≤2^K
  restore : let w := natural (magnitude a) (magnitude b)
    |-(w.quot:ℤ)-1|≤2^(K+1) ∧ |(magnitude b:ℤ)-w.rem|≤2^(K+1)
  result : |(signed a b).quot|≤2^(K+1) ∧ |(signed a b).rem|≤2^(K+1)

theorem signed_trace (a b : ℤ) {K : ℕ} (ha : |a|≤2^K) (hb : |b|≤2^K) : SignedTrace a b K := by
  have am : magnitude a≤2^K := by rw [magnitude_eq];exact_mod_cast (Int.natCast_natAbs a).le.trans ha
  have bm : magnitude b≤2^K := by rw [magnitude_eq];exact_mod_cast (Int.natCast_natAbs b).le.trans hb
  have scale : (1:ℕ)≤2^K := one_le_pow₀ (by decide)
  have bound : 2^K≤2^(K+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have raw := natural_spec (magnitude a) (magnitude b)
  let w := natural (magnitude a) (magnitude b)
  have q : w.quot≤2^K := (raw.1 ▸ Nat.div_le_self .. : w.quot≤magnitude a).trans am
  have r : w.rem≤2^K := (raw.2 ▸ Nat.mod_le .. : w.rem≤magnitude a).trans am
  have qz : (w.quot:ℤ)≤(2:ℤ)^K := by exact_mod_cast q
  have rz : (w.rem:ℤ)≤(2:ℤ)^K := by exact_mod_cast r
  have bz : ((magnitude b):ℤ)≤(2:ℤ)^K := by exact_mod_cast bm
  have one : (1:ℤ)≤2^K := by exact_mod_cast scale
  have qnn : (0:ℤ)≤w.quot := Int.natCast_nonneg _
  have rnn : (0:ℤ)≤w.rem := Int.natCast_nonneg _
  have bnn : (0:ℤ)≤magnitude b := Int.natCast_nonneg _
  have restore : |-(w.quot:ℤ)-1|≤2^(K+1) ∧ |(magnitude b:ℤ)-w.rem|≤2^(K+1) := by
    rw [pow_succ]; constructor <;> apply abs_le.mpr <;> omega
  refine ⟨⟨am,bm⟩,?_,restore,?_⟩
  · intro d seen pos
    dsimp only
    have room : d≤2^(K+1) := by
      cases seen with
      | initial => exact bm.trans bound
      | next _ le => rw [pow_succ]; omega
    have ok := positive_spec (magnitude a) d pos
    let z := positive (magnitude a) d pos
    have eq : z.rem+d*z.quot=magnitude a := ok.1
    have qp : z.quot≤d*z.quot := Nat.le_mul_of_pos_left _ pos
    change d≤_ ∧ z.quot≤_ ∧ z.rem≤_ ∧ z.quot+z.quot≤_ ∧ z.quot+z.quot+1≤_ ∧ z.rem-d≤_
    rw [show K+2=(K+1)+1 from rfl,pow_succ _ (K+1),pow_succ _ K]
    omega
  · by_cases zero : b=0
    · subst b; simp only [signed,if_pos rfl,abs_zero]
      exact ⟨by positivity,ha.trans (by exact_mod_cast bound)⟩
    · rw [(signed_spec a b).1,(signed_spec a b).2]
      constructor
      · rw [←Int.natCast_natAbs]
        rw [magnitude_eq] at am
        exact_mod_cast (Int.natAbs_ediv_le_natAbs a b).trans (am.trans bound)
      · rw [abs_of_nonneg (Int.emod_nonneg a zero)]
        apply (Int.emod_lt a zero).le.trans
        rw [magnitude_eq] at bm
        exact_mod_cast bm.trans bound

theorem residue_registers (A : Mat p) (nz : A.det≠0) {L : ℕ} (height : ∀i j, |A i j|≤2^L)
    (i j : Fin p) :
    let d := (MinorDet.integer A).value
    let Z := squareRead (squareValues (orientation d • (fastAdj A d).value))
    SignedTrace (Z i j) d.natAbs (resultBits p L) := by
  dsimp only
  apply signed_trace
  · rw [squareRead_values,Matrix.smul_apply,smul_eq_mul,abs_mul]
    have a := (adjugate_registers A nz height i j).2.2.1
    simp only [Rat.num_intCast] at a
    unfold orientation
    split <;> simpa using a
  · have h := (det_fits A height).widen (show determinantBits p L≤resultBits p L by unfold resultBits; omega)
    simpa only [Rat.num_intCast,Int.natCast_natAbs,abs_abs] using h.1

/-- In the release initializer the completed physical ray basis is
encoded in the cached parity chart before the frame sees its matrix. -/
def measuredMatrix (B : FullBasis G c l) : Mat G.nE :=
  let tab := CachedParity.prepare (CachedParity.rows G)
  let cols := Vector.ofFn (fun j => tab.value.encode (fun e => ((B.ray j).column e:ℤ)))
  fun i j => cols[j].value[i]

def basisBits (G : Network n m) := 1+G.nV*(G.nE+1)

theorem measured_matrix (B : FullBasis G c l) :
    (measuredMatrix B).det≠0 ∧ ∀i j, |measuredMatrix B i j|≤2^basisBits G := by
  have matchA : measuredMatrix B=basisMatrix (parityChart G) B := by
    ext i j
    simp only [measuredMatrix,basisMatrix,Fin.getElem_fin,Vector.getElem_ofFn]
    exact (CachedParity.equivalent _).2 _ i
  rw [matchA]
  refine ⟨basis_nonsingular _ _,?_⟩
  intro i j
  have b : |basisMatrix (parityChart G) B i j|≤(2*(G.nE+1)^G.nV:ℕ) := by
    simpa [basisMatrix] using parityChart_encode_height G _ 2 (rayHeight (B.ray j)) i
  apply b.trans
  have exp : 2*(G.nE+1)^G.nV ≤ (2:ℕ)^basisBits G := by
    calc
      _ ≤ 2*(2^(G.nE+1))^G.nV := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=G.nE+1)).le _)
      _ = (2:ℕ)^basisBits G := by
        unfold basisBits
        rw [pow_add _ 1,pow_one,←pow_mul,Nat.mul_comm (G.nE+1)]
  exact_mod_cast exp

/-- All registers of the adjugate initialization in the frame returned by
the physical-capacity setup. Its right-hand sides are physical basis rows,
and the only parameters of its bit bound are the input graph dimensions. -/
structure SetupTrace (A : Mat p) (L : ℕ) : Prop where
  entries : ∀i j, |A i j|≤2^L
  elimination : EliminationFits (determinantBits p L) p (Vector.ofFn fun i => Vector.ofFn fun j => (A i j:ℚ))
  gramEntries : ∀i j (xs : List (Fin p)),xs.length≤p →
    let term := fun k => (A k i:ℚ)*(A k j:ℚ)
    (∀k,Fits (L+L) (term k)) ∧ Fits ((L+L+1)*p) ((xs.map term).sum) ∧ Fits (gramBits p L) (gram A i j:ℚ)
  cg : ∀j k,k+1≤p →
    let op := multiply (gram A)
    let v := column A j
    let s := TraceBits.run op v k
    TraceBits.DotTrace v v ((3*gramBits p L+1)*(p+1)) ∧
      (s.rho≠0 → TraceBits.StepTrace op s (TraceBits.traceBits p p (gramBits p L)))
  rowTerms : ∀j i k,k≤p → ∀ (xs : List (Fin p)),xs.length≤p →
    let s := TraceBits.run (multiply (gram A)) (column A j) k
    let term := fun e => (gram A i e : ℚ)*coordinates s.p e
    let B := gramBits p L+TraceBits.searchBits p p (gramBits p L)
    (∀e,Fits B (term e)) ∧ Fits ((B+1)*p) ((xs.map term).sum)
  readout : ∀i j,
    let d := (MinorDet.integer A).value
    let x := (solveColumn (gram A) A j).value[i]
    Fits (resultBits p L) ((d:ℚ)*x) ∧ ((d:ℚ)*x).num=(fastAdj A d).value i j ∧
      Fits (resultBits p L) (((fastAdj A d).value i j:ℤ):ℚ)
  residue : ∀i j,
    let d := (MinorDet.integer A).value
    let Z := squareRead (squareValues (orientation d • (fastAdj A d).value))
    SignedTrace (Z i j) d.natAbs (resultBits p L)

theorem measured_start (B : FullBasis G c l) (even : InnerEuler G c) :
    let f := (measuredStart B even).value.f
    SetupTrace f.A (basisBits G) ∧ ∀i j,
      SignedTrace (f.Z i j) f.d (resultBits G.nE (basisBits G)) ∧
      f.R i j=(signed (f.Z i j) f.d).rem := by
  let A := measuredMatrix B
  have facts := measured_matrix B
  have detail : SetupTrace A (basisBits G) :=
    ⟨facts.2,integer_elimination_fits A _ facts.2,gram_registers A facts.2,
      cg_registers A facts.1 facts.2,row_registers A facts.1 facts.2,
      adjugate_registers A facts.1 facts.2,residue_registers A facts.1 facts.2⟩
  let f := (measuredStart B even).value.f
  exact ⟨detail,fun i j => ⟨detail.residue i j,(f.residue i j).trans (signed_spec _ _).2.symm⟩⟩

end Multiflow.DoubleClique.FastFrameBits
