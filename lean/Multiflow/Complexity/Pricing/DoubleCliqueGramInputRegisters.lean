import Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution
import Multiflow.Complexity.Registers.DoubleCliqueConeExchangeBits

/-! The certificate encoder selects its own independent columns before computing
their integer cofactors. The capacity fallback later inverts a different matrix
built from a full physical basis. Both dense computations admit one polynomial
in the size of the original graph and the bit length of its capacities. -/
namespace Multiflow.DoubleClique.GramInputRegisters
open Matrix CompactTightSystem CompactRecoveryBits InputPolynomial
open Multiflow.AlgorithmArithmeticCG Multiflow.AlgorithmArithmetic
open OriginalRecoveryBits
open private table ready from Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution
open private store store_eq multiply unitSolve from Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer
open private dotTrace from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private Canonical subset_sum_le unpackAnd from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private repair_shape from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private Bounded const add mul pow maximum cg_solution cg_trace from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private price_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction
variable {n m : ℕ} {G : Network n m}

/-- Includes all widths in a dense solve, the signed row operations in
determinant elimination, the determinant-times-solution product and readout.
The extra bits account for the inclusive power-of-two bounds and the signed
quotient and remainder in the fast frame. -/
def budget (p M D R : ℕ) :=
  let b := M + TraceBits.searchBits p p M
  3*D + TraceBits.traceBits p p M + (b+1)*(p+1) + (3*M+1)*(p+1) +
    D+TraceBits.solutionBits p p M+R+5

/-- Each local exponent plus one (for the inclusive endpoint) is within
the common budget. This also covers the last signed-division correction. -/
theorem budget_covers (p M D R : ℕ) :
    let b := M + TraceBits.searchBits p p M
    let t := budget p M D R
    3*D+1 ≤ t ∧ TraceBits.traceBits p p M+1 ≤ t ∧ b+1 ≤ t ∧ (b+1)*p+1 ≤ t ∧
      (3*M+1)*(p+1)+1 ≤ t ∧ D+TraceBits.solutionBits p p M+3 ≤ t ∧ R+1 ≤ t := by
  dsimp only [budget]
  let b := M+TraceBits.searchBits p p M
  have a : b+1 ≤ (b+1)*(p+1) := Nat.le_mul_of_pos_right _ (by omega)
  have b' : (b+1)*p ≤ (b+1)*(p+1) := Nat.mul_le_mul_left (b+1) (Nat.le_succ p)
  dsimp only [b] at a b'
  omega

private theorem poly_dense {ι : Type} {s p M D R : ι → ℕ} (hs : ∀ i, 0<s i)
    (hp : Bounded s p) (hm : Bounded s M) (hd : Bounded s D) (hr : Bounded s R) :
    Bounded s (fun i => budget (p i) (M i) (D i) (R i)) := by
  have sol := cg_solution hs hp hp hm
  have step := cg_trace hs hp hp hm
  have res : Bounded s (fun i => TraceBits.residualBits (p i) (p i) (M i)) := by
    unfold TraceBits.residualBits
    repeat' first | with_reducible assumption | with_reducible apply const | with_reducible apply add hs | with_reducible apply mul
  have norm : Bounded s (fun i => TraceBits.normBits (p i) (p i) (M i)) := by
    unfold TraceBits.normBits
    repeat' first | with_reducible assumption | with_reducible apply const | with_reducible apply add hs | with_reducible apply mul
  have search : Bounded s (fun i => TraceBits.searchBits (p i) (p i) (M i)) := by
    unfold TraceBits.searchBits TraceBits.increment
    repeat' first | with_reducible assumption | with_reducible apply const | with_reducible apply add hs | with_reducible apply mul
  unfold budget
  repeat' first | with_reducible assumption | with_reducible apply const | with_reducible apply add hs | with_reducible apply mul

private def compactCost (E r L : ℕ) := budget r (E+r+1) (determinantBits r (E+1)) (weightBits E r L)
private def frameCost (e v : ℕ) :=
  let L := 1+v*(e+1)
  budget e (FastFrameBits.gramBits e L) (determinantBits e L) 0

private theorem numeric :
    ∃ C k : ℕ, ∀ E r L, max (compactCost E r L) (frameCost E r) ≤ C*(1+E+r+L)^k := by
  let E := fun i : ℕ×ℕ×ℕ => i.1
  let r := fun i : ℕ×ℕ×ℕ => i.2.1
  let a := fun i : ℕ×ℕ×ℕ => i.2.2
  let s := fun i => 1+E i+r i+a i
  have hs (i) : 0<s i := by dsimp only [s]; omega
  have hE : Bounded s E := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have hr : Bounded s r := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have ha : Bounded s a := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have small : Bounded s (fun i => compactCost (E i) (r i) (a i)) := by
    unfold compactCost
    apply poly_dense hs hr <;> dsimp only [determinantBits,weightBits] <;>
      repeat' first | with_reducible assumption | with_reducible apply const | with_reducible apply add hs | with_reducible apply mul
  have frame : Bounded s (fun i => frameCost (E i) (r i)) := by
    unfold frameCost
    apply poly_dense hs hE <;> dsimp only [FastFrameBits.gramBits,determinantBits] <;>
      repeat' first | with_reducible assumption | with_reducible apply const | with_reducible apply add hs | with_reducible apply mul
  obtain ⟨C,k,h⟩ := maximum hs small frame
  exact ⟨C,k,fun E r L => h (E,r,L)⟩

private def selected (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  (CompactBasisWeights.encode (table hn hm c).coeff (rhsTable G c)
    (RoundedOriginalSolver.repairedPoint hn hm c) (ready hn hm c).1 (ready hn hm c).2).val.value

/-- The stored Gram entries, all minors during pivoting, the actual unit
right-hand sides and their CG steps, and the temporary rational multiplied
by the determinant before its integer numerator is written. -/
structure UnitTraces {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (b : Fin E → ℕ) (L : ℕ) : Prop where
  formation : ∀ i j (set : Finset (Fin E)), |∑ e ∈ set,A e i*A e j| ≤ (E:ℤ)
  elimination : let H := store (A.transpose*A)
    EliminationFits (determinantBits r (E+1)) r (Vector.ofFn fun i => Vector.ofFn fun j => (H i j:ℚ))
  iterations : ∀ j : Fin r,
    let H := store (A.transpose*A)
    let op := multiply H
    let v := Vector.ofFn (Pi.single j (1:ℚ))
    let M := E+r+1
    TraceBits.DotTrace v v ((3*M+1)*(r+1)) ∧
      (∀ k, k+1≤r → let s := TraceBits.run op v k
        s.rho≠0 → TraceBits.StepTrace op s (TraceBits.traceBits r r M)) ∧
      (∀ k, k≤r → ∀ i : Fin r, ∀ xs : List (Fin r), xs.length≤r →
        let p := (TraceBits.run op v k).p
        let term := fun l : Fin r => (H i l:ℚ)*coordinates p l
        let t := M+TraceBits.searchBits r r M
        (∀ l, Fits t (term l)) ∧ Fits ((t+1)*r) ((xs.map term).sum))
  states : ∀ j : Fin r, ∀ k, k≤r →
    let H := store (A.transpose*A)
    let v := Vector.ofFn (Pi.single j (1:ℚ))
    let s := TraceBits.run (multiply H) v k
    let t := TraceBits.traceBits r r (E+r+1)
    Fits t s.rho ∧ ∀ i, Fits t (coordinates s.x i) ∧ Fits t (coordinates s.r i) ∧ Fits t (coordinates s.p i)
  cofactor : ∀ i j, let H := store (A.transpose*A)
    let q := ((MinorDet.integer H).value:ℚ)*(unitSolve H j).value[i]
    Fits (determinantBits r (E+1)+TraceBits.solutionBits r r (E+r+1)) q ∧
    q.num = (GramAnswer.cofactors A).value.adj i j
  readout : let Z := (GramAnswer.cofactors A).value.adj
    let y := A.transpose.mulVec (fun e => (b e:ℤ))
    let H := (2:ℤ)^weightBits E r L
    (∀ i (set : Finset (Fin E)), |∑ e ∈ set,A e i*(b e:ℤ)| ≤ H) ∧
    (∀ i j, |Z i j| ≤ H) ∧ (∀ i (set : Finset (Fin r)), |∑ j ∈ set, Z i j*y j| ≤ H) ∧
    ((GramAnswer.weights A b).value.den:ℤ) ≤ H ∧ ∀i : Fin r, ((GramAnswer.weights A b).value.units[i]:ℤ) ≤ H

private theorem unit_traces {E r : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (unit : ∀i j,|A i j|≤1)
    (ind : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col) (b : Fin E → ℕ) (L : ℕ)
    (cap : ∀ e, b e≤2^L) : UnitTraces A b L := by
  refine ⟨?_,compact_gram_elimination A unit,?_,?_,?_,weights_readout_bits A unit ind b L cap⟩
  · intro i j set
    have h := subset_sum_le set (fun e => A e i*A e j) 1 (by decide) (fun e => by
      rw [abs_mul]; simpa only [one_mul] using (mul_le_mul (unit e i) (unit e j) (abs_nonneg _) (by decide)))
    simpa using h
  · intro j
    have I := compact_unit_input A unit ind j
    exact ⟨dotTrace _ _ I.rhsFits I.rhsFits,fun k hk => compact_unit_step A unit ind j k hk,
      fun k hk i xs len => compact_unit_matvec A unit ind j k hk i xs len⟩
  · intro j k hk
    have I := compact_unit_input A unit ind j
    let M := E+r+1
    let R := TraceBits.reserve r r M
    let t := TraceBits.traceBits r r M
    have room : R ≤ t := (by omega : R ≤ 3*R+1).trans (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [R,TraceBits.reserve] at room
    exact ⟨(TraceBits.norm_fits I hk).widen (by change TraceBits.normBits r r M ≤ t; omega),
      fun i => ⟨(TraceBits.solution_fits I hk i).widen (by change TraceBits.solutionBits r r M ≤ t; omega),
        (TraceBits.residual_fits I hk i).widen (by change TraceBits.residualBits r r M ≤ t; omega),
        (TraceBits.search_fits I hk i).widen (by change TraceBits.searchBits r r M ≤ t; omega)⟩⟩
  · intro i j
    refine ⟨compact_cofactor_product A unit ind i j,?_⟩
    simp [GramAnswer.cofactors,store,Fin.getElem_fin]

/-- The widths refer to exactly the columns of the encoder output for the
point produced by sign repair. The cofactor code gives the stored fields. -/
def Certificate (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let C := (table hn hm c).coeff
  let out := selected hn hm c
  let A : Matrix (Fin (rowCount G)) (Fin out.rank) ℤ := fun e j => C e (out.col j)
  let b := rhsTable G c
  let L := (Finset.univ.sup c).size
  compactCost (rowCount G) out.rank L ≤ W ∧ UnitTraces A b L ∧
    out.den = (GramAnswer.weights A b).value.den ∧ out.units = (GramAnswer.weights A b).value.units

private theorem encoded_fields {E d : ℕ} (C : KernelSnap.ZMatrix E d) (b : Fin E → ℕ) (z : Fin d → ℚ)
    (ok : (KernelSnap.rational C).mulVec z = fun e => (b e:ℚ)) (nn : ∀ i, 0≤z i) :
    Canonical (CompactBasisWeights.encode C b z ok nn).val.value := by
  unfold CompactBasisWeights.encode
  simp only [unpackAnd]
  exact ⟨rfl,rfl⟩

private theorem for_certificate (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ)
    (room : compactCost (rowCount G) (selected hn hm c).rank (Finset.univ.sup c).size ≤ W) :
    Certificate hn hm c W := by
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
  let C := (table hn hm c).coeff
  let out := selected hn hm c
  let A : Matrix (Fin (rowCount G)) (Fin out.rank) ℤ := fun e j => C e (out.col j)
  have same : C = matrix hn f.val := SparseCoefficients.compact_coeff hn f.val
  have unit (e j) : |A e j|≤1 := by
    change |C e (out.col j)|≤1
    exact same ▸ entry_bound hn f.val _ _
  have cap (i) : rhsTable G c i ≤ 2^(Finset.univ.sup c).size := by
    rw [show rhsTable G c i=CompactTightRead.rhs G c i from Vector.getElem_ofFn i.isLt,CompactTightRead.rhs]
    cases (rowNumber G).symm i with
    | inl e => exact (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
    | inr j => exact Nat.zero_le _
  refine ⟨room,unit_traces A unit out.independent _ _ cap,?_⟩
  exact encoded_fields C _ (RoundedOriginalSolver.repairedPoint hn hm c) (ready hn hm c).1 (ready hn hm c).2

/-- Matrix and signed residues of the actual fallback initializer. -/
def Frame (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) (W : ℕ) : Prop :=
  let cert := RoundedOriginalSolver.certificate hn hm c
  let a := initial G cert.val
  let ok := check_initial G c cert.val cert.property
  let f := (SparseCapacityReduction.prepareCone c even a ok).setup.value.f
  let L := FastFrameBits.basisBits G
  frameCost G.nE G.nV ≤ W ∧ FastFrameBits.SetupTrace f.A L ∧
    ∀ i j, FastFrameBits.SignedTrace (f.Z i j) f.d (FastFrameBits.resultBits G.nE L) ∧
      f.R i j=(Multiflow.Algorithm.ArithmeticDivision.signed (f.Z i j) f.d).rem

private theorem for_frame (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) (W : ℕ)
    (room : frameCost G.nE G.nV ≤ W) : Frame hn hm c even W := by
  let cert := RoundedOriginalSolver.certificate hn hm c
  let a := initial G cert.val
  let ok := check_initial G c cert.val cert.property
  obtain ⟨ps,read,_,feas,adm,opt⟩ := OutputCheck.check_primal_dual G c a.pathDen a.paths a.dualDen a.lengths ok
  rw [←price_eq] at adm opt
  refine ⟨room,?_⟩
  dsimp only
  rw [InitialPoolBits.frame_from_rows c even a ok ps read feas adm opt]
  exact FastFrameBits.measured_start _ _

/-- A single pair of constants controls every unit solve in the real
certificate and both physical fallback frame initializations. -/
theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      let W := C*(input G c)^k
      let d := StrongSparseSpectrum.doubledTable (G:=G) c
      Certificate hn hm c W ∧ Certificate hn hm d W ∧
        (∀ even : InnerEuler G c, Frame hn hm c even W) ∧ (∀ even : InnerEuler G d, Frame hn hm d even W) := by
  obtain ⟨C,k,p⟩ := numeric
  refine ⟨C*101^k,2*k,?_⟩
  intro n m hn hm G c
  let S := input G c
  let W := (C*101^k)*S^(2*k)
  have fit {a b L : ℕ} (small : 1+a+b+L≤101*S^2) :
      max (compactCost a b L) (frameCost a b) ≤ W := calc
    _ ≤ C*(1+a+b+L)^k := p ..
    _ ≤ C*(101*S^2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small k)
    _ = W := by unfold W; rw [mul_pow,←pow_mul]; ring
  have cert (t : Fin G.nE → ℕ) (cap : (Finset.univ.sup t).size ≤ (Finset.univ.sup c).size+1) :
      Certificate hn hm t W := by
    let out := selected hn hm t
    have card : out.rank ≤ colCount G := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ out.col.injective
    have shape := repair_shape G c 0 _ (Nat.zero_le _) cap
    have sr : 1+rowCount G+out.rank+(Finset.univ.sup t).size≤101*S^2 := by
      change _≤101*S^2 at shape; omega
    exact for_certificate hn hm t W ((le_max_left ..).trans (fit sr))
  have small : 1+G.nE+G.nV+0≤S := by unfold S input; omega
  have sq : S≤S^2 := Nat.le_self_pow (by decide) _
  have room := (le_max_right ..).trans (fit (a:=G.nE) (b:=G.nV) (L:=0) (by omega))
  exact ⟨cert c (Nat.le_succ _),cert _ (doubled_bits c),
    fun even => for_frame hn hm c even W room,fun even => for_frame hn hm _ even W room⟩

end Multiflow.DoubleClique.GramInputRegisters
