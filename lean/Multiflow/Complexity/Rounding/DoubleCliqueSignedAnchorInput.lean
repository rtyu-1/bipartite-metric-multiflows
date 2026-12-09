import Multiflow.Complexity.Pricing.DoubleCliqueGramInputRegisters
import Multiflow.Complexity.Rounding.DoubleCliqueSignCorrectionWidths

/-! The compact repair starts by finding an exact signed solution for the capacity
right-hand side. The rank and the Gram matrix used by this first solve are both
chosen by the algorithm. The same input polynomial covers this initialization
before and after the general solver doubles the capacities. -/
namespace Multiflow.DoubleClique.SignedAnchorInput
open Matrix KernelSnap CompactTightSystem InputPolynomial
open Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmetic.InitialBox.Projection
open Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis
open private Multiflow.AlgorithmArithmetic.InitialBox.Projection.gram from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjection
open private dotTrace from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private fits_length repair_shape from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private int_fits from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private table from Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution
open private Bounded const add mul bits from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths
open private poly_dense from Multiflow.Complexity.Pricing.DoubleCliqueGramInputRegisters
open private reader_poly from Multiflow.Complexity.Rounding.DoubleCliqueSignCorrectionWidths

variable {E d n m : ℕ} {G : Network n m}

abbrev basis (C : ZMatrix E d) :=
  (selectWork (rational C) (Function.Embedding.refl (Fin E))).value

def width (E d r L : ℕ) :=
  let M := RepairAffineRounding.gramBits E r 0 L
  GramInputRegisters.budget r M 0 (SignCorrectionTrace.readerWidth E d r L) +
    (L+1)*(E+1) + CompactRecoveryBits.weightBits E d L+2

private theorem polynomial :
    ∃ A k : ℕ, ∀ E d r L, width E d r L ≤ A*(1+E+d+r+L)^k := by
  let E := fun i : ℕ×ℕ×ℕ×ℕ => i.1
  let d := fun i : ℕ×ℕ×ℕ×ℕ => i.2.1
  let r := fun i : ℕ×ℕ×ℕ×ℕ => i.2.2.1
  let L := fun i : ℕ×ℕ×ℕ×ℕ => i.2.2.2
  let s := fun i => 1+E i+d i+r i+L i
  have hs (i) : 0<s i := by dsimp only [s]; omega
  have hE : Bounded s E := ⟨1,1,fun i => by simp only [s,one_mul,pow_one]; omega⟩
  have hd : Bounded s d := ⟨1,1,fun i => by simp only [s,one_mul,pow_one]; omega⟩
  have hr : Bounded s r := ⟨1,1,fun i => by simp only [s,one_mul,pow_one]; omega⟩
  have hL : Bounded s L := ⟨1,1,fun i => by simp only [s,one_mul,pow_one]; omega⟩
  have hM : Bounded s (fun i => RepairAffineRounding.gramBits (E i) (r i) 0 (L i)) := by
    unfold RepairAffineRounding.gramBits
    repeat' first | with_reducible assumption | with_reducible apply const | with_reducible apply add hs | with_reducible apply mul | with_reducible apply bits
  have hR := reader_poly hs hE hd hr hL
  have dense := poly_dense hs hr hM (const (s:=s) 0) hR
  have full : Bounded s (fun i => width (E i) (d i) (r i) (L i)) := by
    unfold width CompactRecoveryBits.weightBits
    repeat' first | with_reducible assumption | with_reducible apply const | with_reducible apply add hs | with_reducible apply mul
  obtain ⟨A,k,h⟩ := full
  exact ⟨A,k,fun E d r L => h (E,d,r,L)⟩

/-- The Gram and right-hand-side tables, including the summands and partial
sums that form them, then every recurrence and dense multiplication in the
actual call to conjugate gradients. Rank zero gives the empty solve. -/
def Solve (C : ZMatrix E d) (y : Fin E → ℚ) (L W : ℕ) : Prop :=
  let s := basis C
  let U := s.directions
  let r := s.rank
  let M := RepairAffineRounding.gramBits E r 0 L
  let g := gramTable U
  let op := tableProduct g
  let v := Vector.ofFn (U.transpose.mulVec y)
  let t := TraceBits.traceBits r r M
  let b := M+TraceBits.searchBits r r M
  let a := (3*M+1)*(r+1)
  SupportTableBits.During (List.ofFn C) (SupportTableBits.stepBits E d) ∧
    SupportTableBits.stepBits E d+1≤W ∧
    (∀ i, numdenWidth (y i)≤W) ∧
    (∀ i j (xs : List (Fin E)), xs.length≤E →
      let term := fun e => U e i*U e j
      (∀ e,numdenWidth (term e)≤W) ∧ numdenWidth ((xs.map term).sum)≤W) ∧
    (∀ i (xs : List (Fin E)), xs.length≤E →
      let term := fun e => U e i*y e
      (∀ e,numdenWidth (term e)≤W) ∧ numdenWidth ((xs.map term).sum)≤W) ∧
    a+1≤W ∧ TraceBits.DotTrace v v a ∧ t+1≤W ∧
    (∀ k,k≤r → let z := TraceBits.run op v k
      Fits t z.rho ∧ ∀ i, Fits t (coordinates z.x i) ∧ Fits t (coordinates z.r i) ∧ Fits t (coordinates z.p i)) ∧
    (∀ k,k+1≤r → let z := TraceBits.run op v k
      z.rho≠0 → TraceBits.StepTrace op z t) ∧
    (∀ k,k≤r → ∀ (i : Fin r) (xs : List (Fin r)), xs.length≤r →
      let p := (TraceBits.run op v k).p
      let term := fun j : Fin r => g[i.val][j.val]*coordinates p j
      (∀ j,numdenWidth (term j)≤W) ∧ numdenWidth ((xs.map term).sum)≤W) ∧
    (∀ i, numdenWidth (coordinates (coefficients U y).value i)≤W) ∧
    ∀ j, numdenWidth (coordinates (SignReader.signedAnchor C y).value j)≤W

open private coeff_fits from Multiflow.Optimization.Rounding.DoubleCliqueRepairAffineRounding

private theorem solve (C : ZMatrix E d) (unit : ∀ i j, |C i j|≤1) (y : Fin E → ℚ)
    (L W : ℕ) (input : ∀ e, Fits L (y e)) (room : width E d (basis C).rank L≤W) :
    Solve C y L W := by
  let s := basis C
  let U := s.directions
  let r := s.rank
  let M := RepairAffineRounding.gramBits E r 0 L
  let R := SignCorrectionTrace.readerWidth E d r L
  let T := GramInputRegisters.budget r M 0 R
  let g := gramTable U
  let v := Vector.ofFn (U.transpose.mulVec y)
  let op := tableProduct g
  let t := TraceBits.traceBits r r M
  let b := M+TraceBits.searchBits r r M
  let a := (3*M+1)*(r+1)
  change T+(L+1)*(E+1)+CompactRecoveryBits.weightBits E d L+2≤W at room
  obtain ⟨_,ht,hb,hpartial,hdot,_,hr⟩ := GramInputRegisters.budget_covers r M 0 R
  change t+1≤T at ht
  change b+1≤T at hb
  change (b+1)*r+1≤T at hpartial
  change a+1≤T at hdot
  change R+1≤T at hr
  have tab : SupportTableBits.stepBits E d+1≤W := by dsimp [R,SignCorrectionTrace.readerWidth] at hr; omega
  have coeff : RepairAffineRounding.coefficientBits E r 0 L+1≤W := by
    dsimp [R,SignCorrectionTrace.readerWidth] at hr; omega
  have xl : L+1≤(L+1)*(E+1) := Nat.le_mul_of_pos_right _ (by omega)
  have all : (L+1)*E≤(L+1)*(E+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have rows : E≤(L+1)*E := Nat.le_mul_of_pos_left _ (by omega)
  have unitU (e i) : Fits 0 (U e i) := by
    rw [show U e i = (C e (s.selected i):ℚ) from s.entry e i]
    exact int_fits _ 0 (by simpa using unit e (s.selected i))
  have tr := ProtectedReaderBits.extract_trace C unit y L input
  have I := tr.gram
  refine ⟨tr.elimination,tab,fun i => (fits_length (input i)).trans (by omega),?_,?_,by change a+1≤W; omega,
    dotTrace v v I.rhsFits I.rhsFits,by change t+1≤W; omega,?_,?_,?_,?_,?_⟩
  · intro i j xs len
    have term (e) : Fits 0 (U e i*U e j) := Fits.product (unitU e i) (unitU e j)
    have sum := fits_length (Fits.listSum xs _ 0 (fun e _ => term e))
    simp only [Nat.zero_add,Nat.one_mul] at sum
    exact ⟨fun e => (fits_length (term e)).trans (by omega),sum.trans (by omega)⟩
  · intro i xs len
    have term (e) : Fits L (U e i*y e) := by simpa only [Nat.zero_add] using Fits.product (unitU e i) (input e)
    have sum := fits_length (Fits.listSum xs _ L (fun e _ => term e))
    have len' := Nat.mul_le_mul_left (L+1) len
    exact ⟨fun e => (fits_length (term e)).trans (by omega),sum.trans (by omega)⟩
  · intro k hk
    let z := TraceBits.reserve r r M
    have sz : z≤t := (by omega : z≤3*z+1).trans (Nat.le_mul_of_pos_right _ (by omega))
    dsimp only [z,TraceBits.reserve] at sz
    exact ⟨(TraceBits.norm_fits I hk).widen (by change TraceBits.normBits r r M≤t; omega),
      fun i => ⟨(TraceBits.solution_fits I hk i).widen (by change TraceBits.solutionBits r r M≤t; omega),
        (TraceBits.residual_fits I hk i).widen (by change TraceBits.residualBits r r M≤t; omega),
        (TraceBits.search_fits I hk i).widen (by change TraceBits.searchBits r r M≤t; omega)⟩⟩
  · exact fun k hk => TraceBits.active_step_trace I hk
  · intro k hk i xs len
    let p := (TraceBits.run op v k).p
    have term (j : Fin r) : Fits b (g[i.val][j.val]*coordinates p j) := by
      have h : Fits M (g[i.val][j.val]) := by
        simpa [g,gramTable,Multiflow.AlgorithmArithmetic.InitialBox.Projection.gram] using I.matrixFits i j
      exact Fits.product h (TraceBits.search_fits I hk j)
    have len' : (b+1)*xs.length≤(b+1)*r := Nat.mul_le_mul_left (b+1) len
    have sum := fits_length (Fits.listSum xs _ b (fun j _ => term j))
    exact ⟨fun j => (fits_length (term j)).trans (by omega),sum.trans (by omega)⟩
  · exact fun i => (fits_length (coeff_fits U s.independent y 0 L unitU input i)).trans coeff
  · exact fun j => (fits_length (tr.output j)).trans coeff

/-- The first right-hand side is the materialized capacity vector consumed
by solveRhs. One nonzero integer clears every coordinate of its signed anchor. -/
def Registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let C := (table hn hm c).coeff
  let b := OriginalRecoveryBits.rhsTable G c
  let y := coordinates (Vector.ofFn fun i => (b i:ℚ))
  let L := (Finset.univ.sup c).size
  Solve C y L W ∧ ∃ D : ℤ, D≠0 ∧ |D|≤2^W ∧ ∀ i : Fin (colCount G), ∃ z : ℤ,
    (D:ℚ)*(SignReader.signedAnchor C y).value[i]=z ∧ |z|≤2^W

private theorem physical (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ)
    (room : width (rowCount G) (colCount G) (basis (table hn hm c).coeff).rank (Finset.univ.sup c).size≤W) :
    Registers hn hm c W := by
  let C := (table hn hm c).coeff
  let b := OriginalRecoveryBits.rhsTable G c
  let y := coordinates (Vector.ofFn fun i => (b i:ℚ))
  let L := (Finset.univ.sup c).size
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
  have read : y = fun i => (b i:ℚ) := funext fun i => Vector.getElem_ofFn i.isLt
  have unit (e j) : |C e j|≤1 := by
    rw [show C = matrix hn f.val from SparseCoefficients.compact_coeff hn f.val]
    exact entry_bound hn f.val _ _
  have cap (i) : b i≤2^L := by
    rw [show b i=CompactTightRead.rhs G c i from Vector.getElem_ofFn i.isLt,CompactTightRead.rhs]
    cases (rowNumber G).symm i with
    | inl e => exact (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
    | inr _ => exact Nat.zero_le _
  have inp (i) : Fits L (y i) := by
    rw [read]
    have z : |(b i:ℤ)|≤2^L := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast cap i
    simpa only [Int.cast_natCast] using int_fits (b i:ℤ) L z
  refine ⟨solve C unit y L W inp room,?_⟩
  change ∃ D : ℤ, D≠0 ∧ |D|≤2^W ∧ ∀ i : Fin (colCount G), ∃ z : ℤ,
    (D:ℚ)*(SignReader.signedAnchor C y).value[i]=z ∧ |z|≤2^W
  rw [read]
  obtain ⟨D,nz,small,h⟩ := SignedAnchorBits.signed_anchor_common C unit b L cap
  have z : CompactRecoveryBits.weightBits (rowCount G) (colCount G) L ≤ W := by
    change width _ _ _ L≤W at room; dsimp only [width] at room; omega
  have zero : CompactRecoveryBits.weightBits (rowCount G) (colCount G) 0 ≤
      CompactRecoveryBits.weightBits (rowCount G) (colCount G) L := by
    unfold CompactRecoveryBits.weightBits
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨D,nz,small.trans (pow_le_pow_right₀ (by decide) (zero.trans z)),fun i =>
    let ⟨a,eq,bd⟩ := h i
    ⟨a,eq,bd.trans (pow_le_pow_right₀ (by decide) z)⟩⟩

/-- The sign-repair initializations in the direct and doubled solvers share a
bit bound polynomial in the graph and the originally supplied capacities. -/
theorem both :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      let W := A*(input G c)^k
      Registers hn hm c W ∧ Registers hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) W := by
  obtain ⟨A,k,p⟩ := polynomial
  refine ⟨A*202^k,2*k,?_⟩
  intro n m hn hm G c
  have cover (b : Fin G.nE → ℕ) (cap : (Finset.univ.sup b).size≤(Finset.univ.sup c).size+1) := by
    let C := (table hn hm b).coeff
    let r := (basis C).rank
    let L := (Finset.univ.sup b).size
    have rank : r≤colCount G := ((basis C).rank_le _ _).trans (min_le_right ..)
    have shape := repair_shape G c 0 L (Nat.zero_le _) cap
    have s : 1+rowCount G+colCount G+r+L ≤ 202*(input G c)^2 := by omega
    exact physical hn hm b ((A*202^k)*(input G c)^(2*k)) (calc
      width (rowCount G) (colCount G) r L ≤ A*(1+rowCount G+colCount G+r+L)^k := p ..
      _ ≤ A*(202*(input G c)^2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s k)
      _ = _ := by rw [mul_pow,←pow_mul]; ring)
  exact ⟨cover c (Nat.le_succ _),cover _ (doubled_bits c)⟩

end Multiflow.DoubleClique.SignedAnchorInput
