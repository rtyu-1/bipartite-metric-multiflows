import Multiflow.Complexity.Pricing.DoubleCliqueReaderExecution
import Multiflow.Complexity.Rounding.DoubleCliqueSignExecutionSpine

/-! Scalar executions of the signed preimage, exact kernel correction, and
the two-stage protected reader. All selected ranks come from their actual
elimination, including empty or rank-deficient matrices. -/
namespace Multiflow.DoubleClique.ReaderExecution

open Matrix KernelSnap DenseReadExecution InputPolynomial
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open SignedAnchorInput (basis)
open private SignReader.extract SignReader.protectedColumns from Multiflow.Complexity.Rounding.DoubleCliqueSignReader
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits
  from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private CompactRecoveryBits.int_fits from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private SignedAnchorInput.solve from Multiflow.Complexity.Rounding.DoubleCliqueSignedAnchorInput
variable {E d r n m : ℕ} {G : Network n m}

def evaluate (v : Fin d→ℚ) : Output (Vector ℚ d) := vector fun i => ⟨v i,[v i]⟩

theorem evaluate_value (v : Fin d→ℚ) : (evaluate v).value=Vector.ofFn v := vector_value _

theorem evaluate_registers (v : Fin d→ℚ) (P : ℚ→Prop) (bound : ∀ i,P (v i)) :
    ∀ q∈(evaluate v).writes,P q :=
  vector_registers _ _ (fun i q h => by simpa using (show q=v i from List.mem_singleton.mp h) ▸ bound i)

def matrixRun (C : ZMatrix E d) (v : Fin d→ℚ) : Output (Vector ℚ E) :=
  vector fun e => sum (fun j => (rational C) e j*v j) (List.finRange d)

theorem matrix_value (C : ZMatrix E d) (v : Fin d→ℚ) :
    (matrixRun C v).value=Vector.ofFn ((rational C).mulVec v) := by
  simp only [matrixRun,vector_value,sum_all]; rfl

private theorem of_width {v : ℚ} {W : ℕ} (h : numdenWidth v≤W) : Fits W v :=
  Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes ((le_max_left ..).trans h) ((le_max_right ..).trans h)

private theorem coords {f : Fin r→ℚ} : coordinates (Vector.ofFn f)=f := funext fun i => Vector.getElem_ofFn i.isLt

theorem matrix_registers (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (v : Fin d→ℚ)
    (L : ℕ) (input : ∀ j, Fits L (v j)) :
    (∀ q∈(matrixRun C v).writes, numdenWidth q≤L+(L+1)*d+1) ∧
    ∀ e, Fits ((L+1)*d) ((rational C).mulVec v e) := by
  have term (e j) : Fits L ((rational C) e j*v j) := by
    have mat : Fits 0 ((rational C) e j) := CompactRecoveryBits.int_fits _ 0 (by simpa using unit e j)
    simpa only [Nat.zero_add] using Fits.product mat (input j)
  refine ⟨?_,fun e => Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ (term e)⟩
  refine vector_registers _ _ ?_
  intro e
  refine sum_registers _ _ ?_ ?_ (List.finRange d) (List.length_finRange.le)
  · intro j
    exact (InputPolynomial.fits_length (term e j)).trans (by omega)
  · intro js len
    have le := Nat.mul_le_mul_left (L+1) len
    exact (InputPolynomial.fits_length (Fits.listSum js _ L (fun i _ => term e i))).trans (by omega)

def snapRun (C : ZMatrix E d) (v : Fin d→ℚ) : Output (Vector ℚ d) :=
  let picked := select C
  let y := matrixRun C v
  let read := readSelected C picked.value (coordinates y.value)
  let point := evaluate fun j => v j-read.value[j]
  ⟨point.value,picked.writes++y.writes++read.writes++point.writes⟩

theorem snap_value (C : ZMatrix E d) (v : Fin d→ℚ) : (snapRun C v).value=(KernelSnap.solve C v).point := by
  simp only [snapRun,select_value,matrix_value,coords,picked_value,evaluate_value]
  unfold KernelSnap.solve SignReader.extract
  simp only [coords,Fin.getElem_fin,Vector.getElem_ofFn]

def snapWidth (C : ZMatrix E d) (L : ℕ) :=
  let Y := (L+1)*d
  let B := SignedAnchorInput.width E d (basis C).rank Y
  L+Y+B+3

theorem snap_registers (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (v : Fin d→ℚ)
    (L : ℕ) (input : ∀ j, Fits L (v j)) : ∀ q∈(snapRun C v).writes, numdenWidth q≤snapWidth C L := by
  let y := (rational C).mulVec v
  let Y := (L+1)*d
  let B := SignedAnchorInput.width E d (basis C).rank Y
  obtain ⟨mat,yfits⟩ := matrix_registers C unit v L input
  have reg := SignedAnchorInput.solve C unit y Y B yfits le_rfl
  have output := reg
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,readout⟩ := output
  intro q hit
  change numdenWidth q≤L+Y+B+3
  simp only [snapRun,select_value,matrix_value,coords,picked_value] at hit
  rcases List.mem_append.mp hit with before|store
  · rcases List.mem_append.mp before with prepare|read
    · rcases List.mem_append.mp prepare with choose|cells
      · exact (select_registers C unit y reg _ choose).trans (by omega)
      · exact (mat _ cells).trans (by dsimp only [Y];omega)
    · exact (picked_registers C y Y B reg _ read).trans (by omega)
  · apply evaluate_registers _ _ _ q store
    intro i
    have coeff : Fits B (SignReader.extract C y).value[i] := of_width (readout i)
    have diff := InputPolynomial.fits_length (Fits.addends (input i) coeff.opposite)
    simpa only [←sub_eq_add_neg] using diff.trans (by omega : L+B+1+1≤L+Y+B+3)

private theorem extract_output (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (x : Fin E→ℚ)
    {L : ℕ} (input : ∀ e,Fits L (x e)) :
    ∀ j : Fin d, Fits (SignedAnchorInput.width E d (basis C).rank L) ((extractRun C x).value[j]) := by
  have reg := SignedAnchorInput.solve C unit x L _ input le_rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,output⟩ := reg
  rw [extract_value]
  exact fun j => of_width (output j)

private theorem protected_unit (C : ZMatrix E d) (I : Finset (Fin d)) (unit : ∀ e j, |C e j|≤1) :
    ∀ e j, |SignReader.protectedColumns C I e j|≤1 := by
  intro e j
  unfold SignReader.protectedColumns
  split <;> first | exact unit e j | norm_num

def readRun (C : ZMatrix E d) (I : Finset (Fin d)) (y : Fin E→ℚ) : Output (Vector ℚ d) :=
  let first := extractRun (SignReader.protectedColumns C I) y
  let product := matrixRun C (coordinates first.value)
  let residual := evaluate fun e => y e-product.value[e]
  let second := extractRun C (coordinates residual.value)
  let out := evaluate fun i => first.value[i]+second.value[i]
  ⟨out.value,first.writes++product.writes++residual.writes++second.writes++out.writes⟩

theorem read_value (C : ZMatrix E d) (I : Finset (Fin d)) (y : Fin E→ℚ) :
    (readRun C I y).value=(SignReader.readWork C I y).value := by
  simp only [readRun,extract_value,matrix_value,evaluate_value,coords,Fin.getElem_fin,Vector.getElem_ofFn]
  unfold SignReader.readWork
  simp only [coords,Fin.getElem_fin,Vector.getElem_ofFn]

def readWidth (C : ZMatrix E d) (I : Finset (Fin d)) (L : ℕ) :=
  let F := SignedAnchorInput.width E d (basis (SignReader.protectedColumns C I)).rank L
  let Y := (F+1)*d
  let Z := L+Y+1
  let B := SignedAnchorInput.width E d (basis C).rank Z
  4+L+F+Y+Z+B

theorem read_registers (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (I : Finset (Fin d)) (y : Fin E→ℚ)
    (L : ℕ) (input : ∀ e, Fits L (y e)) :
    (∀ v∈(readRun C I y).writes,numdenWidth v≤readWidth C I L) ∧
      ∀ j : Fin d, Fits (readWidth C I L) (readRun C I y).value[j] := by
  let P := SignReader.protectedColumns C I
  let a := extractRun P y
  let F := SignedAnchorInput.width E d (basis P).rank L
  let Y := (F+1)*d
  let product := matrixRun C (coordinates a.value)
  let res := evaluate fun e => y e-product.value[e]
  let Z := L+Y+1
  let B := SignedAnchorInput.width E d (basis C).rank Z
  let b := extractRun C (coordinates res.value)
  let W := readWidth C I L
  have room : W=4+L+F+Y+Z+B := rfl
  have fu := protected_unit C I unit
  have good : ∀ j,Fits F (coordinates a.value j) := extract_output P fu y input
  obtain ⟨mat,w⟩ := matrix_registers C unit _ F good
  have sub (e : Fin E) : Fits Z (y e-product.value[e]) := by
    have cell : product.value[e]=((rational C).mulVec (coordinates a.value)) e := by
      simp only [product,matrix_value,Fin.getElem_fin,Vector.getElem_ofFn]
    rw [cell,sub_eq_add_neg]; exact Fits.addends (input e) (w e).opposite
  have zfit (e) : Fits Z (coordinates res.value e) := by
    simpa only [res,evaluate_value,coords] using sub e
  have second : ∀ i : Fin d, Fits B (b.value[i]) := extract_output C unit (coordinates res.value) zfit
  have result (i : Fin d) : Fits (F+B+1) (a.value[i]+b.value[i]) := Fits.addends (good i) (second i)
  have stores : ∀ v∈(readRun C I y).writes,numdenWidth v≤W := by
    intro v hit
    change v∈a.writes++product.writes++res.writes++b.writes++(evaluate fun i : Fin d => a.value[i]+b.value[i]).writes at hit
    rcases List.mem_append.mp hit with before|final
    · rcases List.mem_append.mp before with early|late
      · rcases List.mem_append.mp early with start|residual
        · rcases List.mem_append.mp start with init|m
          · exact (extract_registers P fu y L F input le_rfl _ init).trans (by omega)
          · exact (mat _ m).trans (by change F+Y+1≤W;omega)
        · exact evaluate_registers _ (fun q => numdenWidth q≤W) (fun e => (InputPolynomial.fits_length (sub e)).trans (show Z+1≤W by omega)) _ residual
      · exact (extract_registers C unit _ Z B zfit le_rfl _ late).trans (by omega)
    · exact evaluate_registers _ (fun q => numdenWidth q≤W) (fun i => (InputPolynomial.fits_length (result i)).trans (show F+B+1+1≤W by omega)) _ final
  refine ⟨stores,fun j => ?_⟩
  change Fits W ((evaluate fun i : Fin d => a.value[i]+b.value[i]).value[j])
  rw [evaluate_value]
  simpa only [Fin.getElem_fin,Vector.getElem_ofFn] using (result j).widen (show F+B+1≤W by omega)

def rebaseRun (C : ZMatrix E d) (I : Finset (Fin d)) (x : Fin d→ℚ) : Output (Vector ℚ d) :=
  let mask := evaluate (SignProtection.masked I x)
  let image := matrixRun C (coordinates mask.value)
  let read := readRun C I (coordinates image.value)
  let final := vector fun i : Fin d =>
    let residual := x i-mask.value[i]
    let sum := residual+read.value[i]
    ⟨sum,[residual,sum]⟩
  ⟨final.value,mask.writes++image.writes++read.writes++final.writes⟩

theorem rebase_value (C : ZMatrix E d) (I : Finset (Fin d)) (x : Fin d→ℚ) (M : ℕ)
    (unit : ∀ e j, |C e j|≤M) :
    (rebaseRun C I x).value=SignProtection.rebaseTable (SignReader.build C I M unit) x := by
  simp only [rebaseRun,evaluate_value,vector_value,matrix_value,read_value,coords,Fin.getElem_fin,Vector.getElem_ofFn]
  simp only [SignProtection.rebaseTable,SignReader.build_apply,Fin.getElem_fin,Vector.getElem_ofFn]

def rebaseWidth (C : ZMatrix E d) (I : Finset (Fin d)) (L : ℕ) :=
  let Y := (L+1)*d
  2*L+Y+readWidth C I Y+4

theorem rebase_registers (C : ZMatrix E d) (unit : ∀ e j, |C e j|≤1) (I : Finset (Fin d))
    (x : Fin d→ℚ) (L : ℕ) (input : ∀ i,Fits L (x i)) :
    ∀ v∈(rebaseRun C I x).writes,numdenWidth v≤rebaseWidth C I L := by
  let Y := (L+1)*d
  let mask := SignProtection.masked I x
  let y := (rational C).mulVec mask
  let R := readWidth C I Y
  have masked (i) : Fits L (mask i) := by
    dsimp only [mask,SignProtection.masked]; split
    · exact input i
    · exact (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)
  obtain ⟨mat,ybound⟩ := matrix_registers C unit mask L masked
  obtain ⟨rs,rbound⟩ := read_registers C unit I y Y ybound
  intro v hit
  change numdenWidth v≤2*L+Y+R+4
  simp only [rebaseRun,evaluate_value,coords,matrix_value,Fin.getElem_fin,Vector.getElem_ofFn] at hit
  rcases List.mem_append.mp hit with before|final
  · rcases List.mem_append.mp before with initial|call
    · rcases List.mem_append.mp initial with m|h
      · exact evaluate_registers _ (fun q => numdenWidth q≤2*L+Y+R+4) (fun i => (InputPolynomial.fits_length (masked i)).trans (show L+1≤2*L+Y+R+4 by omega)) _ m
      · exact (mat _ h).trans (by change L+Y+1≤_;omega)
    · exact (rs _ call).trans (by omega)
  · apply vector_registers _ _ _ v final
    intro i q mem
    have sub : Fits (L+L+1) (x i-mask i) := by rw [sub_eq_add_neg];exact Fits.addends (input i) (masked i).opposite
    rcases List.mem_cons.mp mem with rfl|last
    · exact (InputPolynomial.fits_length sub).trans (by omega)
    · rw [List.mem_singleton] at last
      exact last ▸ (InputPolynomial.fits_length (Fits.addends sub (rbound i))).trans (by change L+L+1+R+1+1≤_;omega)

end Multiflow.DoubleClique.ReaderExecution
