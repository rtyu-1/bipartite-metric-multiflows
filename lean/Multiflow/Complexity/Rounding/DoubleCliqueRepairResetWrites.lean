import Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters

/-! After a comparison-grid projection, the solver subtracts the projected
primal displacement before adding the base point. On the dual side it adds
the projected displacement directly. Follow both calculations through the
coordinates stored for the next iteration. -/
namespace Multiflow.DoubleClique.RepairResetWrites

open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (Table tableProduct)
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate steps)
open RepairComparisonGrid (Grid setup runWith)
open RepairComparisonGridBits (gridVector cellBits ResetTrace)
open RepairNewtonBits RepairInputRegisters RepairExecutionWork CompactTightSystem
open InputPolynomial (numdenWidth)
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private RepairNewtonBits.signAnchor_fits from Multiflow.Complexity.Rounding.DoubleCliqueRepairPhaseTrace
open private RepairInputRegisters.phase_mem RepairInputRegisters.query_eq from Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters

variable {n m : ℕ} {G : Network n m}

/-- Read the rounded vectors, the cached dense products, all three final
field operations, and the two coordinates actually passed to the next step. -/
def Writes {M : ℕ} (g : Grid) (T : Table M) (base trial out : Point M) (W : ℕ) : Prop :=
  let x := gridVector g trial.x base.x
  let s := gridVector g trial.s base.s
  let px := (tableProduct T x).value
  let ps := (tableProduct T s).value
  ∀ i : Fin M,
    numdenWidth (x[i]-px[i])≤W ∧ numdenWidth (base.x[i]+(x[i]-px[i]))≤W ∧
    numdenWidth (base.s[i]+ps[i])≤W ∧ out.x[i]=base.x[i]+(x[i]-px[i]) ∧
      out.s[i]=base.s[i]+ps[i]

private theorem stored {M : ℕ} (g : Grid) (T : Table M) (base trial : Point M) (i : Fin M) :
    let x := gridVector g trial.x base.x
    let s := gridVector g trial.s base.s
    let px := (tableProduct T x).value
    let ps := (tableProduct T s).value
    let out := (RepairComparisonGrid.reset g T base trial).value
    out.x[i]=base.x[i]+(x[i]-px[i]) ∧ out.s[i]=base.s[i]+ps[i] := by
  dsimp only
  constructor <;> exact Vector.getElem_ofFn i.isLt

private theorem written {M k B Z P W : ℕ} {base trial : Point M} {T : Table M}
    (anchor : PointFits base B) (trace : ResetTrace T base trial k B Z P)
    (b : B+1≤W) (c : cellBits M k (Z+B+1)+1≤W)
    (p : (P+cellBits M k (Z+B+1)+1)*M+1≤W) :
    let g := (setup M k).value
    Writes g T base trial (RepairComparisonGrid.reset g T base trial).value (3*W) := by
  let g := (setup M k).value
  let x := gridVector g trial.x base.x
  let s := gridVector g trial.s base.s
  let px := (tableProduct T x).value
  let ps := (tableProduct T s).value
  let L := cellBits M k (Z+B+1)
  dsimp only [Writes]
  intro i
  have xi : Fits L x[i] := by
    simpa only [x,g,gridVector,Vector.getElem_ofFn,Fin.getElem_fin] using (trace.primal i).final
  have xp : Fits ((P+L+1)*M) px[i] := trace.primalRead.output i
  have sp : Fits ((P+L+1)*M) ps[i] := trace.dualRead.output i
  have residual : Fits (L+((P+L+1)*M)+1) (x[i]-px[i]) := by
    simpa only [sub_eq_add_neg] using Fits.addends xi xp.opposite
  have hx := InputPolynomial.fits_length (Fits.addends (anchor.primal i) residual)
  have hs := InputPolynomial.fits_length (Fits.addends (anchor.dual i) sp)
  have hres := InputPolynomial.fits_length residual
  change numdenWidth (x[i]-px[i])≤3*W ∧ numdenWidth (base.x[i]+(x[i]-px[i]))≤3*W ∧
    numdenWidth (base.s[i]+ps[i])≤3*W ∧ _ ∧ _
  change L+1≤W at c
  change (P+L+1)*M+1≤W at p
  exact ⟨hres.trans (by omega),hx.trans (by omega),hs.trans (by omega),stored g T base trial i⟩

/-- Only a query that enters the phase executes these writes. The output
is the point returned by the physical loop at index j+1. -/
def Registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let M := symDim (RepairTrial.count E d)
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let A := signCells (SparseCoefficients.compact hn f).cells
  let T := (CachedRepairProjection.prepare A).value
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let g := (setup M k).value
  ∀ q ∈ phases E Q (PhysicalRepairExecutionWork.run hn hm c).val.queries,
    let base := signAnchor E q
    let state := fun j => (runWith A T g base (rate M) j).value
    ∀ j<steps M ratio, Writes g T base (nextPoint A (state j) (rate M)) (state (j+1)) W

set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
theorem of_registers {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (known : RepairInputRegisters.Registers hn hm c W) : Registers hn hm c (3*W) := by
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let m := RepairTrial.count E d
  let M := symDim m
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let A := signCells (SparseCoefficients.compact hn f).cells
  let B := signAnchorBits m (2*Q.size)
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let H := phaseInputBits M (d+m) A.length 1 B k (steps M ratio)
  let Z := readoutBits M (d+m) A.length H
  let P := CachedRepairProjectionBits.entryBits M (d+m) (2*A.length)
  let L := cellBits M k (Z+B+1)
  have budget (b : ℕ) (h : b ∈ widths M (d+m) A.length H k B) : b+1≤W := known.2.2 b h
  have b := budget B (by simp [widths])
  have l := budget L (by simp [L,Z,widths])
  have p := budget ((P+L+1)*M) (by simp [P,L,Z,widths])
  dsimp only [Registers]
  intro q hq j live
  have seen := RepairInputRegisters.phase_mem _ _ _ _ hq
  obtain ⟨I,a,eq⟩ := (PhysicalRepairExecutionWork.run hn hm c).val.origin q seen
  have anchor : PointFits (signAnchor E q) B := by
    rw [eq,RepairInputRegisters.query_eq]
    apply RepairNewtonBits.signAnchor_fits
    intro i
    exact (signQuery_bits _ (RepairSchedule.precision_pos _ _ 2) _ _ _ i).2
  exact written anchor ((known.2.1 q hq j live).2) b l p

/-- Both capacity branches use a single polynomial in the undoubled input. -/
theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ),
      Registers hn hm c (C*(InputPolynomial.input G c)^k) ∧
      Registers hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,h⟩ := RepairInputRegisters.both
  refine ⟨3*C,k,?_⟩
  intro n m G hn hm c
  rw [Nat.mul_assoc]
  exact ⟨of_registers (h hn hm c).1,of_registers (h hn hm c).2⟩

end Multiflow.DoubleClique.RepairResetWrites
