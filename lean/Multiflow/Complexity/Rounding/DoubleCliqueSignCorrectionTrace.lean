import Multiflow.Complexity.Rounding.DoubleCliqueSignInputStates
import Multiflow.Complexity.Rounding.DoubleCliqueSignCorrectionWidths

/-! Return from a rounded sign query through the exact kernel correction and
the update of the current vector. The query and its corrected direction are
those used by the compact solver. -/
namespace Multiflow.DoubleClique.SignCorrectionTrace
open Matrix SignProtection ProtectedReaderBits CompactTightSystem KernelSnap
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open Multiflow.AlgorithmArithmetic.InitialCentral (SparseNewton.matrix)
open private Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary
open private Multiflow.DoubleClique.SignInputStates.chosenBits from Multiflow.Complexity.Rounding.DoubleCliqueSignInputStates
variable {n m : ℕ} {G : Network n m} {E d : ℕ}

private theorem visit_affine {C : ZMatrix E d} {M : ℕ} {sm : ∀ e j, |C e j|≤M}
    {x : Vec d} {K : ℚ} {scale repair} {t I y}
    (v : Visits C M sm x K scale repair t I y) : (rational C).mulVec y=(rational C).mulVec x := by
  induction v with
  | start => rfl
  | next _ _ _ _ _ _ _ aff _ _ _ ih => exact aff.trans ih

private theorem chosen_affine (C : ZMatrix E d) (I : Finset (Fin d)) (sm : ∀ e i, |C e i|≤2)
    (K : ℕ) (y : Vec d) :
    (rational C).mulVec (Multiflow.DoubleClique.SignInputStates.chosenBits C I sm y K)=(rational C).mulVec y := by
  unfold Multiflow.DoubleClique.SignInputStates.chosenBits RepairExecutionWork.selected
  split
  · have eqn : (fun i : Fin d => (Vector.ofFn y)[i])=y := funext fun i => Vector.getElem_ofFn i.isLt
    rw [eqn]
  · exact rebase_affine _ _

private theorem query_den (K : ℕ) (I : Finset (Fin d)) (a : Vec d) (i : Fin d) :
    (RepairExecutionWork.query K I a i).den ∣ RepairRound.grid d K := by
  let Q := RepairRound.grid d K
  let t := RepairMesh.prepare Q ((K:ℚ)*error I a) a
  simp only [RepairExecutionWork.query,Vector.getElem_ofFn]
  split
  · change (((t.num[i]:ℤ):ℚ)/(Q:ℚ)).den ∣ Q
    have repr : ((t.num[i]:ℤ):ℚ)/(Q:ℚ) = Rat.divInt (t.num[i]) Q := by rw [Rat.divInt_eq_div]; norm_cast
    rw [repr]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  · simp

/-- Each matrix-vector partial sum, the subsequent Gram solve, and the
final subtraction in the kernel correction are computed on this trial.
The last two products and sum are the ones used to update the coefficients. -/
def Returned (C : ZMatrix E d) (cells : AlgorithmArithmetic.InitialCentral.SparseNewton.Entries E d)
    (same : rational C=AlgorithmArithmetic.InitialCentral.SparseNewton.matrix cells)
    (sm : ∀ e i, |C e i|≤2) (I : Finset (Fin d)) (a : Vec d) (ep : 0<error I a)
    (available : ∃ y : Vec d, (rational C).mulVec a=(rational C).mulVec y ∧ ∀ i∈I,0≤y i)
    (W : ℕ) : Prop := by
  let K := StrongFeasibility.scale E d 1
  let Q := RepairRound.grid d K
  let q := RepairExecutionWork.query K I a
  let L := RepairNewtonBits.graphTrialBits E d cells.length 0 2
  have pos : 0<K := RepairSchedule.scale_pos E d 2
  have hoff : d*((E+1).factorial*((E+1)*2^2+1)^(E+1))≤K := by dsimp [K,StrongFeasibility.scale]; omega
  have kernel : KernelSnap.factor E 2≤K := by dsimp [K,StrongFeasibility.scale]; omega
  let oracle := RepairComparisonGrid.repairAuxiliary cells
  let out := RepairWithAuxiliary.runWith C cells same oracle 2 K (by decide) sm pos hoff kernel I a ep available
  exact ∃ (hq : 0<Q) (box : ∀ i, |q i|≤1) (can : ∃ v : Vec d, (rational C).mulVec v=0 ∧
      (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i),
    let t := Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial C cells same oracle q Q hq box can
    let v := coordinates t.point
    let u := (KernelSnap.solve C v).point
    KernelCorrectionBits.Trace C v L ∧ out.point=RepairStateBits.update K I a (coordinates u) ∧
      (∀ i, Fits W (v i) ∧ Fits W (coordinates u i) ∧ Fits W (((K:ℚ)*error I a)*coordinates u i) ∧
        Fits W (out.point i)) ∧
      ∀ e (js : List (Fin d)),js.length≤d →
        Fits W ((js.map fun i => (rational C) e i*v i).sum)

private theorem returned (C : ZMatrix E d) (cells : AlgorithmArithmetic.InitialCentral.SparseNewton.Entries E d)
    (same : rational C=AlgorithmArithmetic.InitialCentral.SparseNewton.matrix cells)
    (unit : ∀ e i, |C e i|≤1) (mat : RepairNewtonBits.EntryFits cells 0)
    (sm : ∀ e i, |C e i|≤2) (I : Finset (Fin d)) (a : Vec d) (ep : 0<error I a)
    (available : ∃ y : Vec d, (rational C).mulVec a=(rational C).mulVec y ∧ ∀ i∈I,0≤y i)
    (B W : ℕ) (input : ∀ i,Fits B (a i) ∧ Fits B (((StrongFeasibility.scale E d 1:ℕ):ℚ)*(error I a)))
    (Lw : let L := RepairNewtonBits.graphTrialBits E d cells.length 0 2
      (L+1)*d≤W ∧ 2*B+RepairStateBits.snapBits E d 0 L+L+1≤W) :
    Returned C cells same sm I a ep available W := by
  let K := StrongFeasibility.scale E d 1
  let Q := RepairRound.grid d K
  let q := RepairExecutionWork.query K I a
  let L := RepairNewtonBits.graphTrialBits E d cells.length 0 2
  let oracle := RepairComparisonGrid.repairAuxiliary cells
  have pos : 0<K := RepairSchedule.scale_pos E d 2
  have hoff : d*((E+1).factorial*((E+1)*2^2+1)^(E+1))≤K := by dsimp [K,StrongFeasibility.scale]; omega
  have kernel : KernelSnap.factor E 2≤K := by dsimp [K,StrongFeasibility.scale]; omega
  obtain ⟨hQ,box,can,eq⟩ := RepairExecutionWork.runWith_query C cells same oracle 2 K (by decide) sm pos hoff kernel I a ep available
  refine ⟨hQ,box,can,?_⟩
  let t := Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial C cells same oracle q Q hQ box can
  let v := coordinates t.point
  let u := (KernelSnap.solve C v).point
  have vf (i) : Fits L (v i) := by
    dsimp only [v,coordinates,t,oracle]
    rw [RepairComparisonGrid.repairAuxiliary_eq]
    exact RepairNewtonBits.graph_trial_fits C cells same 0 mat 2 q hQ box can (query_den K I a) i
  have tr := KernelCorrectionBits.trace C unit v L vf
  change (L+1)*d≤W ∧ 2*B+RepairStateBits.snapBits E d 0 L+L+1≤W at Lw
  refine ⟨tr,eq,?_,fun e js h => (tr.partialSums e js h).widen Lw.1⟩
  intro i
  have move := Fits.product (input i).2 (tr.output i).2
  refine ⟨(vf i).widen (by omega),(tr.output i).2.widen (by omega),move.widen (by omega),?_⟩
  rw [eq]
  exact (Fits.addends (input i).1 move).widen (by omega)


open private Multiflow.DoubleClique.SignReader.protectedColumns Multiflow.DoubleClique.SignReader.extract from Multiflow.Complexity.Rounding.DoubleCliqueSignReader
open private Multiflow.DoubleClique.ProtectedReaderBits.applyReader Multiflow.DoubleClique.ProtectedReaderBits.selected from Multiflow.Complexity.Rounding.DoubleCliqueProtectedReaderBits
open private int_fits from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

abbrev rankOf (C : ZMatrix E d) := Multiflow.DoubleClique.ProtectedReaderBits.selected C |>.rank

private theorem rank_le (C : ZMatrix E d) : rankOf C≤d :=
  ((Multiflow.DoubleClique.ProtectedReaderBits.selected C).rank_le (rational C) (Function.Embedding.refl (Fin E))).trans (min_le_right ..)

structure Products (C : ZMatrix E d) (v : Vec d) (W : ℕ) : Prop where
  each : ∀ e i, Fits W ((rational C) e i*v i)
  partialSum : ∀ e (js : List (Fin d)),js.length≤d →
    Fits W ((js.map fun i => (rational C) e i*v i).sum)
  result : ∀ e,Fits W ((rational C).mulVec v e)

private theorem products (C : ZMatrix E d) (unit : ∀ e i, |C e i|≤1) (v : Vec d) (B W : ℕ)
    (fit : ∀ i,Fits B (v i)) (operand : B≤W) (all : (B+1)*d≤W) : Products C v W := by
  have term (e i) : Fits B ((rational C) e i*v i) := by
    simpa only [Nat.zero_add] using Fits.product (int_fits (C e i) 0 (by simpa using unit e i)) (fit i)
  refine ⟨fun e i => (term e i).widen operand,?_,fun e => (sumFits _ _ (term e)).widen all⟩
  intro e js len
  exact (Fits.listSum js _ B (fun i _ => term e i)).widen ((Nat.mul_le_mul_left _ len).trans all)

def Rebased (C : ZMatrix E d) (I : Finset (Fin d)) (sm : ∀ e i, |C e i|≤2)
    (x : Vec d) (B W : ℕ) :=
  let mask := masked I x
  let y := (rational C).mulVec mask
  let P := Multiflow.DoubleClique.SignReader.protectedColumns C I
  let u := Multiflow.DoubleClique.ProtectedReaderBits.applyReader P y
  let r := y-(rational C).mulVec u
  let v := Multiflow.DoubleClique.ProtectedReaderBits.applyReader C r
  let Y := (B+1)*d
  let X := RepairAffineRounding.coefficientBits E (rankOf P) 0 Y
  let R := Y+(X+1)*d+1
  let Z := RepairAffineRounding.coefficientBits E (rankOf C) 0 R
  Products C mask W ∧ ExtractTrace P y Y ∧ Products C u W ∧ ExtractTrace C r R ∧
    readerWidth E d (rankOf P) Y≤W ∧ readerWidth E d (rankOf C) R≤W ∧
    (∀ e, Fits W (r e)) ∧ ∀ i,Fits W (u i+v i) ∧ Fits W (x i-mask i) ∧
      Fits W (rebase (SignReader.build C I 2 sm) x i) ∧ Z≤W

private theorem coords {k : ℕ} (f : Fin k → ℚ) : coordinates (Vector.ofFn f)=f :=
  funext fun i => Vector.getElem_ofFn i.isLt

theorem rebase_registers (C : ZMatrix E d) (unit : ∀ e i, |C e i|≤1) (I : Finset (Fin d))
    (sm : ∀ e i, |C e i|≤2) (x : Vec d) (B W nz : ℕ) (pre : ∀ i,Fits B (x i))
    (all : afterWidth E d nz B (rankOf (Multiflow.DoubleClique.SignReader.protectedColumns C I)) (rankOf C)≤W) :
    Rebased C I sm x B W := by
  let mask := masked I x
  let y := (rational C).mulVec mask
  let P := Multiflow.DoubleClique.SignReader.protectedColumns C I
  let u := Multiflow.DoubleClique.ProtectedReaderBits.applyReader P y
  let r := y-(rational C).mulVec u
  let v := Multiflow.DoubleClique.ProtectedReaderBits.applyReader C r
  let Y := (B+1)*d
  let X := RepairAffineRounding.coefficientBits E (rankOf P) 0 Y
  let R := Y+(X+1)*d+1
  let Z := RepairAffineRounding.coefficientBits E (rankOf C) 0 R
  have enough : 10*(B+RepairNewtonBits.graphTrialBits E d nz 0 2+
      RepairStateBits.snapBits E d 0 (RepairNewtonBits.graphTrialBits E d nz 0 2)+
      (RepairNewtonBits.graphTrialBits E d nz 0 2+1)*d+Y+X+(X+1)*d+R+Z+1)+
      readerWidth E d (rankOf P) Y+readerWidth E d (rankOf C) R+
      readerWidth E d (rankOf C) ((RepairNewtonBits.graphTrialBits E d nz 0 2+1)*d)≤W := all
  have maskfits (i) : Fits B (mask i) := by
    by_cases h : i∈I
    · simpa [mask,masked,h] using pre i
    · simp only [mask,masked,if_neg h]
      exact (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)
  have yFit (e) : Fits Y (y e) := by
    apply sumFits _ _
    intro j
    simpa only [Nat.zero_add] using Fits.product (int_fits (C e j) 0 (by simpa using unit e j)) (maskfits j)
  have pr := ProtectedReaderBits.extract_trace P (fun e j => by
    by_cases h : j∈I <;> simp [P,Multiflow.DoubleClique.SignReader.protectedColumns,h,unit]) y Y yFit
  have uFit (j) : Fits X (u j) := pr.output j
  have residual (e) : Fits R (r e) := by
    change Fits _ (y e-(rational C).mulVec u e)
    rw [sub_eq_add_neg]
    exact Fits.addends (yFit e) (sumFits _ _ (fun j => by
      simpa only [Nat.zero_add] using Fits.product (int_fits (C e j) 0 (by simpa using unit e j)) (uFit j))).opposite
  have final := ProtectedReaderBits.extract_trace C unit r R residual
  have rebase_value (i) : rebase (SignReader.build C I 2 sm) x i = (x i-mask i)+(u i+v i) := by
    simp only [rebase,rebaseTable,SignReader.build,SignReader.readWork,Multiflow.DoubleClique.ProtectedReaderBits.applyReader,
      Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,coords,coordinates,mask,u,r,v,P,y]
    rfl
  refine ⟨products _ unit _ B W maskfits (by omega) (by change Y≤_; omega),pr,
    products _ unit _ X W uFit (by omega) (by omega),final,by change readerWidth E d (rankOf P) Y≤W; omega,
    by change readerWidth E d (rankOf C) R≤W; omega,
    fun e => (residual e).widen (by omega),?_⟩
  intro i
  have uv : Fits (X+Z+1) (u i+v i) := Fits.addends (uFit i) (final.output i)
  have diff : Fits (B+B+1) (x i-mask i) := by
    simpa only [sub_eq_add_neg] using Fits.addends (pre i) (maskfits i).opposite
  refine ⟨uv.widen (by omega),diff.widen (by omega),?_,by change Z≤W; omega⟩
  rw [rebase_value]
  exact (Fits.addends diff uv).widen (by omega)


/-- Arithmetic inside the two rebasing reads and the subsequent return
from a positive-error query at each reached state of the physical solve. -/
def Registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) :=
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let T := SparseCoefficients.compact hn f
  let b := fun i => (OriginalRecoveryBits.rhsTable G c i:ℚ)
  let x := coordinates (SignReader.signedAnchor T.coeff (coordinates (Vector.ofFn b))).value
  let E := rowCount G
  let d := colCount G
  let K := StrongFeasibility.scale E d 1
  let L := RepairNewtonBits.graphTrialBits E d T.cells.length 0 2
  ∀ same unit can t I y, SignInputStates.ProductionVisits T.coeff T.cells same unit x can t I y →
    let sm := fun e i => (unit e i).trans (by norm_num : (1:ℤ) ≤ 2)
    let a := Multiflow.DoubleClique.SignInputStates.chosenBits T.coeff I sm y K
    ∃ B U : ℕ, U≤W ∧ B≤U ∧ Rebased T.coeff I sm y B U ∧
      readerWidth E d (rankOf T.coeff) ((L+1)*d)≤U ∧
      ∀ ep : 0<error I a, ∃ available, Returned T.coeff T.cells same sm I a ep available U

theorem Registers.mono {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {v w : ℕ}
    (h : Registers hn hm c v) (le : v≤w) : Registers hn hm c w := by
  unfold Registers at *
  dsimp only at *
  intro same unit can t I y visit
  obtain ⟨B,U,limit,rest⟩ := h same unit can t I y visit
  exact ⟨B,U,limit.trans le,rest⟩

private theorem original (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (B W : ℕ)
    (pre : SignInputStates.Registers hn hm c B)
    (all : let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
      let T := SparseCoefficients.compact hn f
      ∀ u≤colCount G, ∀ v≤colCount G, afterWidth (rowCount G) (colCount G) T.cells.length B u v ≤ W) :
    Registers hn hm c W := by
  let E := rowCount G
  let d := colCount G
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let T := SparseCoefficients.compact hn f
  let b := fun i => (OriginalRecoveryBits.rhsTable G c i:ℚ)
  let x := coordinates (SignReader.signedAnchor T.coeff (coordinates (Vector.ofFn b))).value
  let K := StrongFeasibility.scale E d 1
  let L := RepairNewtonBits.graphTrialBits E d T.cells.length 0 2
  unfold Registers
  dsimp only
  intro same unit can t I y visit
  let sm := fun e i => (unit e i).trans (by norm_num : (1:ℤ)≤2)
  let a := Multiflow.DoubleClique.SignInputStates.chosenBits T.coeff I sm y K
  let P := Multiflow.DoubleClique.SignReader.protectedColumns T.coeff I
  let u := rankOf P
  let v := rankOf T.coeff
  let U := afterWidth E d T.cells.length B u v
  have size : U≤W := all u (rank_le P) v (rank_le T.coeff)
  let Y := (B+1)*d
  let X := RepairAffineRounding.coefficientBits E u 0 Y
  let R := Y+(X+1)*d+1
  let Z := RepairAffineRounding.coefficientBits E v 0 R
  have eqn : U = 10*(B+L+RepairStateBits.snapBits E d 0 L+(L+1)*d+Y+X+(X+1)*d+R+Z+1)+
      readerWidth E d u Y + readerWidth E d v R + readerWidth E d v ((L+1)*d) := rfl
  have stage := pre same unit can t I y visit
  refine ⟨B,U,size,by omega,rebase_registers T.coeff unit I sm y B U T.cells.length stage.current le_rfl,
    by change readerWidth E d v ((L+1)*d)≤U; omega,?_⟩
  intro ep
  have aff : (rational T.coeff).mulVec y=(rational T.coeff).mulVec x := visit_affine ((SignInputStates.production_iff ..).mp visit)
  obtain ⟨z,eq,nn⟩ := can
  have available : ∃ z' : Vec d, (rational T.coeff).mulVec a=(rational T.coeff).mulVec z' ∧ ∀ i∈I,0≤z' i :=
    ⟨z,((chosen_affine T.coeff I sm K y).trans aff).trans eq,fun i _ => nn i⟩
  refine ⟨available,returned _ _ same unit (RepairNewtonBits.compact_entries hn f) sm I a ep available B U ?_ ?_⟩
  · intro i
    exact ⟨(stage.query i).1,(stage.query i).2.1⟩
  · change (L+1)*d≤U ∧ 2*B+RepairStateBits.snapBits E d 0 L+L+1≤U
    omega

/-- Both uses of the compact solver bound the recomputed basis, the
kernel return and its multiplication into the old state by one input polynomial. -/
theorem both :
    ∃ A j : ℕ, ∀ {n m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ),
      Registers hn hm c (A*(InputPolynomial.input G c)^j) ∧
      Registers hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) (A*(InputPolynomial.input G c)^j) := by
  obtain ⟨C,k,starts⟩ := SignInputStates.both
  obtain ⟨A,j,bound⟩ := after_polynomial
  refine ⟨A*(300+C)^j,(2+k)*j,?_⟩
  intro n m G hn hm c
  let N := InputPolynomial.input G c
  let B := C*N^k
  let s := 1+G.nV+G.nE
  let l := 1+Nat.clog 2 s
  have pos : 0<N := by dsimp [N,InputPolynomial.input]; omega
  have sn : s≤N := by dsimp [s,N,InputPolynomial.input]; omega
  have cg : Nat.clog 2 s≤s := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
  have ln : l≤N := by dsimp [l,s,N,InputPolynomial.input] at *; omega
  have one (v : Fin G.nE→ℕ) (start : SignInputStates.Registers hn hm v B) :
      Registers hn hm v (A*(300+C)^j*N^((2+k)*j)) := by
    apply original hn hm v B _ start
    dsimp only
    let E := rowCount G
    let d := colCount G
    let f := (OptimizedPricing.RoundedGridReply.original hn hm v).1.val
    let nz := (SparseCoefficients.compact hn f).cells.length
    intro u hu r hr
    have dim := (CompactRepairBudget.shape G nz 2 (SparseCoefficients.compact_length hn f) le_rfl).1
    change 2+E+d+nz≤100*s*l at dim
    have size : 2+E+d+nz≤100*N^2 := dim.trans (by rw [pow_two,←Nat.mul_assoc]; gcongr)
    let U := N^(2+k)
    have sw : N^2≤U := Nat.pow_le_pow_right pos (Nat.le_add_right ..)
    have bw : N^k≤U := Nat.pow_le_pow_right pos (Nat.le_add_left ..)
    have dims : 2+E+d+nz≤100*U := size.trans (Nat.mul_le_mul_left 100 sw)
    have bw' : B≤C*U := Nat.mul_le_mul_left C bw
    change u≤d at hu
    change r≤d at hr
    have total : 1+E+d+nz+B+u+r≤(300+C)*U := by rw [Nat.add_mul]; omega
    refine (bound E d nz B u r).trans ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left total j)).trans_eq ?_)
    dsimp only [U]; rw [mul_pow,←pow_mul]; ring
  exact ⟨one c (starts hn hm c).1,one _ (starts hn hm c).2⟩

end Multiflow.DoubleClique.SignCorrectionTrace
