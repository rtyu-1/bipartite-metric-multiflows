import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds
import Multiflow.Complexity.Rounding.DoubleCliqueRepairLoopExecution
import Multiflow.Complexity.Registers.DoubleCliqueEliminationExecution
import Multiflow.Optimization.Rounding.DoubleCliqueTrialNormalization
import Multiflow.Optimization.FlowRecovery.DoubleCliquePhysicalRepairExecutionWork
import Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution

/-! The ordered protected states, their actual trial queries and the terminal
point passed to the support encoder in the original sparse solve. -/
namespace Multiflow.DoubleClique.SignExecutionSpine

open SignProtection KernelSnap CompactTightSystem
open Multiflow.AlgorithmArithmeticCG (coordinates)
open private SignProtection.Progress SignProtection.Progress.done SignProtection.Progress.more
  SignProtection.advance from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection
open private RepairExecutionWork.follow from Multiflow.Complexity.Rounding.DoubleCliqueRepairExecutionWork
open private SignCorrectionTrace.query_den from Multiflow.Complexity.Rounding.DoubleCliqueSignCorrectionTrace
variable {E d n m : ℕ} {G : Network n m}

/-- A site is justified by the actual continuation decisions leading to it. -/
structure Site (seen : ℕ → Finset (Fin d) → Vec d → Prop) where
  depth : ℕ
  active : Finset (Fin d)
  point : Vec d
  reached : seen depth active point

/-- A positive round either finishes after preparing its anchor or issues
one trial and continues on its returned point after protecting an index. -/
inductive Trail (seen : ℕ → Finset (Fin d) → Vec d → Prop) where
  | stop (s : Site seen)
  | rebase (s : Site seen) (result : Vec d)
  | pivot (s : Site seen) (anchor : Vec d) (index : Fin d) (rest : Trail seen)

variable {seen : ℕ → Finset (Fin d) → Vec d → Prop}

def Trail.result : Trail seen → Vec d
  | .stop s => s.point
  | .rebase _ z => z
  | .pivot _ _ _ rest => rest.result

def Trail.queries (asked : Finset (Fin d) → Vec d → Vec d) : Trail seen → List (Vec d)
  | .stop _ | .rebase _ _ => []
  | .pivot s anchor _ rest => asked s.active anchor :: rest.queries asked

def Trail.sites : Trail seen → List (Site seen)
  | .stop s | .rebase s _ => [s]
  | .pivot s _ _ rest => s :: rest.sites

def Trail.head : Trail seen → Site seen
  | .stop s | .rebase s _ | .pivot s _ _ _ => s

/-- The correction at a pivot becomes the very next stored point, with that
pivot removed from the active coordinates and the depth advanced by one. -/
def Trail.links (respond : Finset (Fin d) → Vec d → Vec d → Prop) : Trail seen → Prop
  | .stop _ | .rebase _ _ => True
  | .pivot s a j rest => respond s.active a rest.head.point ∧
    rest.head.active=s.active.erase j ∧ rest.head.depth=s.depth+1 ∧ rest.links respond

/-- A trial occurs only when the selected anchor has positive error. The
immediate rebase stop returns the selected anchor with zero error. -/
def Trail.selectedAt (choose : Finset (Fin d) → Vec d → Vec d) : Trail seen → Prop
  | .stop s => error s.active s.point=0
  | .rebase s z => z=choose s.active s.point ∧ error s.active z=0
  | .pivot s a j rest =>
    a=choose s.active s.point ∧ 0<error s.active a ∧ j∈s.active ∧ rest.selectedAt choose

theorem Trail.locate (tr : Trail seen) (choose asked : Finset (Fin d) → Vec d → Vec d)
    (selected : tr.selectedAt choose) {q : Vec d} (hit : q∈tr.queries asked) :
    ∃ s∈tr.sites, let a := choose s.active s.point
      q=asked s.active a ∧ 0<error s.active a := by
  induction tr with
  | stop s | rebase s _ => simp [Trail.queries] at hit
  | pivot s a j rest ih =>
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨s,List.mem_cons_self,selected.1 ▸ rfl,selected.1 ▸ selected.2.1⟩
    · obtain ⟨u,inside,answer⟩ := ih selected.2.2.2 later
      exact ⟨u,List.mem_cons_of_mem s inside,answer⟩

private abbrev Callback (C : ZMatrix E d) (x₀ : Vec d) (K : ℚ) :=
  ∀ I a, (rational C).mulVec a=(rational C).mulVec x₀ → 0<error I a →
    Repair (rational C) I a K (margin d K)

set_option maxRecDepth 4096 in
private def capture (C : ZMatrix E d) (M : ℕ) (sm : ∀ e j, |C e j|≤M) (x₀ : Vec d)
    (K : ℚ) (scale : 1+(d:ℚ)*SignReader.height E d M ≤ K) (repair : Callback C x₀ K)
    (asked : Finset (Fin d) → Vec d → Vec d)
    (respond : Finset (Fin d) → Vec d → Vec d → Prop)
    (back : ∀ I a aff ep, respond I a (repair I a aff ep).point) :
    (fuel depth : ℕ) → (I : Finset (Fin d)) → (room : I.card≤fuel) →
    (x : Vec d) → (eqn : (rational C).mulVec x=(rational C).mulVec x₀) →
    (hold : Protected I x (margin d K)) → ProtectedReaderBits.Visits C M sm x₀ K scale repair depth I x →
    let run := RepairExecutionWork.follow (rational C) ((rational C).mulVec x₀) K _ (Nat.cast_nonneg _)
      scale (fun J => SignReader.build C J M sm) repair asked fuel I room x eqn hold
    {tr : Trail (ProtectedReaderBits.Visits C M sm x₀ K scale repair) //
      tr.result=run.val.answer.point ∧ tr.queries asked=run.val.queries ∧
        tr.selectedAt (fun J => RepairExecutionWork.selected (SignReader.build C J M sm) K) ∧
        tr.head.point=x ∧ tr.head.active=I ∧ tr.head.depth=depth ∧ tr.links respond}
  | fuel,depth,I,room,x,eqn,hold,v => by
    let s : Site _ := ⟨depth,I,x,v⟩
    by_cases zero : error I x=0
    · refine ⟨.stop s,?_⟩
      rw [RepairExecutionWork.follow]; simp only [dif_pos zero]; exact ⟨rfl,rfl,zero,rfl,rfl,rfl,trivial⟩
    · have pos := lt_of_le_of_ne (peak_nn I (fun j => -x j)) (Ne.symm zero)
      let round := SignProtection.advance (rational C) I x K _ (Nat.cast_nonneg _) scale
        (fun _ => SignReader.build C I M sm) (fun a ha ep => repair I a (ha.trans eqn) ep) pos hold
      have rule := RepairExecutionWork.advance_branch (rational C) I x K _ (Nat.cast_nonneg _) scale
        (fun _ => SignReader.build C I M sm) (fun a ha ep => repair I a (ha.trans eqn) ep) pos hold
      rcases choice : round with ⟨z,aff,nn⟩ | ⟨z,j,mem,aff,half,retained⟩
      · refine ⟨.rebase s z,?_⟩
        dsimp only [round] at choice
        dsimp only
        rw [RepairExecutionWork.follow]; simp only [dif_neg zero]
        split <;> rename_i e <;> rw [choice] at e
        · cases e
          rw [choice] at rule
          exact ⟨rfl,rfl,⟨rule.2,rule.2.symm ▸ rule.1⟩,rfl,rfl,rfl,trivial⟩
        · contradiction
      · have dec := Finset.card_erase_lt_of_mem mem
        cases fuel with
        | zero => omega
        | succ f =>
          let lower := capture C M sm x₀ K scale repair asked respond back f (depth+1) (I.erase j) (by omega)
            z (aff.trans eqn) retained (.next v eqn pos hold z j mem aff half retained choice)
          let a := RepairExecutionWork.selected (SignReader.build C I M sm) K x
          refine ⟨.pivot s a j lower.val,?_⟩
          dsimp only [round] at choice
          dsimp only
          constructor
          · conv_rhs => unfold RepairExecutionWork.follow
            simp only [dif_neg zero]
            split <;> rename_i e <;> rw [choice] at e
            · contradiction
            · cases e; exact lower.property.1
          · constructor
            · conv_rhs => unfold RepairExecutionWork.follow
              simp only [dif_neg zero]
              split <;> rename_i e <;> rw [choice] at e
              · contradiction
              · cases e; exact congrArg (asked I a :: ·) lower.property.2.1
            · rw [choice] at rule
              obtain ⟨affA,ep,returned⟩ := rule
              obtain ⟨selected,head,active,depth_,edges⟩ := lower.property.2.2
              refine ⟨⟨rfl,ep,mem,selected⟩,rfl,rfl,rfl,?_,active,depth_,edges⟩
              exact head.symm ▸ returned.symm ▸ back I a (affA.trans eqn) ep

open Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton (Entries)
open private cast_rhs from Multiflow.Algorithm.Recursion.DoubleCliqueStrongOriginalBackend

def Response (C : ZMatrix E d) (cells : Entries E d)
    (same : rational C=Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton.matrix cells)
    (unit : ∀ e j, |C e j|≤1) (I : Finset (Fin d)) (a z : Vec d) : Prop :=
  let K := StrongFeasibility.scale E d 1
  let sm := fun e j => (unit e j).trans (by norm_num : (1:ℤ)≤2)
  ∃ (ep : 0<error I a) (available : ∃ y, (rational C).mulVec a=(rational C).mulVec y ∧ ∀ i∈I,0≤y i),
    z=(RepairWithAuxiliary.runWith C cells same (RepairComparisonGrid.repairAuxiliary cells) 2 K
      (by decide) sm (RepairSchedule.scale_pos E d 2) (by dsimp [K,StrongFeasibility.scale];omega)
      (by dsimp [K,StrongFeasibility.scale];omega) I a ep available).point

private def observe (C : ZMatrix E d) (cells : Entries E d)
    (same : rational C=Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton.matrix cells)
    (unit : ∀ e j, |C e j|≤1) (x : Vec d)
    (can : ∃ z,(rational C).mulVec x=(rational C).mulVec z ∧ ∀ i,0≤z i) :
    let K := StrongFeasibility.scale E d 1
    let run := RepairExecutionWork.solveWithQueries C cells same 1 unit x can
    {tr : Trail (SignInputStates.ProductionVisits C cells same unit x can) //
      tr.result=run.val.answer.point ∧ tr.queries (RepairExecutionWork.query K)=run.val.queries ∧
      tr.selectedAt (fun J => RepairExecutionWork.selected (SignReader.build C J 2
        (fun e j => (unit e j).trans (by norm_num))) K) ∧
      tr.head.point=x ∧ tr.head.active=Finset.univ ∧ tr.head.depth=0 ∧ tr.links (Response C cells same unit)} := by
  let K := StrongFeasibility.scale E d 1
  have sm (e j) : |C e j| ≤ 2 := (unit e j).trans (by norm_num)
  have scale : 1+d*SignReader.height E d 2 ≤ K := by dsimp [K,StrongFeasibility.scale];omega
  have hoff : d*((E+1).factorial*((E+1)*2^2+1)^(E+1)) ≤ K := by dsimp [K,StrongFeasibility.scale];omega
  have snap : KernelSnap.factor E 2 ≤ K := by dsimp [K,StrongFeasibility.scale];omega
  have domain (I : Finset (Fin d)) (a : Vec d) (eqn : (rational C).mulVec a=(rational C).mulVec x) :
      ∃ z, (rational C).mulVec a=(rational C).mulVec z ∧ ∀ i∈I,0≤z i := by
    obtain ⟨z,eq,nn⟩ := can
    exact ⟨z,eqn.trans eq,fun i _ => nn i⟩
  let callback : Callback C x K := fun I a eqn ep => RepairWithAuxiliary.runWith C cells same
    (RepairComparisonGrid.repairAuxiliary cells) 2 K (by decide) sm (RepairSchedule.scale_pos E d 2)
    hoff snap I a ep (domain I a eqn)
  exact capture C 2 sm x K (by exact_mod_cast scale) callback (RepairExecutionWork.query K)
    (Response C cells same unit) (fun I a aff ep => ⟨ep,domain I a aff,rfl⟩) d 0
    Finset.univ (by simp) x rfl (by simp [Protected]) .start

private abbrev tab (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :=
  SparseCoefficients.compact hn (OptimizedPricing.RoundedGridReply.original hn hm c).1.val

private abbrev anchor (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :=
  let b := fun i => (OriginalRecoveryBits.rhsTable G c i : ℚ)
  coordinates (SignReader.signedAnchor (tab hn hm c).coeff (coordinates (Vector.ofFn b))).value

/-- The point and the ordered sequence of trial rows agree with the two
existing projections of the physical solver. Every retained site certifies
that exactly these repair decisions lead to it from the signed anchor. -/
structure Record (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) where
  same : rational (tab hn hm c).coeff = Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton.matrix (tab hn hm c).cells
  unit : ∀ e j, |(tab hn hm c).coeff e j| ≤ 1
  can : ∃ z, (rational (tab hn hm c).coeff).mulVec (anchor hn hm c) =
    (rational (tab hn hm c).coeff).mulVec z ∧ ∀ i,0≤z i
  trace : Trail (SignInputStates.ProductionVisits (tab hn hm c).coeff (tab hn hm c).cells same unit (anchor hn hm c) can)
  terminal : trace.result=RoundedOriginalSolver.repairedPoint hn hm c
  called : trace.queries (RepairExecutionWork.query (StrongFeasibility.scale (rowCount G) (colCount G) 1))=
    (PhysicalRepairExecutionWork.run hn hm c).val.queries
  selection : trace.selectedAt (fun J => RepairExecutionWork.selected (SignReader.build _ J 2
    (fun e i => (unit e i).trans (by norm_num))) (StrongFeasibility.scale (rowCount G) (colCount G) 1))
  linked : trace.links (Response (tab hn hm c).coeff (tab hn hm c).cells same unit)

def run (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) : Record hn hm c := by
  let T := tab hn hm c
  let b := fun i => (OriginalRecoveryBits.rhsTable G c i : ℚ)
  let x := anchor hn hm c
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
  have eqC : T.coeff=matrix hn f.val := SparseCoefficients.compact_coeff hn f.val
  have same : rational T.coeff=Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton.matrix T.cells := by
    rw [eqC]; exact (SparseCoefficients.compact_matrix hn f.val).symm
  have unit (e j) : |T.coeff e j|≤1 := eqC ▸ entry_bound hn f.val _ _
  have rb : coordinates (Vector.ofFn b)=b := funext fun i => Vector.getElem_ofFn i.isLt
  have rhs : ∃ z,(rational T.coeff).mulVec z=b ∧ ∀ i,0≤z i := by
    obtain ⟨z,nn,h⟩ := feasible hn hm c f.val f.property
    exact ⟨z,by rw [eqC]; simpa only [b,OriginalRecoveryBits.rhsTable,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,cast_rhs] using h,nn⟩
  have aff : (rational T.coeff).mulVec x=b :=
    (SignReader.signedAnchor_spec T.coeff 1 unit _ (by obtain ⟨z,e,_⟩ := rhs; exact ⟨z,e.trans rb.symm⟩)).trans rb
  have can : ∃ z,(rational T.coeff).mulVec x=(rational T.coeff).mulVec z ∧ ∀ i,0≤z i := by
    obtain ⟨z,e,nn⟩ := rhs; exact ⟨z,aff.trans e.symm,nn⟩
  let tr := observe T.coeff T.cells same unit x can
  let full := RepairExecutionWork.solveRhsWithQueries T.coeff T.cells same 1 unit b rhs
  have result : tr.val.result=full.val.answer.point := tr.property.1
  refine ⟨same,unit,can,tr.val,?_,tr.property.2.1,tr.property.2.2.1,tr.property.2.2.2.2.2.2⟩
  rw [result,full.property.1]
  rfl

open SupportExecution

/-- The support search and Gram encoding start from the terminal state of
the recorded sign walk, including branches that stop before a trial. -/
theorem support_handoff (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
    let T := tab hn hm c
    let b := OriginalRecoveryBits.rhsTable G c
    let z := (run hn hm c).trace.result
    ∃ (ok : (rational T.coeff).mulVec z=fun i => (b i:ℚ)) (nn : ∀ i,0≤z i)
      (eqC : T.coeff=matrix hn f.val) (eqB : b=CompactTightRead.rhs G c),
      let calls := encoderCalls T.coeff b z ok nn
      let basis := (CompactBasisWeights.encode T.coeff b z ok nn).val.value
      calls=physicalCalls hn hm c ∧
      (∃ y,calls.getLast? = some ⟨y,none⟩ ∧ Columns y basis) ∧
      RoundedOriginalSolver.certificate hn hm c=(CompactBasisRead.certified T.coeff eqC (eqB ▸ basis)).value := by
  dsimp only
  rw [(run hn hm c).terminal]
  obtain ⟨ok,nn,eqC,eqB,cert,_⟩ := OriginalRecoveryBits.actual_recovery hn hm c
  exact ⟨ok,nn,eqC,eqB,rfl,(encoder_calls _ _ _ ok nn).1,cert⟩

/-- The phases recorded in the cached Newton loop are exactly the subsequence
of this trajectory whose trial guard rejects the immediate answer. -/
theorem phase_handoff (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    let K := StrongFeasibility.scale (rowCount G) (colCount G) 1
    let qs := (run hn hm c).trace.queries (RepairExecutionWork.query K)
    RepairExecutionWork.phases (rowCount G) (RepairSchedule.precision (rowCount G) (colCount G) 2) qs =
      RepairLoopExecution.calls hn hm c := by
  dsimp only
  rw [(run hn hm c).called]
  rfl

/-- At every state of the recorded walk the actual maximum scans and chosen
anchor satisfy the register bounds. Every issued row has the real guard
bound. A subroutine may use a smaller local width than the global cap. -/
def Reads (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  let r := run hn hm c
  let K := StrongFeasibility.scale (rowCount G) (colCount G) 1
  let Q := RepairRound.grid (colCount G) K
  let sm := fun e i => (r.unit e i).trans (by norm_num : (1:ℤ)≤2)
  (∃ U≤W, SignedAnchorInput.Registers hn hm c U) ∧
  (∀ s∈r.trace.sites, ∃ A≤W, ∃ B≤W,
    SignInputStates.Stage (tab hn hm c).coeff sm s.active s.point K Q A ∧
    SignSelectionReads.Reads s.active s.point B ∧
    SignSelectionReads.Comparison (4*(K:ℚ)*error s.active s.point) (magnitude s.active s.point) B ∧
    SignSelectionReads.Reads s.active (RepairExecutionWork.selected (SignReader.build _ s.active 2 sm) K s.point) B) ∧
  (∀ s∈r.trace.sites, ∃ B, ∃ U≤W, B≤U ∧
    SignCorrectionTrace.Rebased (tab hn hm c).coeff s.active sm s.point B U ∧
    let a := RepairExecutionWork.selected (SignReader.build _ s.active 2 sm) K s.point
    ∀ ep : 0<error s.active a, ∃ feasible,
      SignCorrectionTrace.Returned (tab hn hm c).coeff (tab hn hm c).cells r.same sm s.active a ep feasible U) ∧
  (∀ q∈r.trace.queries (RepairExecutionWork.query K),
    RepairGuardBits.Registers (RepairWithAuxiliary.base (rowCount G) q)
      (RepairWithAuxiliary.tolerance (rowCount G) (colCount G) Q) W) ∧
  (∃ U≤W, SupportExecution.physicalRegisters hn hm c U) ∧ (∃ U≤W, GramInputRegisters.Certificate hn hm c U) 

theorem reads_of_stages (hn : 0<n) (hm : 0<m) (c t : Fin G.nE→ℕ) {W : ℕ}
    (h : RoundedRunBounds.Stages hn hm G c W) (mode : t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) :
    Reads hn hm t W := by
  let r := run hn hm t
  obtain ⟨A,aw,anchor⟩ := h.anchor
  obtain ⟨S,sw,pre⟩ := h.signs
  obtain ⟨B,bw,select⟩ := h.selection
  obtain ⟨R,rw,correction⟩ := h.correction
  obtain ⟨P,pw,support⟩ := h.support
  obtain ⟨D,dw,gram⟩ := h.gram
  refine ⟨⟨A,aw,anchor t mode⟩,?_,?_,?_,?_⟩
  · intro s _
    have stage := pre t mode r.same r.unit r.can _ _ _ s.reached
    have scan := select t mode r.same r.unit r.can _ _ _ s.reached
    exact ⟨S,sw,B,bw,stage,scan.1,scan.2.1,scan.2.2.1⟩
  · intro s _
    obtain ⟨b,u,ur,bu,reads,_,back⟩ := correction t mode r.same r.unit r.can _ _ _ s.reached
    exact ⟨b,u,ur.trans rw,bu,reads,back⟩
  · intro q hit
    rw [r.called] at hit
    exact h.guard t mode q hit
  · exact ⟨⟨P,pw,support t mode⟩,⟨D,dw,(gram t mode).1⟩⟩

theorem polynomial :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m)
      (c t : Fin G.nE→ℕ), (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
        Reads hn hm t (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,h⟩ := RoundedRunBounds.original
  exact ⟨C,k,fun hn hm G c t mode => reads_of_stages hn hm c t (h hn hm G c) mode⟩

open private RepairTrial.ord from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary

/-- This property describes each call in the physical query list, down to
the raw auxiliary answer used by the quotient and its actual normalized
return. It includes successful guards that issue no Newton phase. -/
def TrialReads (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  let r := run hn hm c
  let T := tab hn hm c
  let E := rowCount G
  let d := colCount G
  let K := StrongFeasibility.scale E d 1
  let Q := RepairSchedule.precision E d 2
  let callback := RepairComparisonGrid.repairAuxiliary T.cells
  ∀ q∈r.trace.queries (RepairExecutionWork.query K),
    ∃ (box : ∀ i, |q i|≤1) (can : ∃ v, (rational T.coeff).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i,-v i≤q i)
      (y : Fin (RepairTrial.count E d)→ℚ), ∃ aff err,
      callback q Q (RepairSchedule.precision_pos E d 2) box (r.same ▸ can) = .point y aff err ∧
      ∀ j : Fin d,
        let line := TrialNormalization.row Q (y (RepairTrial.ord E d (.inr (.inl j))))
        line.Bounded W ∧
        (RepairWithAuxiliary.sparseTrial T.coeff T.cells r.same callback q Q (RepairSchedule.precision_pos E d 2)
          box can).point[j] = line.value

private theorem row_width {r : TrialNormalization.Row} {a b : ℕ}
    (h : r.Bounded a) (ab : a≤b) : r.Bounded b :=
  ⟨h.1.widen ab,h.2.1.widen ab,h.2.2.1.widen ab,h.2.2.2.1.widen ab,
    h.2.2.2.2.1.widen ab,h.2.2.2.2.2.widen ab⟩

theorem trial_reads (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) {W : ℕ}
    (room : RepairNewtonBits.graphTrialBits (rowCount G) (colCount G) (tab hn hm c).cells.length 0 2 ≤W) :
    TrialReads hn hm c W := by
  let r := run hn hm c
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let T := tab hn hm c
  let E := rowCount G
  let d := colCount G
  let K := StrongFeasibility.scale E d 1
  obtain ⟨C,k,all⟩ := SignCorrectionTrace.both
  intro q hit
  obtain ⟨s,_,qeq,ep⟩ := r.trace.locate _ _ r.selection hit
  obtain ⟨B,U,_,_,_,_,ret⟩ := (all hn hm c).1 r.same r.unit r.can _ _ _ s.reached
  obtain ⟨feas,returned⟩ := ret ep
  obtain ⟨pos,box,can,_⟩ := returned
  subst q
  have localBound := TrialNormalization.returned T.coeff T.cells r.same 0
    (RepairNewtonBits.compact_entries hn f) 2 _ pos box can (fun i => SignCorrectionTrace.query_den _ _ _ i)
  obtain ⟨y,aff,err,raw,coords⟩ := localBound
  exact ⟨box,can,y,aff,err,raw,fun j => ⟨row_width (coords j).1 room,(coords j).2⟩⟩

/-- The bound on the trial-normalization registers is graph-only. In
particular it is the same polynomial for original and doubled capacities. -/
theorem trial_width :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      RepairNewtonBits.graphTrialBits (rowCount G) (colCount G) (tab hn hm c).cells.length 0 2 ≤ C*(2+G.nV+G.nE)^k := by
  obtain ⟨A,k,bound⟩ := SignCorrectionTrace.after_polynomial
  refine ⟨A*100^k,2*k,?_⟩
  intro n m hn hm G c
  let E := rowCount G
  let d := colCount G
  let nz := (tab hn hm c).cells.length
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let N := 2+G.nV+G.nE
  let s := 1+G.nV+G.nE
  have l : 1+Nat.clog 2 s≤N := by
    have h : Nat.clog 2 s≤s := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
    dsimp [s,N] at *; omega
  have shape := (CompactRepairBudget.shape G nz 2 (SparseCoefficients.compact_length hn f) le_rfl).1
  change 2+E+d+nz≤100*s*(1+Nat.clog 2 s) at shape
  have dim : 1+E+d+nz≤100*N^2 := by
    have sn : s≤N := by dsimp [s,N]; omega
    have le : 100*s*(1+Nat.clog 2 s)≤100*N^2 := by rw [pow_two,←Nat.mul_assoc]; gcongr
    omega
  change RepairNewtonBits.graphTrialBits E d nz 0 2≤A*100^k*N^(2*k)
  calc
    _ ≤ SignCorrectionTrace.afterWidth E d nz 0 0 0 := by dsimp only [SignCorrectionTrace.afterWidth]; omega
    _ ≤ A*(1+E+d+nz)^k := by simpa only [Nat.add_zero] using bound E d nz 0 0 0
    _ ≤ A*(100*N^2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim k)
    _ = _ := by rw [mul_pow,←pow_mul,Nat.mul_assoc]

theorem trial_polynomial :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      TrialReads hn hm c (C*(2+G.nV+G.nE)^k) := by
  obtain ⟨C,k,h⟩ := trial_width
  exact ⟨C,k,fun hn hm G c => trial_reads hn hm c (h hn hm G c)⟩

open Multiflow.AlgorithmArithmeticCG (Fits)
open Multiflow.AlgorithmArithmetic
open private GramAnswer.store from Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer
open private GramInputRegisters.selected GramInputRegisters.compactCost from Multiflow.Complexity.Pricing.DoubleCliqueGramInputRegisters
open private SupportExecution.ready from Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution

/-- Every scan, quotient, multiplication and subtraction in the determinant
of the matrix selected by the actual support encoder. Its signed numerator
is the one consumed by the serializer's cofactor routine. -/
theorem basis_determinant (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) {W : ℕ}
    (bounds : GramInputRegisters.Certificate hn hm c W) :
    let T := tab hn hm c
    let b := OriginalRecoveryBits.rhsTable G c
    let z := (run hn hm c).trace.result
    ∃ (ok : (rational T.coeff).mulVec z=fun e => (b e:ℚ)) (nn : ∀ i,0≤z i),
      let out := (CompactBasisWeights.encode T.coeff b z ok nn).val.value
      let A : Matrix (Fin (rowCount G)) (Fin out.rank) ℤ := fun e j => T.coeff e (out.col j)
      let H := GramAnswer.store (A.transpose*A)
      let tape := EliminationExecution.run out.rank (Vector.ofFn fun i => Vector.ofFn fun j => (H i j:ℚ))
      tape.1.num=(MinorDet.integer H).value ∧ tape.2.length≤(MinorDet.integer H).ops ∧
      ∀ op∈tape.2, ∀ v∈op.registers, Fits W v := by
  dsimp only
  rw [(run hn hm c).terminal]
  refine ⟨(SupportExecution.ready hn hm c).1,(SupportExecution.ready hn hm c).2,?_⟩
  let out := GramInputRegisters.selected hn hm c
  let d := out.rank
  let A : Matrix (Fin (rowCount G)) (Fin d) ℤ := fun e j => (tab hn hm c).coeff e (out.col j)
  let H := GramAnswer.store (A.transpose*A)
  let M := (rowCount G)+d+1
  let D := CompactRecoveryBits.determinantBits d (rowCount G+1)
  have read := bounds.2.1.elimination
  have budget := (GramInputRegisters.budget_covers d M D
    (CompactRecoveryBits.weightBits (rowCount G) d (Finset.univ.sup c).size)).1
  have room : 3*D≤W := (Nat.le_succ _).trans (budget.trans bounds.1)
  exact ⟨congrArg Rat.num (EliminationExecution.value ..),EliminationExecution.charge ..,
    fun op hit v mem => (EliminationExecution.registers _ read op hit v mem).widen room⟩

end Multiflow.DoubleClique.SignExecutionSpine

