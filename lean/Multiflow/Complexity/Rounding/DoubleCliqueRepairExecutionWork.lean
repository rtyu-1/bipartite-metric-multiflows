import Multiflow.Optimization.FlowRecovery.DoubleCliqueCachedRepairBudget
import Multiflow.Complexity.Rounding.DoubleCliqueRepairStateBits

/-! The protected-sign iteration visits a definite sequence of clipped mesh
queries. A rebase may finish a round without a query, and a query may accept
its anchor without a Newton phase. We record just the phases entered along
the actual selected-coordinate recursion. -/
namespace Multiflow.DoubleClique.RepairExecutionWork

open Matrix Finset SignProtection KernelSnap
open Multiflow.AlgorithmArithmetic
open InitialBox (l1 mass AuxiliaryAnswer)
open Multiflow.AlgorithmArithmeticCG (coordinates)
open private Multiflow.DoubleClique.SignProtection.Progress Multiflow.DoubleClique.SignProtection.Progress.done
  Multiflow.DoubleClique.SignProtection.Progress.more advance advanceWork drive feasible_of_zero
  from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection
open private Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary
open private clipped from Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh
variable {E d : ℕ}

/-- The data row actually passed to the trial oracle after outward rounding. -/
def query (K : ℕ) (I : Finset (Fin d)) (a : Vec d) : Vec d :=
  let Q := RepairRound.grid d K
  let bounds := RepairMesh.prepare Q ((K:ℚ)*error I a) a
  let table := Vector.ofFn fun i : Fin d => if i∈I then bounds.bound Q i else 1
  fun i => table[i.val]

set_option maxRecDepth 4096 in
/-- The real repair consumes this particular query. The returned point is
obtained by applying the exact kernel correction to its trial. -/
theorem runWith_query (C : ZMatrix E d) (cells : InitialCentral.SparseNewton.Entries E d)
    (same : rational C=InitialCentral.SparseNewton.matrix cells) (oracle : RepairWithAuxiliary.Oracle cells)
    (M K : ℕ) (one : 1≤M) (small : ∀ e i, |C e i|≤M) (positive : 0<K)
    (hoff : d*((E+1).factorial*((E+1)*M^2+1)^(E+1)) ≤ K)
    (kernel : KernelSnap.factor E M≤K) (I : Finset (Fin d)) (a : Vec d) (hp : 0<error I a)
    (feasible : ∃ y : Vec d, (rational C).mulVec a=(rational C).mulVec y ∧ ∀ i∈I, 0≤y i) :
    let Q := RepairRound.grid d K
    let q := query K I a
    ∃ (hQ : 0<Q) (qb : ∀ i, |q i|≤1) (hf : ∃ v : Vec d, (rational C).mulVec v=0 ∧
        (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i),
      let t := Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial C cells same oracle q Q hQ qb hf
      (RepairWithAuxiliary.runWith C cells same oracle M K one small positive hoff kernel I a hp feasible).point =
        RepairStateBits.update K I a (fun i => (KernelSnap.solve C (fun j : Fin d => t.point[j])).point[i]) := by
  let Q := RepairRound.grid d K
  let q := query K I a
  have hQ : 0<Q := by dsimp [Q,RepairRound.grid]; positivity
  have qb (i) : |q i| ≤ 1 := by
    simp only [q,query,Vector.getElem_ofFn]; split
    · have s := RepairMesh.prepare_spec Q hQ ((K:ℚ)*error I a) a i
      exact abs_le.mpr ⟨(clipped _).1.trans s.1,s.2.2⟩
    · norm_num
  obtain ⟨y,eq,nn⟩ := feasible
  have defect (i) (hi : i∈I) : -error I a ≤ a i := by
    have h := le_peak (fun j => -a j) hi
    change -a i ≤ error I a at h; linarith
  have cast : (d:ℚ)*((E+1).factorial*((E+1)*M^2+1)^(E+1) : ℕ) ≤ K := by exact_mod_cast hoff
  obtain ⟨v,ker,box,act⟩ := RepairMesh.zero_feasible C M one small (·∈I) a y eq nn (error I a) K hp
    (by exact_mod_cast positive) cast defect Q hQ
  have hf : ∃ v : Vec d, (rational C).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i := by
    refine ⟨v,ker,box,fun i => ?_⟩
    simp only [q,query,Vector.getElem_ofFn]; split
    · exact act _ ‹_›
    · linarith [(abs_le.mp (box i)).1]
  refine ⟨hQ,qb,hf,?_⟩
  funext i
  unfold RepairWithAuxiliary.runWith RepairStateBits.update
  simp only [Vector.getElem_ofFn,Fin.getElem_fin]
  rfl

/-- Which anchor is actually checked for a residual after the width test. -/
def selected {C : Matrix (Fin E) (Fin d) ℚ} {I H} (R : Reader C I H) (K : ℚ) (x : Vec d) : Vec d :=
  let data : Multiflow.AlgorithmArithmeticCG.BoundedWork (Vector ℚ d) 0 :=
    if 4*K*error I x < magnitude I x then ⟨Vector.ofFn x,0,le_rfl⟩ else ⟨rebaseTable R x,0,le_rfl⟩
  fun i => data.value[i]

set_option maxRecDepth 4096 in
/-- A finishing rebase makes no repair call. A continued round takes the
point of the unique call on its selected anchor. -/
theorem advance_branch (C : Matrix (Fin E) (Fin d) ℚ) (I : Finset (Fin d)) (x : Vec d)
    (K H : ℚ) (h0 : 0≤H) (k : 1+(d:ℚ)*H≤K) (R : Unit → Reader C I H)
    (repair : (a : Vec d) → C.mulVec a=C.mulVec x → 0<error I a → Repair C I a K (margin d K))
    (pos : 0<error I x) (hold : Protected I x (margin d K)) :
    let a := selected (R ()) K x
    match advance C I x K H h0 k R repair pos hold with
    | .done z _ _ => error I a=0 ∧ z=a
    | .more z _ _ _ _ _ => ∃ (eqn : C.mulVec a=C.mulVec x) (ep : 0<error I a), z=(repair a eqn ep).point := by
  by_cases flat : error I (selected (R ()) K x)=0
  · unfold advance advanceWork
    dsimp only [id]
    dsimp only [selected] at flat
    rw [dif_pos flat]
    exact ⟨flat,rfl⟩
  · unfold advance advanceWork
    dsimp only [id]
    dsimp only [selected] at flat
    rw [dif_neg flat]
    exact ⟨_,_,rfl⟩

/-- The sign query's immediate mass test either accepts at zero phase cost
or enters precisely the recorded phase. -/
def entered (E Q : ℕ) (q : Vec d) : List (Vec d) :=
  let p := RepairWithAuxiliary.base E q
  if mass p ≤ RepairWithAuxiliary.tolerance E d Q*l1 p then [] else [q]

theorem entered_length (E Q : ℕ) (q : Vec d) : (entered E Q q).length≤1 := by
  dsimp only [entered]; split <;> simp

/-- A receipt keeps both coordinates and the number of rounds returned by
sign protection. The query list also keeps trials accepted without a phase. -/
structure Receipt (C : Matrix (Fin E) (Fin d) ℚ) (b : Vec E) (fuel : ℕ) where
  answer : Answer C b fuel
  queries : List (Vec d)
  queries_le : queries.length≤answer.rounds

/-- Each row in the recorded query list was formed by the mesh routine. -/
def FromQuery (asked : Finset (Fin d) → Vec d → Vec d) (qs : List (Vec d)) :=
  ∀ q∈qs, ∃ I a, q=asked I a

private def follow (C : Matrix (Fin E) (Fin d) ℚ) (b : Vec E) (K H : ℚ)
    (height : 0≤H) (scale : 1+(d:ℚ)*H≤K) (reader : ∀ I, Reader C I H)
    (repair : ∀ I a, C.mulVec a=b → 0<error I a → Repair C I a K (margin d K))
    (asked : Finset (Fin d) → Vec d → Vec d) :
    (fuel : ℕ) → (I : Finset (Fin d)) → (room : I.card≤fuel) → (x : Vec d) → (eqn : C.mulVec x=b) →
      (hold : Protected I x (margin d K)) → { out : Receipt C b fuel //
        out.answer = drive C b K H height scale reader repair fuel I room x eqn hold ∧ FromQuery asked out.queries }
  | fuel,I,room,x,eqn,hold => by
    by_cases zero : error I x=0
    · refine ⟨⟨⟨x,eqn,feasible_of_zero hold zero,0,Nat.zero_le _⟩,[],le_rfl⟩,?_⟩
      refine ⟨?_,by simp [FromQuery]⟩
      rw [drive]; simp only [dif_pos zero]
    · have pos : 0<error I x := lt_of_le_of_ne (peak_nn ..) (Ne.symm zero)
      let round := advance C I x K H height scale (fun _ => reader I)
        (fun a ha ep => repair I a (ha.trans eqn) ep) pos hold
      match choice : round with
      | .done z aff nn =>
        have nz : I.Nonempty := by obtain ⟨j,hj,_⟩ := peak_at pos; exact ⟨j,hj⟩
        refine ⟨⟨⟨z,aff.trans eqn,nn,1,(card_pos.mpr nz).trans_le room⟩,[],Nat.zero_le 1⟩,?_⟩
        refine ⟨?_,by simp [FromQuery]⟩
        dsimp only [round] at choice; rw [drive]; simp only [dif_neg zero,choice]
      | .more z j mem aff half retained =>
        have dec := card_erase_lt_of_mem mem
        match fuel with
        | 0 => omega
        | f+1 =>
          let tail := follow C b K H height scale reader repair asked f (I.erase j) (by omega) z (aff.trans eqn) retained
          let ans := tail.val.answer
          let q := asked I (selected (reader I) K x)
          refine ⟨⟨⟨ans.point,ans.affine,ans.nonnegative,ans.rounds+1,Nat.succ_le_succ ans.rounds_le⟩,
            q::tail.val.queries,Nat.succ_le_succ tail.val.queries_le⟩,?_⟩
          refine ⟨?_,?_⟩
          · dsimp only [round] at choice
            conv_rhs => unfold drive
            simp only [dif_neg zero,choice]
            dsimp only [ans]; rw [tail.property.1]
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | later
            · exact ⟨_,_,rfl⟩
            · exact tail.property.2 v later

/-- Enter the same recursion with all coordinates active. Keeping the
receipt does not change either the result or the stopping round. -/
def solveWithQueries (C : ZMatrix E d) (cells : InitialCentral.SparseNewton.Entries E d) (same : rational C=InitialCentral.SparseNewton.matrix cells)
    (M : ℕ) (small : ∀ e j, |C e j|≤M) (x : Vec d)
    (feasible : ∃ z, (rational C).mulVec x=(rational C).mulVec z ∧ ∀ i, 0≤z i) :
    {out : Receipt (rational C) ((rational C).mulVec x) d // out.answer =
      RepairWithAuxiliary.solve C cells same M small x feasible (RepairComparisonGrid.repairAuxiliary cells) ∧
      FromQuery (query (StrongFeasibility.scale E d M)) out.queries} := by
  let B := M+1
  let K := StrongFeasibility.scale E d M
  let H := SignReader.height E d B
  have bounded (e j) : |C e j| ≤ B := (small e j).trans (by exact_mod_cast Nat.le_succ M)
  have pos : 0<K := by dsimp [K,StrongFeasibility.scale]; omega
  have rebase : 1+d*H ≤ K := by dsimp [K,StrongFeasibility.scale,H,B]; omega
  have hoff : d*((E+1).factorial*((E+1)*B^2+1)^(E+1)) ≤ K := by dsimp [K,StrongFeasibility.scale,B]; omega
  have snap : KernelSnap.factor E B ≤ K := by dsimp [K,StrongFeasibility.scale,B]; omega
  refine follow (rational C) ((rational C).mulVec x) K H (Nat.cast_nonneg _) (by exact_mod_cast rebase)
    (fun I => SignReader.build C I B bounded) (fun I a aff ep => RepairWithAuxiliary.runWith C cells same
      (RepairComparisonGrid.repairAuxiliary cells) B K (by dsimp [B]; omega) bounded pos hoff snap I a ep ?_)
    (query K) d univ (by simp) x rfl ?_
  · obtain ⟨z,eqn,nn⟩ := feasible
    exact ⟨z,aff.trans eqn,fun i _ => nn i⟩


def solve (C : ZMatrix E d) (cells : InitialCentral.SparseNewton.Entries E d) (same : rational C=InitialCentral.SparseNewton.matrix cells)
    (M : ℕ) (small : ∀ e j, |C e j|≤M) (x : Vec d)
    (feasible : ∃ z, (rational C).mulVec x=(rational C).mulVec z ∧ ∀ i, 0≤z i) :
    {out : Receipt (rational C) ((rational C).mulVec x) d // out.answer =
      RepairWithAuxiliary.solve C cells same M small x feasible (RepairComparisonGrid.repairAuxiliary cells)} :=
  let out := solveWithQueries C cells same M small x feasible
  ⟨out.val,out.property.1⟩

/-- The starting point is the very signed preimage used by `solveRhs`. -/
def solveRhsWithQueries (C : ZMatrix E d) (cells : InitialCentral.SparseNewton.Entries E d) (same : rational C=InitialCentral.SparseNewton.matrix cells)
    (M : ℕ) (small : ∀ e j, |C e j|≤M) (b : Vec E)
    (feasible : ∃ z, (rational C).mulVec z=b ∧ ∀ i, 0≤z i) :
    {out : Receipt (rational C) b d // out.answer =
      RepairWithAuxiliary.solveRhs C cells same M small b feasible (RepairComparisonGrid.repairAuxiliary cells) ∧
      FromQuery (query (StrongFeasibility.scale E d M)) out.queries} := by
  let input := Vector.ofFn b
  let anchor := SignReader.signedAnchor C (coordinates input)
  let x := coordinates anchor.value
  have read : coordinates input = b := funext fun i => Vector.getElem_ofFn i.isLt
  have image : ∃ z, (rational C).mulVec z=coordinates input := by
    obtain ⟨z,h,_⟩ := feasible; exact ⟨z,h.trans read.symm⟩
  have exactX : (rational C).mulVec x=b := (SignReader.signedAnchor_spec C M small _ image).trans read
  let out := solveWithQueries C cells same M small x (by
    obtain ⟨z,h,nn⟩ := feasible; exact ⟨z,exactX.trans h.symm,nn⟩)
  let a := out.val.answer
  refine ⟨⟨⟨a.point,a.affine.trans exactX,a.nonnegative,a.rounds,a.rounds_le⟩,out.val.queries,out.val.queries_le⟩,?_⟩
  refine ⟨?_,out.property.2⟩
  dsimp only [a]; rw [out.property.1]; rfl

def solveRhs (C : ZMatrix E d) (cells : InitialCentral.SparseNewton.Entries E d) (same : rational C=InitialCentral.SparseNewton.matrix cells)
    (M : ℕ) (small : ∀ e j, |C e j|≤M) (b : Vec E)
    (feasible : ∃ z, (rational C).mulVec z=b ∧ ∀ i, 0≤z i) :
    {out : Receipt (rational C) b d // out.answer =
      RepairWithAuxiliary.solveRhs C cells same M small b feasible (RepairComparisonGrid.repairAuxiliary cells)} :=
  let out := solveRhsWithQueries C cells same M small b feasible
  ⟨out.val,out.property.1⟩

/-- The exact list of phase entries, in call order, omitting accepted queries. -/
def phases (E Q : ℕ) (qs : List (Vec d)) := qs.flatMap (entered E Q)

theorem phases_length (E Q : ℕ) (qs : List (Vec d)) : (phases E Q qs).length≤qs.length := by
  induction qs with
  | nil => simp [phases]
  | cons q qs ih =>
    change ((entered E Q q)++phases E Q qs).length ≤ qs.length+1
    rw [List.length_append]; have := entered_length E Q q; omega

open private RepairTrial.tol RepairTrial.independent RepairTrial.base_l1 from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private recovered from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne
open private Multiflow.DoubleClique.RepairComparisonGrid.decoded from Multiflow.Optimization.Rounding.DoubleCliqueRepairComparisonGrid

/-- Share the very same `Work` object between the recovered answer and its
phase charge. Immediate acceptance contributes no Newton operations. -/
def auxiliaryWork (cells : InitialCentral.SparseNewton.Entries E d) (q : Vec d) (Q : ℕ)
    (_pos : 0<Q) (hr : ∀ i, |q i|≤1) (hf : ∃ v, (InitialCentral.SparseNewton.matrix cells).mulVec v=0 ∧
      (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i) : Multiflow.AlgorithmArithmeticSparse.Work
      (AuxiliaryAnswer (InitialCentral.SparseNewton.matrix (RepairTrial.inequalities cells))
        (RepairWithAuxiliary.base E q) (RepairWithAuxiliary.tolerance E d Q)) := by
  let A := RepairTrial.inequalities cells
  let p := RepairWithAuxiliary.base E q
  let δ := RepairWithAuxiliary.tolerance E d Q
  if accepted : mass p≤δ*l1 p then exact ⟨.point p ⟨0,by simp [p]⟩ accepted,0⟩
  else
    let w := RepairComparisonGrid.phase A p 16 δ
    have eqn := RepairTrial.inequalities_matrix cells
    have full : InitialBox.Projection.independent (InitialCentral.SparseNewton.matrix A) := by rw [eqn];exact RepairTrial.independent _
    have tp : 0<δ := by dsimp [δ,RepairWithAuxiliary.tolerance,RepairTrial.tol]; positivity
    have nz : 0<l1 p := lt_of_lt_of_le (by norm_num) (RepairTrial.base_l1 (E:=E) q hr).1
    have bound : ∃ v, ∀ i, 0≤(p+(InitialCentral.SparseNewton.matrix A) *ᵥ v) i ∧
        (p+(InitialCentral.SparseNewton.matrix A) *ᵥ v) i ≤ 2*16*l1 p := by
      rw [eqn]; exact RepairWithAuxiliary.bounded_base _ q hr hf
    have good := Multiflow.DoubleClique.RepairComparisonGrid.decoded A full p 16 δ (by norm_num) tp nz bound
    exact ⟨.point (recovered p 16 w.value) good.1 good.2, w.ops⟩

theorem auxiliaryWork_value (cells : InitialCentral.SparseNewton.Entries E d) (q : Vec d) (Q : ℕ) (pos hr hf) :
    (auxiliaryWork cells q Q pos hr hf).value = RepairComparisonGrid.repairAuxiliary cells q Q pos hr hf := by
  unfold auxiliaryWork RepairComparisonGrid.repairAuxiliary RepairComparisonGrid.feasibleAnswer
  dsimp only; split <;> rfl

theorem auxiliaryWork_ops (cells : InitialCentral.SparseNewton.Entries E d) (q : Vec d) (M : ℕ) (pos hr hf) :
    (auxiliaryWork cells q (RepairSchedule.precision E d M) pos hr hf).ops =
      ((entered E (RepairSchedule.precision E d M) q).map (fun v => (CachedRepairBudget.signPhase cells v M).ops)).sum := by
  unfold auxiliaryWork entered
  dsimp only; split <;> simp [CachedRepairBudget.signPhase]

/-- No externally chosen list of queries or bound on their number enters this
theorem. The list is read from the actual right-hand-side execution. -/
theorem solveRhs_phases (C : ZMatrix E d) (cells : InitialCentral.SparseNewton.Entries E d)
    (same : rational C=InitialCentral.SparseNewton.matrix cells) (M : ℕ) (small : ∀ e j, |C e j|≤M)
    (b : Vec E) (feasible : ∃ z, (rational C).mulVec z=b ∧ ∀ i, 0≤z i) :
    let run := (solveRhs C cells same M small b feasible).val
    let actual := RepairWithAuxiliary.solveRhs C cells same M small b feasible (RepairComparisonGrid.repairAuxiliary cells)
    let calls := phases E (RepairSchedule.precision E d (M+1)) run.queries
    let S := RepairSchedule.width E d cells.length
    let L := RepairSchedule.logarithm E d (M+1)
    run.answer=actual ∧ calls.length≤run.queries.length ∧ run.queries.length≤actual.rounds ∧ actual.rounds≤d ∧
      (calls.map (fun q => (CachedRepairBudget.signPhase cells q (M+1)).ops)).sum ≤
        30000000000*S^4*(S.sqrt+1)*L^2 := by
  let out := solveRhs C cells same M small b feasible
  have length := phases_length E (RepairSchedule.precision E d (M+1)) out.val.queries
  exact ⟨out.property,length,out.val.queries_le.trans_eq (congrArg (fun z => z.rounds) out.property),
    (RepairWithAuxiliary.solveRhs C cells same M small b feasible (RepairComparisonGrid.repairAuxiliary cells)).rounds_le,
    CachedRepairBudget.sign_phase_sum cells _ (M+1) ((length.trans out.val.queries_le).trans out.val.answer.rounds_le)⟩

end Multiflow.DoubleClique.RepairExecutionWork
