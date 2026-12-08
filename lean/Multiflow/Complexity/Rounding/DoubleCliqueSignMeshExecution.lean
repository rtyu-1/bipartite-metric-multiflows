import Multiflow.Complexity.Pricing.DoubleCliqueReaderApplications

/-! Scalar instructions in a positive sign query: normalize and outward-round
every coordinate, read the active grid row, and update each coefficient with
the direction returned by the kernel solve. -/
namespace Multiflow.DoubleClique.SignMeshExecution

open SignProtection KernelSnap DenseReadExecution InputPolynomial
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open private RepairMesh.clip RepairMesh.clipped RepairMesh.cell from Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh
open private RawStepWork.powers RawStepWork.powers_val RawStepWork.descend from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private RawProjectionBits.recorded_eq from Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits
open private logCost logCost_value from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
variable {d E : ℕ}

private theorem powers_sum (k : ℕ) : (RawStepWork.powers k).2.sum+1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [RawStepWork.powers,List.sum_cons,RawStepWork.powers_val,Nat.add_assoc,ih,pow_succ,Nat.mul_two]

private theorem floor_le (ts : List ℕ) (x : ℚ) : (RawStepWork.descend ts x).1≤ts.sum := by
  induction ts generalizing x with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    simp only [RawStepWork.descend,List.sum_cons]
    split
    · exact Nat.add_le_add_left (ih _) _
    · exact (ih _).trans (Nat.le_add_left ..)

/-- A grid with a large precision never builds a power or an intermediate
integer floor of larger than logarithmic bit length in that precision. The
second inequality covers every suffix of the actual descending search. -/
theorem integer_search (Q : ℕ) :
    let k := Nat.clog 2 (2*Q+1)
    (RawStepWork.powers k).1≤2^(Q.size+2) ∧
    ∀ pre rest, (RawStepWork.powers k).2=pre++rest → ∀ x : ℚ,
      (RawStepWork.descend rest x).1≤2^(Q.size+2) := by
  let k := Nat.clog 2 (2*Q+1)
  have log : k≤Q.size+2 := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
    have upper := Nat.lt_size_self Q
    rw [pow_add];omega
  have power := Nat.pow_le_pow_right (by decide : 0<2) log
  refine ⟨(RawStepWork.powers_val k).le.trans power,?_⟩
  intro pre rest eq x
  have all := powers_sum k
  change (RawStepWork.powers k).2=pre++rest at eq
  rw [eq,List.sum_append] at all
  exact (floor_le rest x).trans ((by omega : rest.sum≤2^k).trans power)

def cellRun (Q : ℕ) (scale a : ℚ) : Output ℤ :=
  let raw := a/scale
  let upper := min 1 raw
  let clipped := max (-1) upper
  let delta := 1-clipped
  let target := (Q:ℚ)*delta
  let down := RawProjectionBits.descentTrace (Nat.clog 2 (2*Q+1)) target
  let num := (Q:ℤ)-down.1.1
  ⟨num,[a,scale,raw,1,upper,-1,clipped,delta,Q,target] ++ down.2 ++ [(down.1.1:ℚ),(num:ℚ)]⟩

private theorem cell_value (Q : ℕ) (scale : ℚ) (a : Vec d) (i : Fin d) :
    (cellRun Q scale (a i)).value = (RepairMesh.prepare Q scale a).num[i] := by
  simp only [cellRun,RepairMesh.prepare,RepairMesh.cell,RepairMesh.clip,
    Fin.getElem_fin,Vector.getElem_ofFn,RawProjectionBits.descentTrace,RawProjectionBits.recorded_eq,logCost_value]

def queryRun (Q : ℕ) (I : Finset (Fin d)) (scale : ℚ) (a : Vec d) : Output (Vector ℚ d) :=
  let nums := vector fun i : Fin d => cellRun Q scale (a i)
  let row := vector fun i : Fin d =>
    if i∈I then
      let z := (nums.value[i]:ℚ)/(Q:ℚ)
      ⟨z,[z]⟩
    else ⟨1,[1]⟩
  ⟨row.value,nums.writes++row.writes⟩

theorem query_value (K : ℕ) (I : Finset (Fin d)) (a : Vec d) :
    coordinates (queryRun (RepairRound.grid d K) I ((K:ℚ)*error I a) a).value=RepairExecutionWork.query K I a := by
  funext i
  by_cases active : i∈I <;>
    simp [queryRun,vector_value,coordinates,RepairExecutionWork.query,RepairMesh.Table.bound,active,cell_value]

def Arguments (a : Vec d) (scale : ℚ) (Q H : ℕ) : Prop :=
  ∀ i, let x := a i/scale
    let y := RepairMesh.clip x
    let z := (Q:ℚ)*(1-y)
    Fits H (a i) ∧ Fits H scale ∧ Fits H x ∧ Fits H y ∧ Fits H z ∧
    ∀ v∈(RawProjectionBits.descentTrace (Nat.clog 2 (2*Q+1)) z).2,Fits H v

private theorem nat_fits (Q : ℕ) : Fits Q.size (Q:ℚ) := by
  constructor
  · simpa using (show (Q:ℤ)≤2^Q.size by exact_mod_cast (Nat.lt_size_self Q).le)
  · simpa using (Nat.one_le_two_pow (n:=Q.size))

private theorem stored_fits (Q : ℕ) (pos : 0<Q) (scale : ℚ) (a : Vec d) (i : Fin d) :
    Fits Q.size ((cellRun Q scale (a i)).value:ℚ) := by
  rw [cell_value]
  let T := RepairMesh.prepare Q scale a
  have spec := RepairMesh.prepare_spec Q pos scale a i
  have bnd : |T.bound Q i|≤1 := abs_le.mpr ⟨(RepairMesh.clipped _).1.trans spec.1,spec.2.2⟩
  have mag : (|(T.num[i]:ℤ)|:ℚ)≤Q := by
    change |((T.num[i]:ℤ):ℚ)/(Q:ℚ)|≤1 at bnd
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) Q)] at bnd
    simpa only [one_mul,Int.cast_abs] using (div_le_iff₀ (by exact_mod_cast pos : (0:ℚ)<Q)).mp bnd
  constructor
  · have small : |(T.num[i]:ℤ)|≤(Q:ℤ) := by exact_mod_cast mag
    simpa using small.trans (show (Q:ℤ)≤2^Q.size by exact_mod_cast (Nat.lt_size_self Q).le)
  · simpa using (Nat.one_le_two_pow (n:=Q.size))

def budget (H Q : ℕ) := H+2*Q.size+8

private theorem cell_registers (Q : ℕ) (pos : 0<Q) (scale : ℚ) (a : Vec d) (i : Fin d) (H : ℕ)
    (args : Arguments a scale Q H) : ∀ v∈(cellRun Q scale (a i)).writes, Fits (budget H Q) v := by
  obtain ⟨ha,hs,hx,hy,hz,inside⟩ := args i
  let x := a i/scale
  let y := RepairMesh.clip x
  let z := (Q:ℚ)*(1-y)
  let floor := (RawProjectionBits.descentTrace (Nat.clog 2 (2*Q+1)) z).1.1
  let num := (Q:ℤ)-floor
  have hn : Fits Q.size (num:ℚ) := stored_fits Q pos scale a i
  have qf := nat_fits Q
  have one : Fits 0 (1:ℚ) := by norm_num [Fits]
  have hupper : Fits (budget H Q) (min 1 x) := by
    rcases le_total 1 x with h|h
    · rw [min_eq_left h];exact one.widen (Nat.zero_le _)
    · rw [min_eq_right h];exact hx.widen (by unfold budget;omega)
  have hd : Fits (H+1) (1-y) := by
    simpa only [sub_eq_add_neg,Nat.zero_add] using Fits.addends one hy.opposite
  have fs : Fits (Q.size+Q.size+1) (floor:ℚ) := by
    have eq : (floor:ℚ)=(Q:ℚ)-(num:ℚ) := by dsimp only [num];push_cast;ring
    rw [eq,sub_eq_add_neg];exact Fits.addends qf hn.opposite
  have first : ∀ v∈[a i,scale,x,1,min 1 x,-1,y,1-y,(Q:ℚ),z],Fits (budget H Q) v := by
    intro v mv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mv
    rcases mv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact hupper
      | exact ha.widen (by unfold budget;omega)
      | exact hs.widen (by unfold budget;omega)
      | exact hx.widen (by unfold budget;omega)
      | exact hy.widen (by unfold budget;omega)
      | exact hz.widen (by unfold budget;omega)
      | exact hd.widen (by unfold budget;omega)
      | exact qf.widen (by unfold budget;omega)
      | exact one.widen (Nat.zero_le _)
  intro v hit
  rcases List.mem_append.mp hit with front|last
  · rcases List.mem_append.mp front with start|logged
    · exact first _ start
    · exact (inside _ logged).widen (by unfold budget;omega)
  · rcases List.mem_cons.mp last with rfl|end_
    · exact fs.widen (by unfold budget;omega)
    · exact (List.mem_singleton.mp end_) ▸ hn.widen (by unfold budget;omega)

theorem query_registers (Q : ℕ) (pos : 0<Q) (I : Finset (Fin d)) (scale : ℚ) (a : Vec d) (H : ℕ)
    (args : Arguments a scale Q H) : ∀ v∈(queryRun Q I scale a).writes,Fits (budget H Q) v := by
  intro q hit
  rcases List.mem_append.mp hit with nums|row
  · exact vector_registers _ _ (fun i => cell_registers Q pos scale a i H args) _ nums
  · apply vector_registers _ _ _ q row
    intro i v mem
    by_cases active : i∈I
    · simp only [if_pos active,List.mem_singleton,vector_value,Fin.getElem_fin,Vector.getElem_ofFn] at mem
      exact mem ▸ (Fits.quotient (stored_fits Q pos scale a i) (nat_fits Q)).widen (by unfold budget;omega)
    · simp only [if_neg active,List.mem_singleton] at mem
      exact mem ▸ (show Fits 0 (1:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)

def updateRun (scale : ℚ) (a u : Vec d) : Output (Vector ℚ d) :=
  vector fun i : Fin d =>
    let correction := scale*u i
    let next := a i+correction
    ⟨next,[a i,scale,u i,correction,next]⟩

theorem update_value (K : ℕ) (I : Finset (Fin d)) (a u : Vec d) :
    coordinates (updateRun ((K:ℚ)*error I a) a u).value=RepairStateBits.update K I a u := by
  funext i;simp [updateRun,vector_value,coordinates,RepairStateBits.update]

theorem update_registers (a u : Vec d) (scale : ℚ) (W : ℕ)
    (h : ∀ i,Fits W (a i) ∧ Fits W scale ∧ Fits W (u i) ∧ Fits W (scale*u i) ∧ Fits W (a i+scale*u i)) :
    ∀ v∈(updateRun scale a u).writes,Fits W v := by
  apply vector_registers
  intro i q hq
  simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
    (show ∀ q∈[a i,scale,u i,scale*u i,a i+scale*u i],Fits W q from by simpa using h i) q hq

open CompactTightSystem SignExecutionSpine
open private SignExecutionSpine.tab from Multiflow.Complexity.Rounding.DoubleCliqueSignExecutionSpine
open private RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary
open private RepairInputRegisters.precision_width from Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters
variable {n m : ℕ} {G : Network n m}

def pivots {seen : ℕ→Finset (Fin d)→Vec d→Prop} : Trail seen → List (Site seen × Vec d)
  | .stop _ | .rebase _ _ => []
  | .pivot s a _ next => (s,a)::pivots next

theorem pivots_queries {seen : ℕ→Finset (Fin d)→Vec d→Prop} (tr : Trail seen)
    (asked : Finset (Fin d)→Vec d→Vec d) :
    (pivots tr).map (fun p => asked p.1.active p.2)=tr.queries asked := by
  induction tr with
  | stop s | rebase s _ => rfl
  | pivot s a j next ih => simp [pivots,Trail.queries,ih]

private theorem pivot_origin {seen : ℕ→Finset (Fin d)→Vec d→Prop} (tr : Trail seen)
    (select : Finset (Fin d)→Vec d→Vec d) (actual : tr.selectedAt select) {s a} (hit : (s,a)∈pivots tr) :
    a=select s.active s.point ∧ 0<error s.active a := by
  induction tr with
  | stop s | rebase s _ => simp [pivots] at hit
  | pivot s' a' j next ih =>
    rcases List.mem_cons.mp hit with eq|tail
    · cases eq;exact ⟨actual.1,actual.2.1⟩
    · exact ih actual.2.2.2 tail

def edges {seen : ℕ→Finset (Fin d)→Vec d→Prop} : Trail seen → List ((Site seen × Vec d) × Site seen)
  | .stop _ | .rebase _ _ => []
  | .pivot s a _ rest => ((s,a),rest.head)::edges rest

theorem edges_pivots {seen : ℕ→Finset (Fin d)→Vec d→Prop} (tr : Trail seen) :
    (edges tr).map Prod.fst=pivots tr := by
  induction tr with
  | stop s | rebase s _ => rfl
  | pivot s a j rest ih => simp [pivots,edges,ih]

private theorem edge_response {seen : ℕ→Finset (Fin d)→Vec d→Prop} (tr : Trail seen) {resp}
    (linked : tr.links resp) {s a next} (edge : ((s,a),next)∈edges tr) : resp s.active a next.point := by
  induction tr with
  | stop s | rebase s _ => simp [edges] at edge
  | pivot s' a' j rest ih =>
    rcases List.mem_cons.mp edge with h|h
    · cases h;exact linked.1
    · exact ih linked.2.2.2 h

/-- For every actual pivot the outward cell table yields its exact query.
The normalized answer returned on that very row is snapped, multiplied by
the stored scale, and added to the selected anchor. -/
def AtInput (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  let r := SignExecutionSpine.run hn hm c
  let T := SignExecutionSpine.tab hn hm c
  let E := rowCount G
  let d := colCount G
  let K := StrongFeasibility.scale E d 1
  let Q := RepairRound.grid d K
  let sm := fun e j => (r.unit e j).trans (by norm_num : (1:ℤ)≤2)
  let phase := RepairComparisonGrid.repairAuxiliary T.cells
  ∀ s a next, ((s,a),next)∈edges r.trace →
    let I := s.active
    let t := (K:ℚ)*error I a
    let mesh := queryRun Q I t a
    let q := RepairExecutionWork.query K I a
    coordinates mesh.value=q ∧ (∀ v∈mesh.writes,numdenWidth v≤W) ∧
    ∃ (ep : 0<error I a) (available : ∃ z, (rational T.coeff).mulVec a=(rational T.coeff).mulVec z ∧ ∀ i∈I,0≤z i)
      (hq : 0<Q) (box : ∀ i,|q i|≤1) (can : ∃ v,(rational T.coeff).mulVec v=0 ∧ (∀ i,|v i|≤1) ∧ ∀ i,-v i≤q i),
      let returned := RepairWithAuxiliary.runWith T.coeff T.cells r.same phase 2 K (by decide) sm
        (RepairSchedule.scale_pos E d 2) (by dsimp [K,E,d,StrongFeasibility.scale];omega)
        (by dsimp [K,E,d,StrongFeasibility.scale];omega) I a ep available
      let trial := RepairWithAuxiliary.sparseTrial T.coeff T.cells r.same phase q Q hq box can
      let correction := ReaderExecution.snapRun T.coeff (coordinates trial.point)
      let update := updateRun t a (coordinates correction.value)
      coordinates update.value=returned.point ∧ returned.point=next.point ∧
      ∀ v∈update.writes,numdenWidth v≤W

theorem original :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) → AtInput hn hm t (A*(input G c)^k) := by
  obtain ⟨A,k,all⟩ := RoundedRunBounds.original
  refine ⟨A+800012,max k 3,?_⟩
  intro n m hn hm G c t mode
  let r := SignExecutionSpine.run hn hm t
  let T := SignExecutionSpine.tab hn hm t
  let E := rowCount G
  let d := colCount G
  let K := StrongFeasibility.scale E d 1
  let Q := RepairRound.grid d K
  let N := input G c
  let W := A*N^k
  let P := N^(max k 3)
  have hp : 0<N := by dsimp [N,input];omega
  have ppos : 0<P := pow_pos hp _
  have kw : W≤A*P := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp (le_max_left ..))
  have precision := RepairInputRegisters.precision_width G c
  change 2*Q.size+1≤800003*N^3 at precision
  have qp := precision.trans (Nat.mul_le_mul_left 800003 (Nat.pow_le_pow_right hp (le_max_right k 3)))
  have room (H : ℕ) (h : H≤W) : budget H Q+1≤(A+800012)*P := by
    unfold budget;rw [Nat.add_mul];omega
  have outer := all hn hm G c
  obtain ⟨H,hw,pre⟩ := outer.signs
  obtain ⟨B,bw,post⟩ := outer.correction
  intro s a next edge
  have reached : (s,a)∈pivots r.trace := by
    rw [←edges_pivots]
    exact List.mem_map.mpr ⟨_,edge,rfl⟩
  obtain ⟨_,_,nextEq⟩ := edge_response r.trace r.linked edge
  obtain ⟨eq,positive⟩ := pivot_origin r.trace _ r.selection reached
  subst a
  have stage := pre t mode r.same r.unit r.can _ _ _ s.reached
  obtain ⟨old,U,ub,_,_,_,back⟩ := post t mode r.same r.unit r.can _ _ _ s.reached
  obtain ⟨available,result⟩ := back positive
  obtain ⟨hq,box,can,_,value,each,_⟩ := result
  let sm := fun e j => (r.unit e j).trans (by norm_num : (1:ℤ)≤2)
  let a := RepairExecutionWork.selected (SignReader.build T.coeff s.active 2 sm) K s.point
  let scale := (K:ℚ)*error s.active a
  have args : Arguments a scale Q H := stage.query
  refine ⟨query_value ..,fun v hit => (InputPolynomial.fits_length (query_registers Q hq s.active scale a H args _ hit)).trans
    (room H hw),positive,available,hq,box,can,?_,nextEq.symm,?_⟩
  · rw [ReaderExecution.snap_value,update_value]; exact value.symm
  · intro v hit
    rw [ReaderExecution.snap_value] at hit
    have pay : ∀ i, Fits W (a i) ∧ Fits W scale := fun i =>
      ⟨((stage.query i).1).widen hw,((stage.query i).2.1).widen hw⟩
    apply (InputPolynomial.fits_length (update_registers a _ scale W _ v hit)).trans
      ((by dsimp [budget];omega : W+1≤budget W Q+1).trans (room W le_rfl))
    intro i
    refine ⟨(pay i).1,(pay i).2,((each i).2.1).widen (ub.trans bw),((each i).2.2.1).widen (ub.trans bw),?_⟩
    have final := ((each i).2.2.2).widen (ub.trans bw)
    rw [value] at final
    exact final

end Multiflow.DoubleClique.SignMeshExecution
