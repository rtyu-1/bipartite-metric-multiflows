import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFramePayment
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedBoundaryWork

/-! The price for a warm frame follows the actual queue and the cleanup
recursion. The active entries of the archive carry the selector credit
from one phase to the next. -/
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm

open AlgorithmArithmeticSparse GeneratorAssembly EdgePriceQuery OptimizedPricing PersistentForkLoop
open FrozenEdgeArchive ForkGridPhase ForkValueScan LiveCore BridgeMassOrder
open private attained base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private sizes row_volume from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
open private Continuation phasePackage advanceFrame drive_succ from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
open private Multiflow.DoubleClique.Island.RoundedRankedWarm.leafAt Multiflow.DoubleClique.Island.RoundedRankedWarm.drive
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.phase
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.terminal
  Multiflow.DoubleClique.Island.RoundedRankedWarm.Charges.restore from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
open private Multiflow.DoubleClique.Island.RoundedLiveCore.boundary
  Multiflow.DoubleClique.Island.RoundedLiveCore.boundary_spec from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedLiveCore
variable {n m S bound roof : ℕ}

private def Paid (finish : RankedWarm.Finish n m 2 bound roof ℕ) (S credit live parent ops : ℕ) : Prop :=
  ∃ (H : Network n m) (d : Fin H.nE→ℕ) (base : ℕ) (input : FrozenInput H d base)
    (mass : ForkTagPotential.mass H d≤bound) (cap : score H d≤roof),
    1+H.nV+H.nE≤S ∧ input.cut.Nodup ∧ score H d≤parent ∧
    ops+(live+16*score H d)*unitPrice n m S ≤
      (finish H d base input mass cap).2+(credit+16*parent+16*input.cut.length)*unitPrice n m S

private theorem rates {G : Network n m} {c : Fin G.nE→ℕ} (room : ForkTagPotential.size G c≤S) :
    let p := unitPrice n m S
    1024*(S+20)^2≤p ∧ FrozenBatchPhase.setupBudget S≤p ∧
      TagGridPhase.readRate n m 2 S≤p ∧ TagGridPhase.tagRate n m 2 S≤p ∧
      RoundedPositiveCalls.visitBudget n m S≤p ∧ RoundedPositiveCalls.allowance n m S≤p := by
  let slots := (S+20)^2
  have paid : 1024*slots≤unitPrice n m S :=
    (by dsimp only [ScopedWarm.unitPrice,slots]; omega : 1024*slots≤ScopedWarm.unitPrice S).trans (le_max_left ..)
  have normalVerts : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have nm : n+m≤S := by unfold ForkTagPotential.size ForkPhaseSchedule.size at room;omega
  have SS : S*S≤slots := by simpa only [slots,pow_two] using Nat.mul_le_mul (show S≤S+20 by omega) (show S≤S+20 by omega)
  have short : (S+1)^2≤slots := Nat.pow_le_pow_left (by omega : S+1≤S+20) 2
  have setup : FrozenBatchPhase.setupBudget S≤13*slots := by unfold FrozenBatchPhase.setupBudget;omega
  have read : TagGridPhase.readRate n m 2 S≤3*slots := by
    unfold TagGridPhase.readRate
    have u := Nat.mul_le_mul_left S nm
    have v : (S+15)*(S+2)≤slots := by simpa only [slots,pow_two] using Nat.mul_le_mul (show S+15≤S+20 by omega) (show S+2≤S+20 by omega)
    nlinarith only [u,v,SS]
  have tag : TagGridPhase.tagRate n m 2 S≤15*slots := by
    unfold TagGridPhase.tagRate
    have u : (S+2)*S≤slots := by simpa only [slots,pow_two] using Nat.mul_le_mul (show S+2≤S+20 by omega) (show S≤S+20 by omega)
    have v : (4*S+n+m+16)*(S+1)≤5*slots := by
      have h := Nat.mul_le_mul (show 4*S+n+m+16≤5*(S+20) by omega) (show S+1≤S+20 by omega)
      exact h.trans_eq (by dsimp only [slots];ring)
    have l : 1≤slots := Nat.one_le_pow _ _ (by omega : 0<S+20)
    nlinarith only [u,v,l]
  have v : RoundedPositiveCalls.visitBudget n m S + RoundedPositiveCalls.allowance n m S≤unitPrice n m S := le_max_right .. 
  exact ⟨paid,by omega,by omega,by omega,by omega,by omega⟩

private theorem phase_paid {G : Network n m} {c : Fin G.nE→ℕ} (room : ForkTagPotential.size G c≤S)
    {α : ℕ→ℕ→Type} {q stored} (r : RoundedWarmBatchGrid.Run G c 2 S q stored α)
    {live last parent : ℕ} (inventory : r.batches+live≤4*r.out.forks+r.out.tags+1+last)
    (ranks : 2*r.out.forks+r.out.tags+parent≤score G c) :
    let spent :=  r.out.forkOps+r.out.selectorOps+
      (r.out.forkReadOps+r.out.tagReadOps+(r.out.forks+r.out.tags+1)*(256*(S+20)^2))
    spent+(live+13+16*parent)*unitPrice n m S ≤ (3*q+16+16*score G c+last)*unitPrice n m S := by
  let p := unitPrice n m S
  let f := r.out.forks
  let t := r.out.tags
  have ⟨wide,setup,read,tag,visit,scalar⟩ := rates room
  have edits : 256*(S+20)^2≤p := by omega
  have A := r.forks.trans (Nat.mul_le_mul r.calls scalar)
  have B := r.selector.trans (Nat.add_le_add (Nat.mul_le_mul_left _ visit) (Nat.mul_le_mul_left _ setup))
  have C := r.reads.trans (Nat.mul_le_mul_left _ read)
  have D := r.tagReads.trans (Nat.mul_le_mul_left _ tag)
  have E := Nat.mul_le_mul_left (f+t+1) edits
  have sum := Nat.add_le_add (Nat.add_le_add A B) (Nat.add_le_add (Nat.add_le_add C D) E)
  have count : (3*q+12*f+6*t)+(r.batches+(t+1))+(f+t+(f+t+1))+(live+13+16*parent)
      ≤ 3*q+16+16*score G c+last := by dsimp only [f,t] at *; omega
  have final := Nat.mul_le_mul_right p count
  change _+(live+13+16*parent)*p≤_
  dsimp only [p,f,t] at E sum final ⊢
  nlinarith only [sum,final]

private theorem cleanup_paid (finish : RankedWarm.Finish n m 2 bound roof ℕ) {G : Network n m}
    {c : Fin G.nE→ℕ} (room : ForkTagPotential.size G c≤S)
    {hn : 0<n} {hm : 0<m} {a : Archive G c} (s : WarmCleanup.Step hn hm 2 S G c a)
    (before after child : ℕ) (scan : before≤96*S^2) (back : after≤128*(2+1)*S^2)
    (known : Paid finish S (3*s.queue.length+16) s.archive.live.card (score s.graph s.capacity) child) :
    Paid finish S 13 a.live.card (score G c) (before+child+after) := by
  obtain ⟨H,d,b,input,mass,cap,dim,nd,rank,body⟩ := known
  have fall := s.smaller
  have old := s.retained
  have queue := s.length
  refine ⟨H,d,b,input,mass,cap,dim,nd,by omega,?_⟩
  let p := unitPrice n m S
  have wide := (rates room).1
  have sq := Nat.pow_le_pow_left (by omega : S≤S+20) 2
  have fee : before+after≤p := by change _≤unitPrice n m S; omega
  have count : 1+(3*s.queue.length+16+16*score s.graph s.capacity+16*input.cut.length)+a.live.card
      ≤ 13+16*score G c+16*input.cut.length+s.archive.live.card := by omega
  have paid := Nat.mul_le_mul_right p count
  dsimp only [p] at fee paid
  nlinarith only [body,fee,paid]

private theorem ready_balance {before setup boundary read tail price cut size live rank parent : ℕ}
    (scan : before≤96*size^2) (prepare : setup≤9*(size+1)^2)
    (visits : boundary≤15*(size+1)^2+(cut+1)*price) (rows : read≤4*size)
    (room : 1024*(size+20)^2≤price) (retained : live≤cut) (ranks : rank≤parent) :
    (before+setup+boundary+read+tail)+(live+16*rank)*price ≤
      tail+(13+16*parent+16*cut)*price := by
  have sq := Nat.pow_le_pow_left (by omega : size≤size+20) 2
  have sq1 := Nat.pow_le_pow_left (by omega : size+1≤size+20) 2
  have lin : size≤(size+20)^2 := (Nat.le_add_right _ _).trans (Nat.le_self_pow (by decide : 2≠0) _)
  have fixed : before+setup+15*(size+1)^2+read≤price := by omega
  have enough : 1+(cut+1)+live+16*rank≤13+16*parent+16*cut := by omega
  have credit := Nat.mul_le_mul_right price enough
  nlinarith only [visits,fixed,credit]


private theorem ready_fields {α : Type*} (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (u : ∀ j,o.capacity j≤1) (e : InnerEuler o.graph o.capacity) (base : ℕ)
    (witness : ∀ J,Optimal o.graph o.capacity J → (base:ℝ)=2*Multiflow.DoubleClique.value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,
      queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (frozen : FrozenBatchPhase.Boundary o) (normalized free)
    (finish : (T : LiveCore.View o.graph o.capacity) → FrozenInput T.graph T.capacity base →
      ForkGridPhase.Answer T.graph T.capacity 2 × α) :
    let prep := LiveCore.prepare o.graph o.capacity
    let T := prep.value
    let batch := Multiflow.DoubleClique.Island.RoundedLiveCore.boundary T (by omega : 0<n) (by omega : 0<m)
    let out := RoundedLiveCore.regularMeterObservedAt hn hm o u e base witness closed frozen normalized free finish
    ∃ x : FrozenInput T.graph T.capacity base,
      x.cut=batch.value.1 ∧ x.calls=batch.value.2 ∧ out.1.setupOps=prep.ops ∧
      out.1.boundaryOps=batch.ops ∧ out.2=(finish T x).2 ∧
      out.1.readOps=(finish T x).1.val.length+((finish T x).1.val.map fun z => z.1.steps.length).sum := by
  dsimp only [RoundedLiveCore.regularMeterObservedAt]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

attribute [local irreducible] RoundedLiveCore.regularMeterObservedAt


set_option maxRecDepth 4096 in
private theorem ready_paid {α : Type} (hn : 2≤n) (hm : 2≤m) (finish : RankedWarm.Finish n m 2 bound roof ℕ)
    (o : Output n m) (archive : Archive o.graph o.capacity)
    (room : ForkTagPotential.size o.graph o.capacity≤S) (u : ∀ j,o.capacity j≤1) (e : InnerEuler o.graph o.capacity)
    (value : ℕ) (witness : ∀ J,Optimal o.graph o.capacity J → (value:ℝ)=2*Multiflow.DoubleClique.value J)
    (closed : ∀ v,∀ Q : FourFork o.graph o.capacity v,
      queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) value Q=none)
    (frozen : FrozenBatchPhase.Boundary o) (normalized free)
    (cap : ∀ T : LiveCore.View o.graph o.capacity, ForkTagPotential.mass T.graph T.capacity≤bound)
    (cheap : ∀ T : LiveCore.View o.graph o.capacity, score T.graph T.capacity≤roof)
    (endpoint : (T : LiveCore.View o.graph o.capacity) → FrozenInput T.graph T.capacity value → α)
    (before : ℕ) (scan : before≤96*S^2) :
    let final := RoundedLiveCore.regularMeterObservedAt hn hm o u e value witness closed frozen normalized free
      (fun T x => let y := finish T.graph T.capacity value x (cap T) (cheap T); (⟨y.1.paths,y.1.optimal⟩,(y.2,endpoint T x)))
    Paid finish S 13 archive.live.card (score o.graph o.capacity)
      (before+final.1.setupOps+final.1.boundaryOps+final.1.readOps+final.2.1) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let T := (LiveCore.prepare o.graph o.capacity).value
  let inner (T : LiveCore.View o.graph o.capacity) (x : FrozenInput T.graph T.capacity value) :=
    finish T.graph T.capacity value x (cap T) (cheap T)
  let final := RoundedLiveCore.regularMeterObservedAt hn hm o u e value witness closed frozen normalized free
    (fun T x => let y := inner T x; (⟨y.1.paths,y.1.optimal⟩,(y.2,endpoint T x)))
  obtain ⟨input,cut,calls,setup,edge,out,rows⟩ := ready_fields hn hm o u e value witness closed
    frozen normalized free (fun T x => let y := inner T x; (⟨y.1.paths,y.1.optimal⟩,(y.2,endpoint T x)))
  obtain ⟨nv,ne⟩ := sizes T
  have sz : 1+o.graph.nV+o.graph.nE≤S := by unfold ForkTagPotential.size ForkPhaseSchedule.size at room; omega
  have dim : 1+T.graph.nV+T.graph.nE≤S := by omega
  have rank : score T.graph T.capacity≤score o.graph o.capacity := (compact_score o.capacity T).le
  have exactCut := cut.trans (Multiflow.DoubleClique.Island.RoundedLiveCore.boundary_spec T pn pm).1
  have unique : input.cut.Nodup := by rw [exactCut,T.boundary_eq]; exact List.Nodup.filter _ (List.nodup_finRange _)
  have retained : archive.live.card ≤ input.cut.length := by
    rw [exactCut]
    exact T.archive_live_boundary pn pm archive u
  refine ⟨T.graph,T.capacity,value,input,cap T,cheap T,dim,unique,rank,?_⟩
  let p := unitPrice n m S
  have wide := (rates room).1
  have visit := (rates room).2.2.2.2.1
  have build := LiveCore.prepare_at_size o.graph o.capacity sz
  have spent := RoundedLiveCore.boundaryCost_at T pn pm u sz
  have q := input.call_bound
  have base := Nat.mul_le_mul (calls.symm.le.trans q) visit
  have setupBound : final.1.setupOps≤9*(S+1)^2 := setup.le.trans build
  have bound := edge.le.trans (spent.trans (Nat.add_le_add_left base _))
  have rd := row_volume (by decide : 0<2) (inner T input).1.paths (inner T input).1.positive input.normal.1
    (inner T input).1.optimal.1
  have read : final.1.readOps≤4*S := rows.le.trans (rd.trans (by omega))
  have tail : final.2.1=(inner T input).2 := congrArg Prod.fst out
  change (before+final.1.setupOps+final.1.boundaryOps+final.1.readOps+final.2.1)+
    (archive.live.card+16*score T.graph T.capacity)*p≤(inner T input).2+(13+16*score o.graph o.capacity+16*input.cut.length)*p
  rw [tail]
  exact @ready_balance before final.1.setupOps final.1.boundaryOps final.1.readOps (inner T input).2
    p input.cut.length S archive.live.card (score T.graph T.capacity) (score o.graph o.capacity)
    scan setupBound bound read wide retained rank

end Multiflow.DoubleClique.Island.RoundedRankedWarm
