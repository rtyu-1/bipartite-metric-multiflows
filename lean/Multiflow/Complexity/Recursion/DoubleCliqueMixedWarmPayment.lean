import Multiflow.Algorithm.Recursion.DoubleCliqueScopedWarmRates

/-! Pay the work of the same resumed frame by its incoming pending list,
its strictly spent shore score, and the slots in its realized compact cut. -/
namespace Multiflow.DoubleClique.Island.ScopedWarm
open GeneratorAssembly OptimizedPricing PersistentForkLoop FrozenEdgeArchive WarmArchiveGrid
open FrozenBatchSelector ForkPhaseWork PositiveSweepWork
open private allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ} {α : Type}

/-- A size read visits both terminal lists at each edge. A bounded number
of size reads, archive lengths and one additional view preparation can
be needed to construct a phase report and the indices of its continuation. -/
def accountingOps (S : ℕ) (a : WarmArchiveGrid.Charges) :=
  (a.forks+a.tags+a.cleans+1)*(256*(S+20)^2)

theorem accounting_step {S : ℕ} {G : Network n m} (room : 1+G.nV+G.nE≤S) :
    8*((2*(n+m)+10)*G.nE+12)+9*(S+1)^2+10*S+32≤256*(S+20)^2 := by
  have ar : n+m≤G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have scans := Nat.mul_le_mul (by omega : 2*(n+m)+10≤2*(S+20)) (by omega : G.nE≤S+20)
  nlinarith only [scans,Nat.zero_le S]

def frameOps (S : ℕ) (a : WarmArchiveGrid.Charges) :=
  a.forkOps+a.selectorOps+a.forkReadOps+a.tagReadOps+a.cleanupOps+a.cleanupReadOps+a.compactOps+a.boundaryOps+a.compactReadOps+accountingOps S a

def unitPrice (S : ℕ) := ForkTagPhases.rate S+visitBudget S+1024*(S+20)^2

theorem price_growth {S x : ℕ} (room : S+20≤x) :
    unitPrice S≤6400001100*(x^2*(x.sqrt+1)*(1+Nat.clog 2 x)^4) := by
  let M := x^2*(x.sqrt+1)*(1+Nat.clog 2 x)^4
  have s : S≤x := by omega
  have pos : 1≤x := by omega
  have sq : x^2≤M := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  have big : (S+20)^2≤M := (Nat.pow_le_pow_left room 2).trans sq
  have short : (S+1)^2≤M := (Nat.pow_le_pow_left (by omega : S+1≤x) 2).trans sq
  have linear : x≤x^2 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤2)
  have full := linear.trans sq
  have one := pos.trans full
  have eq : allowance x=1280000000*M := by unfold allowance;dsimp only [M];ring
  have m := allowance_mono (show S+4≤x by omega)
  rw [eq] at m
  have vb : visitBudget S≤5120000056*M := by unfold visitBudget;omega
  have f : ForkTagPhases.rate S≤1280000000*M := by
    have h := allowance_mono s
    rw [eq] at h
    exact (show ForkTagPhases.rate S=allowance S by unfold ForkTagPhases.rate PersistentCost.query ForkPhaseSchedule.multiplier allowance;ring) ▸ h
  change unitPrice S≤6400001100*M
  unfold unitPrice
  omega

def priceCoefficient := 6400001100*40^2*7*7^4

theorem price_at {S b overall : ℕ} (size : S+20≤40*(b+1)) (ceiling : b+1≤overall) :
    unitPrice S≤(priceCoefficient*(1+Nat.clog 2 overall)^4)*BridgeTreeCredit.localPrice b := by
  let x := 40*(b+1)
  have root : x.sqrt+1≤7*((b+1).sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    calc
      x ≤ 49*(b+1) := by dsimp [x];omega
      _ < 49*((b+1).sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' _) (by decide)
      _ = (7*((b+1).sqrt+1))^2 := by ring
  have logs : 1+Nat.clog 2 x≤7*(1+Nat.clog 2 overall) := by
    have lg : Nat.clog 2 x≤6+Nat.clog 2 overall := by
      apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
      rw [pow_add]
      exact Nat.mul_le_mul (by decide : 40≤2^6) (ceiling.trans (Nat.le_pow_clog (by decide) overall))
    omega
  apply (price_growth size).trans
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left (x^2) root)
    (Nat.pow_le_pow_left logs 4))).trans_eq (by dsimp only [priceCoefficient,BridgeTreeCredit.localPrice,x];ring)

end Multiflow.DoubleClique.Island.ScopedWarm

namespace Multiflow.DoubleClique.Island.RankedWarm
open GeneratorAssembly OptimizedPricing PersistentForkLoop FrozenEdgeArchive WarmArchiveGrid
open FrozenBatchSelector ForkPhaseWork PositiveSweepWork
open ScopedWarm (frameOps unitPrice)
open private allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ} {α : Type}

set_option maxHeartbeats 800000 in
theorem resume_payment (hn : 2≤n) (hm : 2≤m) (S : ℕ) (G : Network n m)
    (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c) (normal : UnitFour G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) (finish : Finish n m 2 (ForkTagPotential.mass G c) (BridgeMassOrder.score G c) α) :
    let t := (resume hn hm (by decide : 0<2) S G c vs a normal base cost cache room finish).2
    ∃ (H : Network n m) (d : Fin H.nE→ℕ) (b : ℕ) (input : LiveCore.FrozenInput H d b)
        (small : ForkTagPotential.mass H d≤ForkTagPotential.mass G c) (edgeCap : BridgeMassOrder.score H d≤BridgeMassOrder.score G c),
      1+H.nV+H.nE≤S ∧ t.payload=(finish H d b input small edgeCap).2 ∧ input.cut.Nodup ∧
      BridgeMassOrder.score H d≤BridgeMassOrder.score G c ∧
      frameOps S t.toCharges≤(3*vs.length+16*(BridgeMassOrder.score G c-BridgeMassOrder.score H d+input.cut.length+1))*unitPrice S := by
  let hk : 0<2 := by decide
  let t := (resume hn hm hk S G c vs a normal base cost cache room finish).2
  obtain ⟨H,d,b,input,small,edgeCap,dim,payload,arch,calls,drop,unique⟩ := resume_actual hn hm hk S G c vs a normal base cost cache room finish
  change t.batches+a.live.card≤4*t.forks+t.tags+3*t.cleans+1+input.cut.length at arch
  change t.boundaryCalls≤ input.cut.length+1 at calls
  change 2*t.forks+t.tags+t.cleans+BridgeMassOrder.score H d≤BridgeMassOrder.score G c at drop
  refine ⟨H,d,b,input,small,edgeCap,dim,payload,unique,by omega,?_⟩
  let slots := (S+20)^2
  let f := t.forks
  let z := t.tags
  let h := t.cleans
  let cut := input.cut.length
  let q := vs.length
  let delta := BridgeMassOrder.score G c-BridgeMassOrder.score H d
  have movement : 2*f+z+h≤delta := by dsimp [delta,f,z,h];omega
  have normalVerts : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have nm : n+m≤S := by unfold ForkTagPotential.size ForkPhaseSchedule.size at room;omega
  have SS : S*S≤slots := by simpa only [slots,pow_two] using Nat.mul_le_mul (show S≤S+20 by omega) (show S≤S+20 by omega)
  have linear : S≤slots := (Nat.le_add_right _ 20).trans (by dsimp [slots];simpa using Nat.pow_le_pow_right (by omega : 0<S+20) (by decide : 1≤2))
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
  have cleanup := t.cleanup
  have unwind := t.cleanupReads
  have compact := t.compact
  have inv := t.compactReads trivial
  have rd : t.forkReadOps≤f*(3*slots) := t.reads.trans (Nat.mul_le_mul_left _ read)
  have tr : t.tagReadOps≤z*(15*slots) := t.tagReads.trans (Nat.mul_le_mul_left _ tag)
  have prep : t.cleanupOps≤(h+1)*(96*slots) :=
    cleanup.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by simpa only [pow_two] using SS)))
  have up : t.cleanupReadOps≤h*(384*slots) :=
    unwind.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by simpa only [pow_two] using SS)))
  have lift : t.compactReadOps≤4*slots := by change t.compactReadOps≤2*(2*S) at inv;omega
  have build : t.compactOps≤9*slots := compact.trans (Nat.mul_le_mul_left _ short)
  have visits : t.batches+t.boundaryCalls≤4*f+z+3*h+2+2*cut := by dsimp only [f,z,h,cut];omega
  have fork : t.forkOps≤(3*q+12*f+6*z+6*h)*ForkTagPhases.rate S := t.scan.trans (Nat.mul_le_mul_right _ t.queue)
  have sel := t.selector
  have visit : BoundaryPriceWork.queryBudget S≤visitBudget S := by
    have mono := allowance_mono (show S≤S+4 by omega)
    unfold BoundaryPriceWork.queryBudget visitBudget
    omega
  have last := t.prices.trans (Nat.add_le_add (Nat.mul_le_mul_left _ short) (Nat.mul_le_mul_left t.boundaryCalls visit))
  have sel' : t.selectorOps≤t.batches*visitBudget S+(z+h+1)*(13*slots) :=
    sel.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ setup) _)
  have probes := Nat.mul_le_mul_right (visitBudget S) visits
  rw [Nat.add_mul] at probes
  let F := 3*q+16*(delta+cut+1)
  have qa : 3*q+12*f+6*z+6*h≤F := by dsimp only [F];omega
  have qb : 4*f+z+3*h+2+2*cut≤F := by dsimp only [F];omega
  have qc : 3*f+15*z+96*(h+1)+384*h+4+9+15+13*(z+h+1)+256*(f+z+h+1)≤1024*F := by dsimp only [F];omega
  have costA := Nat.mul_le_mul_right (ForkTagPhases.rate S) qa
  have costB := Nat.mul_le_mul_right (visitBudget S) qb
  have costC := Nat.mul_le_mul_right slots qc
  change t.forkOps+t.selectorOps+t.forkReadOps+t.tagReadOps+t.cleanupOps+t.cleanupReadOps+t.compactOps+t.boundaryOps+t.compactReadOps+(f+z+h+1)*(256*slots)≤
    F*(ForkTagPhases.rate S+visitBudget S+1024*slots)
  nlinarith only [rd,tr,prep,up,lift,build,fork,sel',last,probes,costA,costB,costC]

end Multiflow.DoubleClique.Island.RankedWarm
