import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenReportWork
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCatalogWork
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafRates

/-! Sum the checked reports of the actual rounded frozen solver, including
sewing, catalog construction and restoration to original edges. -/
namespace Multiflow.DoubleClique.Island.RoundedFrozenPhysical
open CutParity GeneratorAssembly LiveCore Frozen EdgePriceQuery
open Frozen.PhysicalBlock hiding indexedReport
open private RoundedFrozenPhysical.indexedReport from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenPhysical
open private compactSlots from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBudget
open private RoundedPositiveCalls.allowance_mono from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
open RoundedLeafWork (rate rate_mono)
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

private theorem collect_charges (B : Frozen.Instance n m) (pn : 0<n) (pm : 0<m) (fallback : Terminal n m)
    (C : Catalog B fallback) (results : (U : Component B.G B.c) → AlgorithmArithmeticSparse.Work
      (LocalReports.Checked (C.get U).graph (C.get U).caps) × ℕ) (nd : NoSleeves.NoDirect B.c) :
    let run := collectWithSetup B pn pm fallback C results nd
    run.1.ops=(∑ i : Fin C.index.ids.length, (results (C.index.equiv i)).1.ops) ∧
    run.2=(∑ i : Fin C.index.ids.length, (results (C.index.equiv i)).2) := by
  simp only [collectWithSetup,Vector.getElem_ofFn,Fin.eta,and_self]

private theorem table_work (B : Frozen.Instance n m) (normal : UnitFour B.G B.c) (hn : 3≤n) (hm : 3≤m)
    (nd : NoSleeves.NoDirect B.c) (fallback : Terminal n m) (C : Catalog B fallback)
    (owned : ∀ U, (∀ f∈minimizers B.G B.c,f.val U.minVertex=.center) → LocalReports.HasOwner (C.get U).graph (C.get U).caps)
    (S : ℕ) (ambient : compactScope B.G≤S) :
    let results := fun U => RoundedFrozenPhysical.indexedReport (by omega : 0<n) (by omega : 0<m) (C.get U) (owned U)
    let run := collectWithSetup B (by omega) (by omega) fallback C results nd
    run.1.ops≤307200*B.G.nE*rate S ∧ run.2≤128*B.G.nE*(1+B.G.nV+B.G.nE)^2 := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let blocks := C.get
  let results (U) := RoundedFrozenPhysical.indexedReport pn pm (blocks U) (owned U)
  let run := collectWithSetup B pn pm fallback C results nd
  have charged := collect_charges B pn pm fallback C results nd
  let sz (i : Fin C.index.ids.length) := compactSlots (C.get (C.index.equiv i))
  have total := CompactEdges.catalog_size_edges C normal sz 300 300 300 (fun i => by unfold sz compactSlots;omega)
  have budget : ∑ i,sz i≤2400*B.G.nE := by omega
  have localOps : run.1.ops≤307200*B.G.nE*rate S := by
    rw [show run.1.ops=_ from charged.1]
    calc _ ≤ ∑ i : Fin C.index.ids.length, 128*sz i*rate (compactScope B.G) :=
            Finset.sum_le_sum fun i _ => (indexed_cost normal (by omega) (by omega) (blocks (C.index.equiv i)) (owned _)).1
         _ ≤ 128*(2400*B.G.nE)*rate S := by
           rw [←Finset.sum_mul,←Finset.mul_sum]
           exact Nat.mul_le_mul (Nat.mul_le_mul_left _ budget) (rate_mono ambient)
         _ = _ := by ring
  have setup : run.2≤128*B.G.nE*(1+B.G.nV+B.G.nE)^2 := by
    rw [show run.2=_ from charged.2]
    have fees (i : Fin C.index.ids.length) := (indexed_cost normal (by omega) (by omega) (blocks (C.index.equiv i)) (owned _)).2
    have totalFees := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => fees i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at totalFees
    have amount := Nat.mul_le_mul_right (64*(1+B.G.nV+B.G.nE)^2) (CompactEdges.catalog_count_edges C normal)
    exact totalFees.trans (amount.trans_eq (by ring))
  exact ⟨localOps,setup⟩

private theorem sewing_bill (B : Frozen.Instance n m) {fallback : Terminal n m} (C : Catalog B fallback)
    (v : Sewn B) (solverOps setupOps S : ℕ) (ambient : compactScope B.G≤S)
    (localOps : solverOps≤307200*B.G.nE*rate S) (setup : setupOps≤128*B.G.nE*(1+B.G.nV+B.G.nE)^2)
    (rates : C.edgeOps≤B.G.nE*RoundedPositiveCalls.allowance n m (1+B.G.nV+B.G.nE) ∧
      C.siteOps≤4*B.G.nE*(RoundedPositiveCalls.allowance n m (2+B.G.nV+B.G.nE)+1)) :
    C.edgeOps+C.siteOps+solverOps+v.portProbes+v.parseOps+v.walkOps+v.fragmentOps+setupOps+C.indexOps+v.inputOps
      ≤310000*(1+B.G.nE)*rate S := by
  let E := B.G.nE
  let V := B.G.nV
  let q := rate S
  have room : 1200*(1+V+E)≤S := ambient
  have sq : S^2≤q := by have := RoundedLeafWork.square_le_rate S; dsimp only [q];omega
  have linear : S≤q := (by simpa using (Nat.pow_le_pow_right (by omega : 1≤S) (by decide : 1≤2)) : S≤S^2).trans sq
  have ed : C.edgeOps≤E*q :=
    rates.1.trans (Nat.mul_le_mul_left E ((RoundedPositiveCalls.allowance_mono (by omega : 1+V+E≤S)).trans
      (RoundedPositiveCalls.allowance_physical B.G S (by omega))))
  have loc : solverOps≤307200*E*q := localOps
  have hSite : RoundedPositiveCalls.allowance n m (2+V+E)≤q := (RoundedPositiveCalls.allowance_mono (n:=n) (m:=m) (by omega : 2+V+E≤S)).trans
      (RoundedPositiveCalls.allowance_physical B.G S (by omega))
  have st : C.siteOps≤8*E*q :=
    rates.2.trans ((Nat.mul_le_mul_left (4*E) (by change RoundedPositiveCalls.allowance n m (2+V+E)+1≤2*q;omega)).trans_eq (by ring))
  have ports : v.portProbes≤16*E*q := by
    have a : v.portProbes≤16*(E*E) := by simpa only [pow_two] using v.bounded.1
    rw [←Nat.mul_assoc] at a
    exact a.trans (Nat.mul_le_mul_left _ (by omega : E≤q))
  have ps : (V+1)^2≤q := (Nat.pow_le_pow_left (by omega : V+1≤S) 2).trans sq
  have parsed : v.parseOps≤q+72*E*q := by
    have a : v.parseOps≤V+4*E*(18*(V+1)^2) := v.parseBound
    have b := a.trans (Nat.add_le_add (by omega : V≤q) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 18 ps)))
    exact b.trans_eq (by ring)
  have roots : n+m≤V := by
    simpa [V,Terminal] using Fintype.card_le_of_injective B.G.terminal B.G.terminal_injective
  have width : 2*(n+m)+V+5≤5*S := by omega
  have span : (2*(n+m)+V+5)*(4*E)≤20*q := by
    calc
      _ ≤ (5*S)*(4*S) := Nat.mul_le_mul width (by omega)
      _ = 20*S^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ sq
  have per : WalkTrace.endLimit B.G (2*E) (4*E) ≤ 32*q := by
    change 6+4*(n+m)+2*E+(2*(n+m)+V+5)*(4*E)≤32*q
    omega
  have walk : v.walkOps≤q+128*E*q := by
    have a : v.walkOps≤n+m+4*E*WalkTrace.endLimit B.G (2*E) (4*E) := v.walkBound
    have b := a.trans (Nat.add_le_add (by omega : n+m≤q) (Nat.mul_le_mul_left (4*E) per))
    exact b.trans_eq (by ring)
  have fragment : v.fragmentOps≤84*E*q := by
    have raw : v.fragmentOps≤84*E := v.fragmentBound
    exact raw.trans (Nat.le_mul_of_pos_right _ (by omega : 0<q))
  have setupPaid : setupOps≤128*E*q := by
    have raw : setupOps≤128*E*(1+V+E)^2 := setup
    exact raw.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : 1+V+E≤S) 2).trans sq))
  have index : C.indexOps+v.inputOps≤64*q := by
    have raw : (C.indexOps+v.inputOps)≤64*(1+V+E)^2 := by
      have cBound := C.indexBound
      have inputBound := v.inputBound
      dsimp only [V,E]
      omega
    exact raw.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : 1+V+E≤S) 2).trans sq))
  change C.edgeOps+C.siteOps+solverOps+v.portProbes+v.parseOps+v.walkOps+v.fragmentOps+setupOps+C.indexOps+v.inputOps≤310000*(1+E)*q
  nlinarith only [ed,st,loc,ports,parsed,walk,fragment,setupPaid,index]

set_option maxHeartbeats 800000 in
private theorem sewing (B : Frozen.Instance n m) (normal : UnitFour B.G B.c) (conn : Connected B)
    (live : B.cut≠[]) (hn : 3≤n) (hm : 3≤m) (nd : NoSleeves.NoDirect B.c)
    (C : Catalog B (.inl ⟨0,by omega⟩)) (S : ℕ) (ambient : compactScope B.G≤S)
    (rates : C.edgeOps≤B.G.nE*RoundedPositiveCalls.allowance n m (1+B.G.nV+B.G.nE) ∧
      C.siteOps≤4*B.G.nE*(RoundedPositiveCalls.allowance n m (2+B.G.nV+B.G.nE)+1)) :
    (sew B normal conn live hn hm nd C).ops≤310000*(1+B.G.nE)*rate S := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let fallback : Terminal n m := .inl ⟨0,pn⟩
  let blocks := C.get
  let T := fun U => (blocks U).specification
  have owned (U) (center : ∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) :
      LocalReports.HasOwner (blocks U).graph (blocks U).caps := by
    have canonical := center_owner B normal conn live (by omega) (by omega) nd T U center
    simp only [LocalReports.HasOwner,LocalReports.Tight,LocalReports.redMass,LocalReports.blueMass,terminal_degree]
    exact canonical
  let results (U) := RoundedFrozenPhysical.indexedReport pn pm (blocks U) (owned U)
  let run := collectWithSetup B pn pm fallback C results nd
  have tables := table_work B normal hn hm nd fallback C owned S ambient
  exact sewing_bill B C run.1.value run.1.ops run.2 S ambient tables.1 tables.2 rates

def queryCoefficient := (100000000128*2048)*24000^2*155*(1+Nat.clog 2 24000)^6

def coefficient := 310000*queryCoefficient

private theorem rate_bound {S b B : ℕ} (size : S≤20*(b+1)) (top : b+1≤B) :
    rate (1200*S)≤(queryCoefficient*(1+Nat.clog 2 B)^6)*BridgeTreeCredit.localPrice b := by
  let x := 24000*(b+1)
  have dim : 1200*S≤x := by dsimp [x];omega
  have logs : 1+Nat.clog 2 x≤(1+Nat.clog 2 24000)*(1+Nat.clog 2 B) :=
    MixedTreeCredit.scaled_log 24000 top
  have root : x.sqrt+1≤155*((b+1).sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    calc x ≤ 24025*(b+1) := by dsimp [x];omega
         _ < 24025*((b+1).sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' _) (by decide)
         _ = (155*((b+1).sqrt+1))^2 := by ring
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left ((100000000128*2048)*x^2) root)
    (Nat.pow_le_pow_left logs 6)
  exact (rate_mono dim).trans (h.trans_eq (by dsimp [queryCoefficient,x,BridgeTreeCredit.localPrice];ring))

/-- Uniform debit for the realized connected frozen component. -/
theorem read_work (hn : 3≤n) (hm : 3≤m) (base : ℕ) (data : FrozenInput G c base)
    (nd : NoSleeves.NoDirect c) (reach : ActiveEmptySolve.Reach G c) (live : data.cut≠[])
    {S b B : ℕ} (room : 1+G.nV+G.nE≤S) (size : S≤20*(b+1)) (top : b+1≤B) :
    (read hn hm base data nd reach live).ops≤
      (coefficient*(1+Nat.clog 2 B)^6)*(BridgeMassOrder.score G c+1)*BridgeTreeCredit.localPrice b := by
  let J : Frozen.Instance n m := ⟨G,c,data.one,data.core,data.cut,data.correct⟩
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let fallback : Terminal n m := .inl ⟨0,pn⟩
  let C := RoundedFrozenCatalog.prepare J pn pm reach live fallback
  have h := sewing J data.normal reach live hn hm nd C (1200*S) (Nat.mul_le_mul_left _ room)
    (RoundedFrozenCatalog.prepare_work J pn pm reach live fallback)
  have edges : G.nE≤BridgeMassOrder.score G c := by
    have cnt : ∑j,c j = G.nE := by simp [data.one]
    unfold BridgeMassOrder.score;omega
  have ratePaid := rate_bound size top
  change (read hn hm base data nd reach live).ops≤310000*(1+G.nE)*rate (1200*S) at h
  have units : 1+G.nE≤BridgeMassOrder.score G c+1 := by omega
  exact h.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ units) ratePaid).trans_eq (by unfold coefficient;ring))

end Multiflow.DoubleClique.Island.RoundedFrozenPhysical
