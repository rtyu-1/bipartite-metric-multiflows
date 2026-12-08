import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalSolve
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget

/-! Sum the costs of the unit two-pole solvers that the computed frozen
catalog actually ran. Each island keeps two copies of every original edge.
The number of independently solved islands is at most the original vertex count. -/
namespace Multiflow.DoubleClique.Island.Frozen.PhysicalBlock

open CutParity GeneratorAssembly
open private localReport from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalSolve
open private fee_mono from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget
variable {n m : Nat} {B : Instance n m} {fallback : Terminal n m} {U : Component B.G B.c}

def compactScope (G : Network n m) := 1200*(1+G.nV+G.nE)

def scope (G : Network n m) := 128*compactScope G

theorem degree_eight (normal : UnitFour B.G B.c) (P : PhysicalBlock B U fallback) :
    LocalReports.DegreeEight P.graph P.caps := by
  intro v hv
  obtain ⟨z,rfl⟩ := (vertexNumber B.G U.val P.p P.q).surjective v
  cases z with
  | inl u =>
    have old : Ordinary B.G u.val := by
      apply zeroComponent_ordinary B.G B.c (u:=U.minVertex)
      rw [U.minVertex_spec.2]
      exact u.property
    change degree (localNetwork B.G U.val P.label) (localCap B.G B.c U.val P.label) _ ≤ 8
    rw [doubled_local_degree,normal.2 u.val old]
  | inr t => exact (hv t rfl).elim

theorem slots_le (hn : 2≤n) (hm : 2≤m) (P : PhysicalBlock B U fallback) :
    LocalReports.slots P.graph ≤ scope B.G := by
  have parts : n+m≤B.G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective B.G.terminal B.G.terminal_injective
  have size : U.val.card≤B.G.nV := (Finset.card_le_univ U.val).trans_eq (Fintype.card_fin _)
  have locals : P.p+P.q≤n+m := by rcases P with ⟨p,q,k,l,a⟩; cases k <;> dsimp <;> omega
  have vertices : P.graph.nV = U.val.card+(P.p+P.q) := by
    simp [graph,localNetwork,LocalVertex,Terminal]
  have edges : P.graph.nE = 2*B.G.nE := by simp [graph,localNetwork,mul_comm]
  unfold LocalReports.slots scope compactScope
  rw [vertices,edges]
  omega

private abbrev fee (s : Nat) := PersistentCost.query s*ForkPhaseSchedule.multiplier s

private def compactSlots (P : PhysicalBlock B U fallback) :=
  300*(1+U.val.card+(CompactEdges.graph P.graph P.caps).nE)

private theorem slots_fit (hn : 2≤n) (hm : 2≤m) (P : PhysicalBlock B U fallback) :
    compactSlots P ≤ compactScope B.G ∧ 1+P.graph.nV+P.graph.nE ≤ compactScope B.G := by
  have old := UnitCopyRead.edge_count_le P.graph P.caps P.unit
  have live : (CompactEdges.graph P.graph P.caps).nE≤P.graph.nE := by simpa using old
  have size : U.val.card≤B.G.nV := (Finset.card_le_univ U.val).trans_eq (Fintype.card_fin _)
  have roots : n+m≤B.G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective B.G.terminal B.G.terminal_injective
  have parts : P.p+P.q≤n+m := by rcases P with ⟨p,q,k,l,a⟩; cases k <;> dsimp <;> omega
  have vertices : P.graph.nV = U.val.card+(P.p+P.q) := by simp [graph,localNetwork,LocalVertex,Terminal]
  have edges : P.graph.nE = 2*B.G.nE := by simp [graph,localNetwork,mul_comm]
  unfold compactSlots compactScope
  omega

private theorem report_cost (normal : UnitFour B.G B.c) (hn : 2≤n) (hm : 2≤m)
    (P : PhysicalBlock B U fallback)
    (owned : (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → LocalReports.HasOwner P.graph P.caps) :
    (localReport (by omega) (by omega) P owned).ops ≤ 128*compactSlots P*fee (compactScope B.G) := by
  have fits := slots_fit hn hm P
  rcases P with ⟨p,q,k,l,active⟩
  cases k with
  | center h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.center h,l,active⟩
    have roots : n+m≤B.G.nV := by
      simpa [Terminal] using Fintype.card_le_of_injective B.G.terminal B.G.terminal_injective
    have banks : n+m≤compactScope B.G := by unfold compactScope;omega
    exact CompactEdges.center_work (G:=P.graph) (by omega : 0<n) (by omega : 0<m) P.caps P.unit P.innerEuler
      (P.center_saturates (pinned_minmax B.G (by omega) (by omega)) rfl) (owned h)
      (degree_eight normal P) (compactSlots P) _ (by unfold compactSlots;omega) fits.1 banks fits.2
  | midpoint a d h =>
    let P : PhysicalBlock B U fallback := ⟨_,_,.midpoint a d h,l,active⟩
    have vertices : (CompactEdges.graph P.graph P.caps).nV = U.val.card+4 := by
      change P.graph.nV=U.val.card+4
      simp [P,graph,localNetwork,LocalVertex,Terminal]
    have bound : LocalReports.slots (CompactEdges.graph P.graph P.caps)≤compactSlots P := by
      change 1+9*((CompactEdges.graph P.graph P.caps).nV+2+2+2)+264*(CompactEdges.graph P.graph P.caps).nE≤_
      rw [vertices]
      unfold compactSlots
      omega
    exact CompactEdges.midpoint_work P.graph P.caps P.unit P.innerEuler (degree_eight normal P)
      (compactSlots P) _ bound fits.1 fits.2

private theorem indexed_cost (normal : UnitFour B.G B.c) (hn : 2≤n) (hm : 2≤m)
    (P : PhysicalBlock B U fallback)
    (owned : (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → LocalReports.HasOwner P.graph P.caps) :
    (indexedReport (by omega) (by omega) P owned).1.ops ≤ 128*compactSlots P*fee (compactScope B.G) := by
  rw [(indexedReport_spec (by omega) (by omega) P owned).1]
  exact report_cost normal hn hm P owned

set_option maxHeartbeats 1600000 in
/-- Each catalog edge slot is used in at most four child tables. Summing
the measured pairings, active-terminal preparation, and original-ID readback
therefore takes only O(N^(7/2) log⁴ N) on one frozen graph. -/
theorem measured_compactLocalOps (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c) :
    let s := compactScope B.G
    (measured B normal connected nonempty hn hm nd).localOps ≤
      128*s*(PersistentCost.query s*ForkPhaseSchedule.multiplier s) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let fallback : Terminal n m := .inl ⟨0,pn⟩
  let C := prepareIncident B pn pm connected nonempty fallback
  let sz (i : Fin C.index.ids.length) := compactSlots (C.get (C.index.equiv i))
  have total := CompactEdges.catalog_size C sz 300 300 300 (fun i => by unfold sz compactSlots; omega)
  have budget : ∑ i,sz i ≤ compactScope B.G := by unfold compactScope;omega
  let S := compactScope B.G
  simp only [measured,collectWithSetup,Vector.getElem_ofFn,Fin.eta]
  calc
    _ ≤ ∑ i : Fin C.index.ids.length, 128*sz i*fee S :=
      Finset.sum_le_sum fun _ _ => indexed_cost normal hn hm _ _
    _ ≤ _ := by
      rw [←Finset.sum_mul,←Finset.mul_sum]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ budget)

theorem measured_localOps (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c) :
    let s := scope B.G
    (measured B normal connected nonempty hn hm nd).localOps ≤
      B.G.nV*((2+3*s)*(PersistentCost.query s*ForkPhaseSchedule.multiplier s)) := by
  have roots : n+m≤B.G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective B.G.terminal B.G.terminal_injective
  have big : compactScope B.G≤scope B.G := by unfold scope; omega
  have base := measured_compactLocalOps B normal connected nonempty hn hm nd
  apply base.trans
  calc
    _ ≤ (2+3*scope B.G)*fee (scope B.G) := Nat.mul_le_mul (by unfold scope;omega) (fee_mono big)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

/-- Together the materialized edge prices, site queries and all selected
two-pole runs require O(N^(9/2) log⁴ N) scalar operations on a frozen cut. -/
theorem measured_scalarOps (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c) :
    let s := scope B.G
    let out := measured B normal connected nonempty hn hm nd
    out.edgeOps+out.siteOps+out.localOps ≤
      8*s^2*(PersistentCost.query s*ForkPhaseSchedule.multiplier s) := by
  let s := scope B.G
  let q := PersistentCost.query s*ForkPhaseSchedule.multiplier s
  let out := measured B normal connected nonempty hn hm nd
  let fallback : Terminal n m := .inl ⟨0,by omega⟩
  have prep := prepareIncident_work B (by omega) (by omega) connected nonempty fallback
  have edge : out.edgeOps ≤ B.G.nE*PositiveSweepWork.allowance (1+B.G.nV+B.G.nE) := prep.1
  have site : out.siteOps ≤ 4*B.G.nE*(PositiveSweepWork.allowance (2+B.G.nV+B.G.nE)+1) := prep.2
  have localCost := measured_localOps B normal connected nonempty hn hm nd
  change out.localOps ≤ B.G.nV*((2+3*s)*q) at localCost
  have roots : n+m≤B.G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective B.G.terminal B.G.terminal_injective
  have bound : 2+B.G.nV+B.G.nE≤s := by dsimp [s,scope,compactScope];omega
  have sPos : 1≤s := by omega
  have queryPos : 1≤q := by
    change 0<q
    have positiveSize : 0<s := sPos
    unfold q PersistentCost.query ForkPhaseSchedule.multiplier
    positivity
  have price (a) (h : a≤s) : PositiveSweepWork.allowance a ≤ q := by
    calc
      PositiveSweepWork.allowance a = PersistentCost.query a*ForkPhaseSchedule.multiplier a := by
        unfold PositiveSweepWork.allowance PersistentCost.query ForkPhaseSchedule.multiplier
        ring
      _ ≤ q := fee_mono h
  have budgetEdge : out.edgeOps ≤ s^2*q := edge.trans
    (Nat.mul_le_mul (by have := Nat.le_mul_of_pos_right s sPos; nlinarith : B.G.nE≤s^2)
      (price _ (by omega)))
  have budgetSite : out.siteOps ≤ 2*s^2*q := by
    calc
      out.siteOps ≤ 4*B.G.nE*(PositiveSweepWork.allowance (2+B.G.nV+B.G.nE)+1) := site
      _ ≤ s*(2*q) := Nat.mul_le_mul (by dsimp [s,scope,compactScope];omega) (by have := price _ bound;omega)
      _ ≤ s^2*(2*q) := Nat.mul_le_mul_right _ (by have := Nat.le_mul_of_pos_right s sPos;nlinarith)
      _ = _ := by ring
  have budgetLocal : out.localOps ≤ 5*s^2*q := by
    calc
      out.localOps ≤ B.G.nV*((2+3*s)*q) := localCost
      _ ≤ s*((5*s)*q) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  change out.edgeOps+out.siteOps+out.localOps ≤ 8*s^2*q
  nlinarith

/-- The complete measured frozen report includes edge/site pricing, active
child preparation and readback, final seam-port probes and the raw parser.
Its physical arithmetic budget is O(N^(7/2) log⁴ N). -/
theorem measured_work (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c) :
    let s := compactScope B.G
    let out := measured B normal connected nonempty hn hm nd
    out.edgeOps+out.siteOps+out.localOps+out.portProbes+out.parseOps ≤
      220*s*(PersistentCost.query s*ForkPhaseSchedule.multiplier s) := by
  let s := compactScope B.G
  let q := fee s
  let out := measured B normal connected nonempty hn hm nd
  let fallback : Terminal n m := .inl ⟨0,by omega⟩
  have prep := prepareIncident_work B (by omega) (by omega) connected nonempty fallback
  have edge : out.edgeOps≤B.G.nE*PositiveSweepWork.allowance (1+B.G.nV+B.G.nE) := prep.1
  have site : out.siteOps≤4*B.G.nE*(PositiveSweepWork.allowance (2+B.G.nV+B.G.nE)+1) := prep.2
  have localCost := measured_compactLocalOps B normal connected nonempty hn hm nd
  change out.localOps ≤ 128*s*q at localCost
  have small : 2+B.G.nV+B.G.nE≤s := by dsimp [s,compactScope];omega
  have sp : 0<s := by omega
  have sq : s^2≤q := by
    have pos : 0<ForkPhaseSchedule.multiplier s := by unfold ForkPhaseSchedule.multiplier;positivity
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ pos)
  have rate : s≤q := by
    have mul := Nat.le_mul_of_pos_right s sp
    exact (by nlinarith : s≤s^2).trans sq
  have price (a) (h : a≤s) : PositiveSweepWork.allowance a≤q := by
    calc
      PositiveSweepWork.allowance a = fee a := by
        unfold PositiveSweepWork.allowance fee PersistentCost.query ForkPhaseSchedule.multiplier
        ring
      _ ≤ _ := fee_mono h
  have ed : out.edgeOps≤s*q := edge.trans (Nat.mul_le_mul (by omega) (price _ (by omega)))
  have st : out.siteOps≤2*s*q := by
    have room : 4*B.G.nE≤s := by dsimp [s,compactScope];omega
    have lift := site.trans (Nat.mul_le_mul room (by have := price _ small;omega : PositiveSweepWork.allowance (2+B.G.nV+B.G.nE)+1≤2*q))
    exact lift.trans_eq (by ring)
  have port : out.portProbes≤16*s*q := by
    have a := out.readerBound.1.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega : B.G.nE≤s) 2))
    rw [pow_two,←Nat.mul_assoc] at a
    exact a.trans (Nat.mul_le_mul_left _ rate)
  have parser : out.parseOps≤73*s*q := by
    have a := out.readerBound.2.trans (Nat.mul_le_mul_left 73 (Nat.pow_le_pow_left small 3))
    calc
      _ ≤ 73*s^3 := a
      _ = 73*s*(s^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ sq
  change out.edgeOps+out.siteOps+out.localOps+out.portProbes+out.parseOps ≤ 220*s*q
  nlinarith only [ed,st,localCost,port,parser]

set_option maxHeartbeats 1600000 in
/-- An isolated terminal may occur in many different child graphs. It does
not multiply the scalar cost per child: every nonempty ordinary component
and every retained live edge is charged to a physical incidence. -/
theorem measured_localOps_shared (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c)
    (S : Nat) (ambient : compactScope B.G≤S) :
    (measured B normal connected nonempty hn hm nd).localOps ≤
      307200*B.G.nE*(PersistentCost.query S*ForkPhaseSchedule.multiplier S) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let fallback : Terminal n m := .inl ⟨0,pn⟩
  let C := prepareIncident B pn pm connected nonempty fallback
  let sz (i : Fin C.index.ids.length) := compactSlots (C.get (C.index.equiv i))
  have total := CompactEdges.catalog_size_edges C normal sz 300 300 300
    (fun i => by unfold sz compactSlots;omega)
  have budget : ∑ i,sz i≤2400*B.G.nE := by omega
  simp only [measured,collectWithSetup,Vector.getElem_ofFn,Fin.eta]
  calc
    _ ≤ ∑ i : Fin C.index.ids.length, 128*sz i*fee (compactScope B.G) :=
      Finset.sum_le_sum fun _ _ => indexed_cost normal hn hm _ _
    _ ≤ 128*(2400*B.G.nE)*fee S := by
      rw [←Finset.sum_mul,←Finset.mul_sum]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ budget) (fee_mono ambient)
    _ = _ := by ring

/-- All charged work of one frozen child at the parent's scalar rate.
The single added unit covers initialization on an empty local table. -/
theorem measured_indexed_work_shared (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c)
    (S : Nat) (ambient : compactScope B.G≤S) :
    let out := measured B normal connected nonempty hn hm nd
    out.edgeOps+out.siteOps+out.localOps+out.portProbes+out.parseOps+out.walkOps+out.fragmentOps+out.setupOps+out.indexOps ≤
      310000*(1+B.G.nE)*(PersistentCost.query S*ForkPhaseSchedule.multiplier S) := by
  let q := fee S
  let E := B.G.nE
  let V := B.G.nV
  let out := measured B normal connected nonempty hn hm nd
  let fallback : Terminal n m := .inl ⟨0,by omega⟩
  have prep := prepareIncident_work B (by omega) (by omega) connected nonempty fallback
  have edge : out.edgeOps≤E*PositiveSweepWork.allowance (1+V+E) := prep.1
  have site : out.siteOps≤4*E*(PositiveSweepWork.allowance (2+V+E)+1) := prep.2
  have loc := measured_localOps_shared B normal connected nonempty hn hm nd S ambient
  change out.localOps≤307200*E*q at loc
  have room : 1200*(1+V+E)≤S := ambient
  have sp : 0<S := by omega
  have sq : S^2≤q := by
    have pos : 0<ForkPhaseSchedule.multiplier S := by unfold ForkPhaseSchedule.multiplier;positivity
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ pos)
  have rate : S≤q := by
    have m := Nat.le_mul_of_pos_right S sp
    exact (by nlinarith : S≤S^2).trans sq
  have price (a) (h : a≤S) : PositiveSweepWork.allowance a≤q := by
    calc
      PositiveSweepWork.allowance a = fee a := by
        unfold PositiveSweepWork.allowance fee PersistentCost.query ForkPhaseSchedule.multiplier
        ring
      _ ≤ _ := fee_mono h
  have ed := edge.trans (Nat.mul_le_mul_left E (price _ (by omega)))
  have st : out.siteOps≤8*E*q := by
    have a := site.trans (Nat.mul_le_mul_left _ (by have := price (2+V+E) (by omega);omega :
      PositiveSweepWork.allowance (2+V+E)+1≤2*q))
    exact a.trans_eq (by ring)
  have ports : out.portProbes≤16*E*q := by
    have a : out.portProbes≤16*(E*E) := by simpa only [pow_two] using out.readerBound.1
    rw [←Nat.mul_assoc] at a
    exact a.trans (Nat.mul_le_mul_left _ (by omega))
  have ps : (V+1)^2≤q := (Nat.pow_le_pow_left (by omega : V+1≤S) 2).trans sq
  have parsed : out.parseOps≤q+72*E*q := by
    have a : out.parseOps≤V+4*E*(18*(V+1)^2) := out.parseBound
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
  have walk : out.walkOps≤q+128*E*q := by
    have a : out.walkOps≤n+m+4*E*WalkTrace.endLimit B.G (2*E) (4*E) := out.walkBound
    have b := a.trans (Nat.add_le_add (by omega : n+m≤q) (Nat.mul_le_mul_left (4*E) per))
    exact b.trans_eq (by ring)
  have fragment : out.fragmentOps≤84*E*q := by
    have raw : out.fragmentOps≤84*E := out.fragmentBound
    exact raw.trans (Nat.le_mul_of_pos_right _ (by omega : 0<q))
  have setup : out.setupOps≤128*E*q := by
    have raw : out.setupOps≤128*E*(1+V+E)^2 := out.setupBound
    exact raw.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : 1+V+E≤S) 2).trans sq))
  have index : out.indexOps≤64*q := by
    have raw : out.indexOps≤64*(1+V+E)^2 := out.indexBound
    exact raw.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : 1+V+E≤S) 2).trans sq))
  change out.edgeOps+out.siteOps+out.localOps+out.portProbes+out.parseOps+out.walkOps+out.fragmentOps+out.setupOps+out.indexOps≤310000*(1+E)*q
  nlinarith only [ed,st,loc,ports,parsed,walk,fragment,setup,index]

theorem measured_all_work_shared (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c)
    (S : Nat) (ambient : compactScope B.G≤S) :
    let out := measured B normal connected nonempty hn hm nd
    out.edgeOps+out.siteOps+out.localOps+out.portProbes+out.parseOps+out.walkOps+out.fragmentOps+out.setupOps ≤
      310000*(1+B.G.nE)*(PersistentCost.query S*ForkPhaseSchedule.multiplier S) := by
  exact (Nat.le_add_right _ _).trans (measured_indexed_work_shared B normal connected nonempty hn hm nd S ambient)

theorem measured_work_shared (B : Instance n m) (normal : UnitFour B.G B.c) (connected : Connected B)
    (nonempty : B.cut≠[]) (hn : 2≤n) (hm : 2≤m) (nd : NoSleeves.NoDirect B.c)
    (S : Nat) (ambient : compactScope B.G≤S) :
    let out := measured B normal connected nonempty hn hm nd
    out.edgeOps+out.siteOps+out.localOps+out.portProbes+out.parseOps+out.walkOps ≤
      310000*(1+B.G.nE)*(PersistentCost.query S*ForkPhaseSchedule.multiplier S) := by
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
    (measured_all_work_shared B normal connected nonempty hn hm nd S ambient))

end Multiflow.DoubleClique.Island.Frozen.PhysicalBlock
