import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds

/-! The rounded positive-edge selector probes whole sets of edge slots.
If its chosen edge is in the core, the two corner checks may issue zero,
one or two further price calls. On a failed mark only that slot is erased. -/
namespace Multiflow.DoubleClique.SelectorPriceVisits

open Multiflow.AlgorithmArithmeticSparse
open Island Island.EdgePriceQuery Island.PositiveEdgeStep Island.PersistentForkLoop
open Island.RoundedPositiveCalls Island.FrozenEdgeArchive OptimizedPricing GeneratorRootBits RecursiveInputRegisters
open private ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private testAt from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
open private colors from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveTagSelector
open private output from Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase
open private scanWork from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork

variable {n m : ℕ}

inductive Event (o : Output n m) where
  | batch (remaining : Finset (Fin o.graph.nE))
  | mark
  | corner (edge : Fin o.graph.nE) (red : Bool → Fin n) (blue : Bool → Fin m) (flag : Bool)

abbrev Query (n m : ℕ) := (H : Network n m) × (Fin H.nE → ℕ)

def Event.query {o : Output n m} : Event o → Option (Query n m)
  | .batch U => some ⟨o.graph,batchInput o U⟩
  | .mark => none
  | .corner e red blue flag => some ⟨tagNetwork (G:=o.graph) e red blue,cornerCapacity (G:=o.graph) o.capacity e flag⟩

def Event.charge {o : Output n m} (hn : 0<n) (hm : 0<m) : Event o → ℕ
  | .batch U => (labels (G:=o.graph) hn hm (batchInput o U)).ops +
      8*(o.graph.nE+1)^2+(3*(o.graph.nE+1)+4)
  | .mark => 3
  | .corner e red blue flag =>
    (RoundedScalar.report (G:=tagNetwork (G:=o.graph) e red blue) hn hm (cornerCapacity (G:=o.graph) o.capacity e flag)).ops+2

private def cornerEvent (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (f : Pinned o.graph) (flag : Bool) : List (Event o) :=
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  let names := tags hn hm u v
  if UnitEdgeDecision.allowed flag u v then
    [.corner e (fun b => (names b).1) (fun b => (names b).2) flag] else []

private theorem corner_charge (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (f : Pinned o.graph) (flag : Bool) :
    (testAt hn hm o e f (bill o.capacity f) flag).ops =
      ((cornerEvent hn hm o e f flag).map (Event.charge (by omega) (by omega))).sum := by
  unfold testAt cornerEvent attempt
  dsimp only
  split <;> simp_all [Event.charge]

private noncomputable def markEvents (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (f : Pinned o.graph) : List (Event o) := by
  classical
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  exact .mark :: (if CoreSite u ∧ CoreSite v ∧ siteDist u v≠0 then
    let first := cornerEvent hn hm o e f true
    if (testAt hn hm o e f (bill o.capacity f) true).value=true then first
    else first ++ cornerEvent hn hm o e f false
  else [])

private theorem color_charge (test : Bool → Work Bool) :
    (colors test).ops = (if (test true).value=true then (test true).ops
      else (test true).ops+(test false).ops) := by
  by_cases red : (test true).value=true <;> by_cases blue : (test false).value=true <;>
    simp [colors,red,blue]

private theorem mark_charge (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (ord : IsOrdinaryEdge o.graph e) (one : o.capacity e=1) (f : Pinned o.graph) :
    (marked hn hm o e ord one f).ops =
      ((markEvents hn hm o e f).map (Event.charge (by omega) (by omega))).sum := by
  classical
  by_cases fit : CoreSite (f.val (o.graph.edge e).1) ∧ CoreSite (f.val (o.graph.edge e).2) ∧
      siteDist (f.val (o.graph.edge e).1) (f.val (o.graph.edge e).2)≠0
  · by_cases first : (testAt hn hm o e f (bill o.capacity f) true).value=true
    · simp only [marked,markEvents,dif_pos fit,if_pos fit,List.map_cons,List.sum_cons,color_charge,
        if_pos first,corner_charge,Event.charge]
      omega
    · simp only [marked,markEvents,dif_pos fit,if_pos fit,List.map_cons,List.sum_cons,color_charge,
        if_neg first,List.map_append,List.sum_append,corner_charge,Event.charge]
      omega
  · simp only [marked,markEvents,dif_neg fit,if_neg fit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Event.charge,Nat.add_zero]

private theorem discover_charge (hn : 0<n) (hm : 0<m) (o : Output n m) (U : Finset (Fin o.graph.nE))
    (live : ∀ e∈U,0<o.capacity e) :
    (discover hn hm o U live).ops =
      (labels (G:=o.graph) hn hm (batchInput o U)).ops+8*(o.graph.nE+1)^2 := by
  unfold discover
  dsimp only
  split <;> rfl

private noncomputable def logAux (hn : 2≤n) (hm : 2≤m) (o : Output n m) :
    (fuel : ℕ) → (U : Finset (Fin o.graph.nE)) → U.card≤fuel →
      (∀ j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1) → List (Event o)
  | 0,_,_,_ => []
  | fuel+1,U,enough,elig => by
    classical
    have live (j) (h : j∈U) : 0<o.capacity j := (elig j h).2 ▸ Nat.zero_lt_one
    let found := discover (by omega : 0<n) (by omega : 0<m) o U live
    match found.value with
    | none => exact [.batch U]
    | some item =>
      let j := item.edge
      if core : CoreSite (item.pin.val (o.graph.edge j).1) ∧ CoreSite (item.pin.val (o.graph.edge j).2) then
        let eligible := elig j item.inside
        let checked := marked hn hm o j eligible.1 eligible.2 item.pin
        let calls := Event.batch U :: markEvents hn hm o j item.pin
        match checked.value with
        | some _ => exact calls
        | none =>
          have less := Finset.card_erase_add_one item.inside
          exact calls ++ logAux hn hm o fuel (U.erase j) (by dsimp [j]; omega)
            (fun e he => elig e (Finset.mem_erase.mp he).2)
      else exact [.batch U]

/-- The ordered log includes one batch before each attempted pair of colors
and resumes precisely when the exposed edge is retired. -/
noncomputable def visits (hn : 2≤n) (hm : 2≤m) (o : Output n m) (U : Finset (Fin o.graph.nE))
    (elig : ∀ j∈U, IsOrdinaryEdge o.graph j ∧ o.capacity j=1) :=
  logAux hn hm o U.card U le_rfl elig

private theorem aux_charge (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ e,o.capacity e≤1)
    (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) (fuel : ℕ) (U : Finset (Fin o.graph.nE))
    (enough : U.card≤fuel) (elig : ∀ j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1) :
    (selectAux hn hm o unit S room fuel U enough elig).ops =
      ((logAux hn hm o fuel U enough elig).map (Event.charge (by omega) (by omega))).sum := by
  classical
  induction fuel generalizing U with
  | zero =>
    have eq : U=∅ := Finset.card_eq_zero.mp (by omega)
    subst U
    rfl
  | succ fuel ih =>
    simp only [selectAux,logAux]
    split
    · rename_i found
      simp only [found,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        Event.charge,discover_charge]
    · rename_i item found
      simp only [found]
      split
      · rename_i core
        try simp only [dif_pos core,if_pos core]
        split
        · rename_i tag checked
          simp only [checked,List.map_cons,List.sum_cons,Event.charge,discover_charge,mark_charge]
          omega
        · rename_i checked
          have less := Finset.card_erase_add_one item.inside
          have tail := ih (U.erase item.edge) (by omega)
            (fun e he => elig e (Finset.mem_erase.mp he).2)
          simp only [checked,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
            Event.charge,discover_charge,mark_charge,tail]
          omega
      · rename_i core
        simp only [dif_neg core,if_neg core,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          Nat.add_zero,Event.charge,discover_charge]

theorem select_charge (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ e,o.capacity e≤1)
    (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) (U : Finset (Fin o.graph.nE))
    (elig : ∀ j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1) :
    (select hn hm o unit S room U elig).ops =
      ((visits hn hm o U elig).map (Event.charge (by omega) (by omega))).sum :=
  aux_charge hn hm o unit S room U.card U le_rfl elig

private def liveSlots (o : Output n m) (a : Archive o.graph o.capacity) :=
  let owners := SparseNewton.Prepared.ownerTable o.graph
  (ordinaryList o.graph owners.value).toFinset.filter fun e => o.capacity e=1 ∧ e.val∉a.ids

private theorem slots_eligible (o : Output n m) (a : Archive o.graph o.capacity) :
    ∀ e∈liveSlots o a, IsOrdinaryEdge o.graph e ∧ o.capacity e=1 := by
  intro e he
  simp only [liveSlots,Finset.mem_filter,List.mem_toFinset] at he
  exact ⟨(ordinaryList_spec e).mp he.1,he.2.1⟩

/-- The selector called by the warm driver starts with the exact ordinary,
live, unarchived edge slots of the submitted archive. -/
noncomputable def readVisits (hn : 2≤n) (hm : 2≤m) (o : Output n m) (a : Archive o.graph o.capacity) :=
  visits hn hm o (liveSlots o a) (slots_eligible o a)

theorem read_charge (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ e,o.capacity e≤1)
    (even : InnerEuler o.graph o.capacity) (a : Archive o.graph o.capacity)
    (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) :
    (RoundedPositiveCalls.read hn hm o unit even a S room).ops =
      ((readVisits hn hm o a).map (Event.charge (by omega) (by omega))).sum +
        ((SparseNewton.Prepared.ownerTable o.graph).ops+12*(o.graph.nE+1)^2) :=
  congrArg (fun spent => spent+((SparseNewton.Prepared.ownerTable o.graph).ops+12*(o.graph.nE+1)^2))
    (select_charge hn hm o unit S room (liveSlots o a) (slots_eligible o a))

/-- Every priced event in the selector on the actual fork-scan output
has the topology and capacity table of a bounded recursive query. -/
theorem after_fork {frame : RootCall} {J : Network frame.red frame.blue} {z : Fin J.nE→ℕ}
    (ceiling : ForkTagPotential.size J z ≤ 1+frame.graph.nV+11*frame.graph.nE) (unit : ∀ e,z e≤1)
    (base : ℕ) (vs : List (Fin J.nV)) :
    let pn : 0<frame.red := by have := frame.largeRed; omega
    let pm : 0<frame.blue := by have := frame.largeBlue; omega
    let scan := scanWork (RoundedWarmBatchGrid.forkPrice pn pm) base J z vs
    let o := output J z scan.value.calls
    ∀ (event : Event o) (q : Query frame.red frame.blue), event.query=some q → RootProbe frame q.1 q.2 := by
  dsimp only
  obtain ⟨batch,corner⟩ := after_warm_scan (x:=frame) (J:=J) (z:=z) ceiling unit base vs
  intro event q same
  cases event with
  | mark => cases same
  | batch U =>
    cases same
    exact batch U
  | corner e r b s =>
    cases same
    exact corner e r b s

/-- A complete run of the selector has its measured cost and its visited
Newton, initialization and scalar-readout registers on the same input. -/
def FromOriginal {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
    (W : ℕ) : Prop :=
  ∀ (root : RootCall),
    (root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
    ∀ {frame : RootCall}, FrameHistory root frame →
    ∀ (J : Network frame.red frame.blue) (z : Fin J.nE → ℕ),
      ForkTagPotential.size J z ≤ 1 + frame.graph.nV + 11*frame.graph.nE →
      ∀ (unit : ∀ e, z e ≤ 1) (base : ℕ) (vs : List (Fin J.nV)),
      let pn : 0<frame.red := by have := frame.largeRed; omega
      let pm : 0<frame.blue := by have := frame.largeBlue; omega
      let scan := scanWork (RoundedWarmBatchGrid.forkPrice pn pm) base J z vs
      let o := output J z scan.value.calls
      let ha : 2≤frame.red := by have := frame.largeRed; omega
      let hb : 2≤frame.blue := by have := frame.largeBlue; omega
      ∀ (even : InnerEuler o.graph o.capacity) (archive : Archive o.graph o.capacity)
        (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S),
        let events := readVisits ha hb o archive
        (RoundedPositiveCalls.read ha hb o unit even archive S room).ops =
          (events.map (Event.charge pn pm)).sum+
            ((SparseNewton.Prepared.ownerTable o.graph).ops+12*(o.graph.nE+1)^2) ∧
        ∃ w ≤ W, ∀ q ∈ events.filterMap Event.query,
          (∀ v : ℚ, NewtonRead q.1 q.2 v → v.num.natAbs.size≤w ∧ v.den.size≤w) ∧
          RecursiveScalarInput.SeedRegisters q.1 w ∧ ∃ a b, ScalarReadRegisters.Registers (G:=q.1) a b q.2 w

theorem of_stages {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {hn : 0<n} {hm : 0<m} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) : FromOriginal hn hm G c W := by
  intro root actual frame history J z ceiling unit base vs
  dsimp only
  intro even archive S room
  obtain ⟨w,le,reads⟩ := stages.recursion
  refine ⟨read_charge _ _ _ unit even archive S room,w,le,?_⟩
  intro q mem
  obtain ⟨event,_,picked⟩ := List.mem_filterMap.mp mem
  have classified := after_fork (frame:=frame) ceiling unit base vs event q picked
  exact reads root actual history classified

end Multiflow.DoubleClique.SelectorPriceVisits
