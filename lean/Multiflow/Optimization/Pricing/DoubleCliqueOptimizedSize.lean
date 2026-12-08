import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadCuts
import Multiflow.Algorithm.PathRecovery.DoubleCliqueEraseRoute
import Multiflow.Existence.Splitting.DoubleCliqueFourValent
import Mathlib.Logic.Equiv.Fin.Basic

/-! Pairing arrivals and departures in the degree reduction of Lemma B.4. All lane loads in one
generator are expressed as positive numerators over its common denominator.
The same greedy routine packs fragments into shared lanes and matches arrivals to
departures at each ordinary site. Each row names its two physical ports.

The sparse network retains all old vertex slots and bare ports, including
isolated ordinary vertices and the unused bare slots for terminal incidences.
Its raw degree need not be four. The final size theorem counts even the two
padding-loop IDs per vertex. Applying the existing four-valent padding theorem
also requires the unpadded ordinary degrees to belong to {0,2,4}.

The count starts with the compressed unit edges and a conserved table of class
loads. Contraction sends every feasible child stock back to the old graph.
Routing an entire specified class optimum forward, constructing the full-chain
shortcuts from a raw input, and the recursive arithmetic bound are separate
obligations. -/

namespace Multiflow.DoubleClique.SparseTurns

structure Lot (α : Type u) where
  port : α
  units : Nat
  pos : 0 < units

structure Turn (α : Type u) (β : Type v) where
  arrival : α
  departure : β
  units : Nat
  pos : 0 < units

def mass (test : α → Bool) (xs : List (Lot α)) : Nat :=
  (xs.map fun x => if test x.port then x.units else 0).sum

def received (test : α → Bool) (xs : List (Turn α β)) : Nat :=
  (xs.map fun x => if test x.arrival then x.units else 0).sum

def sent (test : β → Bool) (xs : List (Turn α β)) : Nat :=
  (xs.map fun x => if test x.departure then x.units else 0).sum

/-- Counts comparisons and subtractions on load numerators. List operations
and the cost of grouping incidences into site/class buckets are separate. -/
structure Plan (arr : List (Lot α)) (dep : List (Lot β)) where
  turns : List (Turn α β)
  arithOps : Nat
  receives : ∀ t, received t turns = mass t arr
  sends : ∀ t, sent t turns = mass t dep
  size : turns.length ≤ arr.length + dep.length
  cost : arithOps ≤ 3 * turns.length

private def buildAux (fuel : Nat) : (arr : List (Lot α)) → (dep : List (Lot β)) →
    arr.length + dep.length ≤ fuel →
    mass (fun _ => true) arr = mass (fun _ => true) dep → Plan arr dep := by
  induction fuel with
  | zero =>
    intro arr dep enough bal
    cases arr <;> cases dep <;> simp_all
    exact ⟨[], 0, fun _ => rfl, fun _ => rfl, by simp, by simp⟩
  | succ fuel prev =>
    intro arr dep enough bal
    cases arr with
    | nil =>
      cases dep with
      | nil => exact ⟨[], 0, fun _ => rfl, fun _ => rfl, by simp, by simp⟩
      | cons d ds => have p := d.pos; simp [mass] at bal; omega
    | cons a as =>
      cases dep with
      | nil => have p := a.pos; simp [mass] at bal; omega
      | cons d ds =>
        simp only [mass, List.map_cons, List.sum_cons, ↓reduceIte] at bal
        simp only [List.length_cons] at enough
        if small : a.units < d.units then
          let rest : Lot _ := ⟨d.port, d.units - a.units, by omega⟩
          let tail := prev as (rest :: ds) (by simp; omega)
            (by simpa [mass, rest] using (show
                (as.map fun x => x.units).sum = d.units - a.units + (ds.map fun x => x.units).sum by omega))
          let row : Turn _ _ := ⟨a.port, d.port, a.units, a.pos⟩
          refine ⟨row :: tail.turns, 2 + tail.arithOps, ?_, ?_, ?_, ?_⟩
          · intro t
            simpa [received, mass, row] using
              congrArg ((if t a.port then a.units else 0) + ·) (tail.receives t)
          · intro t
            have h := tail.sends t
            by_cases b : t d.port <;> simp [sent, mass, row, rest, b] at h ⊢ <;> omega
          · have h := tail.size
            simp only [List.length_cons] at h ⊢
            omega
          · have h := tail.cost
            simp only [List.length_cons]
            omega
        else if large : d.units < a.units then
          let rest : Lot _ := ⟨a.port, a.units - d.units, by omega⟩
          let tail := prev (rest :: as) ds (by simp; omega)
            (by simpa [mass, rest] using (show
                a.units - d.units + (as.map fun x => x.units).sum = (ds.map fun x => x.units).sum by omega))
          let row : Turn _ _ := ⟨a.port, d.port, d.units, d.pos⟩
          refine ⟨row :: tail.turns, 3 + tail.arithOps, ?_, ?_, ?_, ?_⟩
          · intro t
            have h := tail.receives t
            by_cases b : t a.port <;> simp [received, mass, row, rest, b] at h ⊢ <;> omega
          · intro t
            simpa [sent, mass, row] using
              congrArg ((if t d.port then d.units else 0) + ·) (tail.sends t)
          · have h := tail.size
            simp only [List.length_cons] at h ⊢
            omega
          · have h := tail.cost
            simp only [List.length_cons]
            omega
        else
          have eq : a.units = d.units := by omega
          let tail := prev as ds (by omega) (by simpa [mass] using
            (show (as.map fun x => x.units).sum = (ds.map fun x => x.units).sum by omega))
          let row : Turn _ _ := ⟨a.port, d.port, a.units, a.pos⟩
          refine ⟨row :: tail.turns, 2 + tail.arithOps, ?_, ?_, ?_, ?_⟩
          · intro t
            simpa [received, mass, row] using
              congrArg ((if t a.port then a.units else 0) + ·) (tail.receives t)
          · intro t
            simpa [sent, mass, row, eq] using
              congrArg ((if t d.port then d.units else 0) + ·) (tail.sends t)
          · have h := tail.size
            simp only [List.length_cons]
            omega
          · have h := tail.cost
            simp only [List.length_cons]
            omega

def build (arr : List (Lot α)) (dep : List (Lot β))
    (balance : mass (fun _ => true) arr = mass (fun _ => true) dep) : Plan arr dep :=
  buildAux (arr.length + dep.length) arr dep (Nat.le_refl _) balance

/-- A use of one directed lane by one class. The keys include the site and
class, so a local matching never mixes different rewards. -/
structure LaneUse (κ : Type u) (π : Type v) where
  fromKey : κ
  toKey : κ
  fromPort : π
  toPort : π
  units : Nat
  pos : 0 < units

variable [DecidableEq κ]

def arrivals (xs : List (LaneUse κ π)) (k : κ) : List (Lot π) :=
  (xs.filter fun x => decide (x.toKey = k)).map fun x => ⟨x.toPort, x.units, x.pos⟩

def departures (xs : List (LaneUse κ π)) (k : κ) : List (Lot π) :=
  (xs.filter fun x => decide (x.fromKey = k)).map fun x => ⟨x.fromPort, x.units, x.pos⟩

omit [DecidableEq κ] in
private theorem sum_add (ks : List κ) (f g : κ → Nat) :
    (ks.map (fun k => f k + g k)).sum = (ks.map f).sum + (ks.map g).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem partition_size (ks : List κ) (nd : ks.Nodup) (xs : List σ) (key : σ → κ) :
    (ks.map fun k => (xs.filter (fun x => decide (key x = k))).length).sum ≤ xs.length := by
  induction xs with
  | nil => simp [List.map_const']
  | cons x xs ih =>
    have indicator (ls : List κ) (unique : ls.Nodup) :
        (ls.map fun k => if key x = k then 1 else 0).sum = (if key x ∈ ls then 1 else 0) := by
      induction ls with
      | nil => simp
      | cons j js jh =>
        obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp unique
        by_cases eq : key x = j
        · have absent : key x ∉ js := eq ▸ fresh
          simp only [List.map_cons, List.sum_cons, jh nd', if_neg absent]
          simp [eq]
        · simp [eq, jh nd']
    have expand (k : κ) :
        (((x :: xs).filter fun a => decide (key a = k)).length) =
          (if key x = k then 1 else 0) + (xs.filter fun a => decide (key a = k)).length := by
      by_cases eq : key x = k <;> simp [eq, Nat.add_comm]
    simp only [expand]
    rw [sum_add, indicator ks nd]
    split <;> simp only [List.length_cons] <;> omega

/-- At terminal keys no pairing is needed, so the caller may select just the
ordinary keys. Each lane use occurs in at most two of the resulting lists. -/
theorem incidence_size (xs : List (LaneUse κ π)) (keys : List κ) (nd : keys.Nodup) :
    (keys.map fun k => (arrivals xs k).length + (departures xs k).length).sum ≤ 2 * xs.length := by
  rw [sum_add]
  simp only [arrivals, departures, List.length_map]
  have a := partition_size keys nd xs LaneUse.toKey
  have b := partition_size keys nd xs LaneUse.fromKey
  omega

/-- `ordinary` lists the keys at which conservation holds. It can omit all
terminal keys, including any at which a class has a source or a sink. -/
def atSite (xs : List (LaneUse κ π)) (k : κ)
    (balanced : mass (fun _ => true) (arrivals xs k) = mass (fun _ => true) (departures xs k)) :=
  build (arrivals xs k) (departures xs k) balanced

def reports (xs : List (LaneUse κ π)) (ordinary : List κ)
    (conserve : ∀ k ∈ ordinary,
      mass (fun _ => true) (arrivals xs k) = mass (fun _ => true) (departures xs k)) :=
  ordinary.attach.map fun k =>
    let plan := atSite xs k.val (conserve k.val k.property)
    (k.val, plan.turns, plan.arithOps)

/-- The actual positive rows, including the port labels, across every ordinary
site/class. This bounds the number of crossings that need to be built. -/
theorem reports_size (xs : List (LaneUse κ π)) (ordinary : List κ) (nd : ordinary.Nodup)
    (conserve : ∀ k ∈ ordinary,
      mass (fun _ => true) (arrivals xs k) = mass (fun _ => true) (departures xs k)) :
    ((reports xs ordinary conserve).map fun r => r.2.1.length).sum ≤ 2 * xs.length ∧
    ((reports xs ordinary conserve).map fun r => r.2.2).sum ≤ 6 * xs.length := by
  let T := fun (k : {k // k ∈ ordinary}) => atSite xs k.val (conserve k.val k.property)
  have each (ks : List {k // k ∈ ordinary}) :
      (ks.map fun k => (T k).turns.length).sum ≤
        (ks.map fun k => (arrivals xs k.val).length + (departures xs k.val).length).sum ∧
      (ks.map fun k => (T k).arithOps).sum ≤ 3*(ks.map fun k => (T k).turns.length).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have s := (T k).size
      have c := (T k).cost
      simp only [List.map_cons, List.sum_cons]
      constructor <;> omega
  have h := each ordinary.attach
  have p := incidence_size xs ordinary nd
  rw [List.attach_map_val (l := ordinary) (f := fun k => (arrivals xs k).length + (departures xs k).length)] at h
  simp only [reports, List.map_map]
  change (ordinary.attach.map fun k => (T k).turns.length).sum ≤ 2 * xs.length ∧
    (ordinary.attach.map fun k => (T k).arithOps).sum ≤ 6 * xs.length
  omega

private theorem supported {xs : List σ} {input : List (Lot α)} (label : σ → α) (weight : σ → Nat)
    (law : ∀ t : α → Bool, (xs.map fun r => if t (label r) then weight r else 0).sum = mass t input)
    {r : σ} (seen : r ∈ xs) (pos : 0 < weight r) : ∃ q ∈ input, q.port = label r := by
  classical
  by_contra! absent
  let t := fun a => decide (a = label r)
  have zero : mass t input = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    simp [t, absent q hq]
  have h : weight r ∈ xs.map (fun x => if t (label x) then weight x else 0) :=
    List.mem_map.mpr ⟨r,seen,by simp [t]⟩
  have le := List.le_sum_of_mem h
  rw [law,zero] at le
  omega

/-- Every positive turn in the executable output uses physical ports actually
present in its two input lists. -/
theorem Plan.ports {as : List (Lot α)} {ds : List (Lot β)} (P : Plan as ds)
    {r : Turn α β} (seen : r ∈ P.turns) :
    (∃ a ∈ as, a.port = r.arrival) ∧ (∃ d ∈ ds, d.port = r.departure) :=
  ⟨supported Turn.arrival Turn.units P.receives seen r.pos,
   supported Turn.departure Turn.units P.sends seen r.pos⟩

/-- Shared lanes on one physical edge. Their capacities and the remainders
of the directed classes use the same denominator. Labels may include the
physical edge, so parallel edges remain distinguishable. -/
structure SharedEdge (χ : Type u) (ι : Type v) where
  fragments : List (Lot χ)
  lanes : List (Lot ι)
  fits : mass (fun _ => true) fragments ≤ mass (fun _ => true) lanes

namespace SharedEdge

variable (e : SharedEdge χ ι)

private def tagged : List (Lot (Option χ)) :=
  e.fragments.map fun a => ⟨some a.port, a.units, a.pos⟩

/-- A dummy class occupies unused capacity. Discard its records after packing. -/
private def filled : List (Lot (Option χ)) :=
  let slack := mass (fun _ => true) e.lanes - mass (fun _ => true) e.fragments
  if pos : 0 < slack then ⟨none, slack, pos⟩ :: e.tagged else e.tagged

private theorem filled_balance : mass (fun _ => true) e.filled = mass (fun _ => true) e.lanes := by
  have tag : mass (fun _ => true) e.tagged = mass (fun _ => true) e.fragments := by
    simp [tagged, mass, List.map_map, Function.comp_def]
  have fits := e.fits
  unfold filled
  dsimp only
  split
  · change (mass (fun _ => true) e.lanes - mass (fun _ => true) e.fragments) +
      mass (fun _ => true) e.tagged = _
    omega
  · omega

def packing := build e.filled e.lanes e.filled_balance

/-- Each emitted use has a genuine class and a physical lane. Its ends are
derived from those two labels, including the direction of the class load. -/
def uses (locations : χ → ι → (κ × π) × (κ × π)) : List (LaneUse κ π) :=
  e.packing.turns.filterMap fun r => r.arrival.map fun ch =>
    let (src, dst) := locations ch r.departure
    ⟨src.1, dst.1, src.2, dst.2, r.units, r.pos⟩

omit [DecidableEq κ] in
theorem uses_length (locations : χ → ι → (κ × π) × (κ × π)) :
    (e.uses locations).length ≤ e.fragments.length + 1 + e.lanes.length := by
  have raw := e.packing.size
  have pad : e.filled.length ≤ e.fragments.length + 1 := by
    unfold filled
    dsimp only
    split <;> simp [tagged]
  unfold uses
  exact Nat.le_trans (List.length_filterMap_le ..) (Nat.le_trans raw (Nat.add_le_add_right pad _))

/-- Packing sends every real class numerator onto lanes, including when the
last lane is only partly used. The dummy class contributes zero for this test. -/
theorem class_mass (t : χ → Bool) :
    received (fun o => o.elim false t) e.packing.turns = mass t e.fragments := by
  rw [e.packing.receives]
  unfold filled
  dsimp only
  split <;> simp [mass, tagged, List.map_map, Function.comp_def]

end SharedEdge

/-- Physical records for the sparse turn construction. A full shortcut
supplies one use, independent of the length of its expansion list. -/
def packedUses (edges : List (SharedEdge χ ι))
    (locations : χ → ι → (κ × π) × (κ × π)) (shortcuts : List (LaneUse κ π)) :=
  edges.flatMap (fun e => e.uses locations) ++ shortcuts

omit [DecidableEq κ] in
theorem packed_size (edges : List (SharedEdge χ ι)) (locations : χ → ι → (κ × π) × (κ × π))
    (shortcuts : List (LaneUse κ π)) (classes : Nat)
    (few : ∀ e ∈ edges, e.fragments.length ≤ 2*classes ∧ e.lanes.length ≤ 2*classes+1) :
    (packedUses edges locations shortcuts).length ≤ (4*classes+2)*edges.length + shortcuts.length := by
  have bound : (edges.flatMap (fun e => e.uses locations)).length ≤ (4*classes+2)*edges.length := by
    induction edges with
    | nil => simp
    | cons e es ih =>
      have h := e.uses_length locations
      obtain ⟨f,l⟩ := few e (.head _)
      have tail := ih (fun x hx => few x (.tail _ hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  simpa [packedUses] using Nat.add_le_add_right bound shortcuts.length

/-- Combine the actual packing and matching. For `m` original edges, `k`
classes and `h` tail paths there are at most `(12k+4)m+2h` positive turn
records once full chains have been compressed. The three size premises are
exactly the remainder, shared-lane and shortcut counts before this step. -/
theorem generator_turns (edges : List (SharedEdge χ ι)) (locations : χ → ι → (κ × π) × (κ × π))
    (shortcuts : List (LaneUse κ π)) (k h : Nat)
    (few : ∀ e ∈ edges, e.fragments.length ≤ 2*k ∧ e.lanes.length ≤ 2*k+1)
    (chains : shortcuts.length ≤ 2*k*edges.length+h)
    (ordinary : List κ) (nd : ordinary.Nodup)
    (conserve : ∀ key ∈ ordinary,
      mass (fun _ => true) (arrivals (packedUses edges locations shortcuts) key) =
      mass (fun _ => true) (departures (packedUses edges locations shortcuts) key)) :
    ((reports _ ordinary conserve).map fun r => r.2.1.length).sum ≤ (12*k+4)*edges.length + 2*h := by
  have work := (reports_size _ ordinary nd conserve).1
  have packed := packed_size edges locations shortcuts k few
  simp only [Nat.add_mul, Nat.mul_assoc] at work packed chains ⊢
  omega

namespace SwitchGraph

variable {n m : Nat} (G : Network n m)

/-- Two distinct ports per physical edge, including self-loops. -/
abbrev Port := Fin (2*G.nE)
abbrev Row := Turn (Port G) (Port G)

def port (e : Fin G.nE) (last : Bool) : Port G :=
  ⟨2*e.val + (if last then 1 else 0), by split <;> omega⟩

def owner (p : Port G) : Fin G.nV :=
  let e : Fin G.nE := ⟨p.val/2, by omega⟩
  if p.val%2 = 0 then (G.edge e).1 else (G.edge e).2

private def terminal (v : Fin G.nV) : Bool := decide (∃ t, G.terminal t = v)

variable (rows : List (Row G))

/-- Each turn gets one four-port crossing; the two occurrences of a repeated
port are retained as separate wire incidences. -/
private def contacts : List (Port G × Fin rows.length) :=
  (List.finRange rows.length).flatMap fun i =>
    [((rows.get i).arrival, i), ((rows.get i).departure, i)]

abbrev Vertex := (Fin G.nV ⊕ Port G) ⊕ Fin rows.length

private def number : Vertex G rows ≃ Fin ((G.nV+2*G.nE)+rows.length) :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)

private def wire (p : Port G) : List (Vertex G rows) :=
  ((contacts G rows).filter (fun c => decide (c.1 = p))).map (fun c => .inr c.2)

private def base (p : Port G) : Vertex G rows := .inl (.inr p)

private def entrance (p : Port G) : Vertex G rows :=
  if terminal G (owner G p) then .inl (.inl (owner G p)) else base G rows p

private def segments (start : α) : List α → List (α × α)
  | [] => []
  | y :: ys => (start, y) :: segments y ys

private theorem segments_length (start : α) (ys : List α) :
    (segments start ys).length = ys.length := by
  induction ys generalizing start with
  | nil => rfl
  | cons y ys ih => simp [segments, ih]

private def lastPort (p : Port G) := (wire G rows p).getLastD (base G rows p)

private def pairs : List α → List (α × α)
  | x :: y :: xs => (x,y) :: pairs xs
  | _ => []

private theorem pairs_size : (xs : List α) → 2*(pairs xs).length ≤ xs.length
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | x :: y :: xs => by
    have h := pairs_size xs
    simp only [pairs, List.length_cons]
    omega

private def sitePorts (v : Fin G.nV) : List (Port G) :=
  (List.finRange (2*G.nE)).filter (fun p => decide (owner G p = v))

private def closeSite (v : Fin G.nV) : List (Vertex G rows × Vertex G rows) :=
  if terminal G v then [] else pairs ((sitePorts G v).map (lastPort G rows))

private def internalEdges : List (Vertex G rows × Vertex G rows) :=
  ((List.finRange (2*G.nE)).flatMap fun p => segments (base G rows p) (wire G rows p)) ++
    ((List.finRange G.nV).flatMap (closeSite G rows))

/-- First keep all reduced physical edge IDs; then append exactly the wire
segments and the closing pairs. Vertex numbering retains every true terminal.
Isolated old ordinary vertices and bare terminal ports contribute to the size. -/
def network : Network n m where
  nV := (G.nV+2*G.nE)+rows.length
  nE := G.nE + (internalEdges G rows).length
  edge := fun e =>
    let (u,v) := if small : e.val < G.nE then
        let orig : Fin G.nE := ⟨e.val,small⟩
        (entrance G rows (port G orig false), entrance G rows (port G orig true))
      else (internalEdges G rows).get ⟨e.val-G.nE,by omega⟩
    (number G rows u, number G rows v)
  terminal := fun t => number G rows (.inl (.inl (G.terminal t)))
  terminal_injective := fun _ _ same => G.terminal_injective
    (Sum.inl.inj (Sum.inl.inj ((number G rows).injective same)))

private theorem contacts_size : (contacts G rows).length = 2*rows.length := by
  simp [contacts, List.length_flatMap, List.map_const', Nat.mul_comm]

private theorem internal_size : (internalEdges G rows).length ≤ 2*rows.length + G.nE := by
  let ps := List.finRange (2*G.nE)
  let vs := List.finRange G.nV
  have wireCount := partition_size ps (List.nodup_finRange _) (contacts G rows) Prod.fst
  rw [contacts_size] at wireCount
  have siteCount := partition_size vs (List.nodup_finRange _) ps (owner G)
  have cls (ks : List (Fin G.nV)) :
      2*(ks.map fun v => (closeSite G rows v).length).sum ≤
        (ks.map fun v => (sitePorts G v).length).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have h : 2*(closeSite G rows k).length ≤ (sitePorts G k).length := by
        unfold closeSite
        split
        · simp
        · simpa using pairs_size ((sitePorts G k).map (lastPort G rows))
      simp only [List.map_cons, List.sum_cons]
      omega
  have q := cls vs
  change _ ≤ ps.length at siteCount
  change (vs.map fun v => (sitePorts G v).length).sum ≤ ps.length at siteCount
  have num : ps.length = 2*G.nE := List.length_finRange
  change (ps.flatMap _ ++ vs.flatMap _).length ≤ _
  simp only [List.length_append, List.length_flatMap, segments_length, wire, List.length_map]
  omega

/-- Explicit size of the constructed physical multigraph, with parallel edges,
closing loops, terminal slots and all unused old slots included. -/
theorem physical_size :
    (network G rows).nV + (network G rows).nE ≤ G.nV + 4*G.nE + 3*rows.length := by
  have h := internal_size G rows
  change (G.nV+2*G.nE)+rows.length + (G.nE+_) ≤ _
  omega

/-- Every prescribed turn must join two ports at the same old site. -/
def Local : Prop := ∀ i : Fin rows.length,
  owner G (rows.get i).arrival = owner G (rows.get i).departure

/-- With correctly labeled ends of the input lanes, all computed rows join
ports at their common site. No assumption on the output ordering is needed. -/
theorem reports_local (xs : List (LaneUse κ (Port G))) (site : κ → Fin G.nV)
    (located : ∀ a ∈ xs, owner G a.toPort = site a.toKey ∧ owner G a.fromPort = site a.fromKey)
    (ordinary : List κ) (balance : ∀ k ∈ ordinary,
      mass (fun _ => true) (arrivals xs k) = mass (fun _ => true) (departures xs k)) :
    Local G ((reports xs ordinary balance).flatMap fun r => r.2.1) := by
  intro i
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp (List.get_mem _ i)
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  have ports := (atSite xs k.val (balance _ k.property)).ports mem
  obtain ⟨a,ha,eqA⟩ := ports.1
  obtain ⟨d,hd,eqD⟩ := ports.2
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
  obtain ⟨inx,keyx⟩ := List.mem_filter.mp hx
  obtain ⟨iny,keyy⟩ := List.mem_filter.mp hy
  have left := (located x inx).1
  have right := (located y iny).2
  have locx : x.toKey = k.val := of_decide_eq_true keyx
  have locy : y.fromKey = k.val := of_decide_eq_true keyy
  rw [locx] at left
  rw [locy] at right
  exact (congrArg (owner G) eqA).symm.trans (left.trans (right.symm.trans (congrArg (owner G) eqD)))

private def home : Vertex G rows → Fin G.nV
  | .inl (.inl v) => v
  | .inl (.inr p) => owner G p
  | .inr i => owner G (rows.get i).arrival

private theorem along_wire (locality : Local G rows) (p : Port G)
    {v : Vertex G rows} (hv : v ∈ wire G rows p) : home G rows v = owner G p := by
  obtain ⟨⟨q,i⟩, inFilter, rfl⟩ := List.mem_map.mp hv
  obtain ⟨mem, same⟩ := List.mem_filter.mp inFilter
  have eq : q = p := of_decide_eq_true same
  subst q
  obtain ⟨j, _, hit⟩ := List.mem_flatMap.mp mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact locality _

private theorem segment_home {a : α} {xs : List α} {f : α → β} {v : β}
    (first : f a = v) (tail : ∀ b ∈ xs, f b = v) :
    ∀ z ∈ segments a xs, f z.1 = f z.2 := by
  induction xs generalizing a with
  | nil => simp [segments]
  | cons b bs ih =>
    intro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first.trans (tail _ (.head _)).symm
    · exact ih (tail _ (.head _)) (fun w hw => tail w (.tail _ hw)) z mem

private theorem pair_home {f : α → β} {v : β} : (xs : List α) → (∀ b ∈ xs, f b = v) →
    ∀ z ∈ pairs xs, f z.1 = f z.2
  | [], _, _, h => by simp [pairs] at h
  | [_], _, _, h => by simp [pairs] at h
  | a :: b :: xs, all, z, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (all _ (.head _)).trans (all _ (.tail _ (.head _))).symm
    · exact pair_home xs (fun w hw => all w (.tail _ (.tail _ hw))) _ mem

private theorem internal_home (locality : Local G rows) (z)
    (mem : z ∈ internalEdges G rows) : home G rows z.1 = home G rows z.2 := by
  rcases List.mem_append.mp mem with onWire | closing
  · obtain ⟨p, _, he⟩ := List.mem_flatMap.mp onWire
    exact segment_home (f := home G rows) (v := owner G p) rfl
      (fun _ h => along_wire G rows locality p h) z he
  · obtain ⟨v, _, he⟩ := List.mem_flatMap.mp closing
    unfold closeSite at he
    split at he
    · simp at he
    · apply pair_home (v := v) _ _ z he
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      have owns := of_decide_eq_true (List.mem_filter.mp hp).2
      have last := List.getLastD_mem_cons (l := wire G rows p) (a := base G rows p)
      rcases List.mem_cons.mp last with bare | hit
      · change home G rows ((wire G rows p).getLastD (base G rows p)) = _
        rw [bare]
        exact owns
      · exact (along_wire G rows locality p hit).trans owns

/-- Contract bare ports and crossings to their original physical vertices. -/
def contract (w : Fin (network G rows).nV) : Fin G.nV :=
  home G rows ((number G rows).symm w)

@[simp] theorem contract_terminal (t : Terminal n m) :
    contract G rows ((network G rows).terminal t) = G.terminal t := by
  change home G rows ((number G rows).symm (number G rows _)) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem home_entrance (p : Port G) :
    home G rows (entrance G rows p) = owner G p := by unfold entrance; split <;> rfl

private theorem owner_port (e : Fin G.nE) (last : Bool) :
    owner G (port G e last) = if last then (G.edge e).2 else (G.edge e).1 := by
  cases last <;> simp [owner, port, Nat.mul_comm]
  congr 2
  apply Fin.ext
  simp only
  omega

/-- Old edge IDs retain the actual ordered endpoints under contraction. -/
theorem contract_external (e : Fin (network G rows).nE) (old : e.val < G.nE) :
    (contract G rows ((network G rows).edge e).1, contract G rows ((network G rows).edge e).2)
      = G.edge ⟨e.val,old⟩ := by
  simp [contract, network, old, home_entrance, owner_port]

/-- All added edges project to a single vertex, including parity edges and
closing loops. This holds for every choice of ordering of the turn data. -/
theorem contract_internal (locality : Local G rows) (e : Fin (network G rows).nE)
    (added : G.nE ≤ e.val) :
    contract G rows ((network G rows).edge e).1 = contract G rows ((network G rows).edge e).2 := by
  have no : ¬e.val < G.nE := by omega
  simpa [contract, network, no] using internal_home G rows locality
    ((internalEdges G rows).get ⟨e.val-G.nE,by have := e.isLt; change _ < G.nE + _ at this; omega⟩)
    (List.get_mem ..)

/-- Each segment has exactly one supplying port. Closing pairs are left
unassigned; they carry no part of the prescribed class flow. -/
private def tagged : List (Option (Port G) × (Vertex G rows × Vertex G rows)) :=
  ((List.finRange (2*G.nE)).flatMap fun p =>
    (segments (base G rows p) (wire G rows p)).map (fun z => (some p,z))) ++
  (((List.finRange G.nV).flatMap (closeSite G rows)).map fun z => (none,z))

private theorem tagged_edges : (tagged G rows).map Prod.snd = internalEdges G rows := by
  simp [tagged, internalEdges, List.map_flatMap, List.map_map, Function.comp_def]

/-- A physical segment ID is assigned to one wire even when its endpoints
are shared by another segment, as may happen with two consecutive turns. -/
def segmentOwner (e : Fin (network G rows).nE) : Option (Port G) :=
  if h : G.nE ≤ e.val then
    let j : Fin (tagged G rows).length := ⟨e.val-G.nE,by
      have total := e.isLt
      change _ < G.nE + (internalEdges G rows).length at total
      rw [← tagged_edges, List.length_map] at total
      omega⟩
    ((tagged G rows).get j).1
  else none

private theorem segment_id (p : Port G) (z)
    (member : z ∈ segments (base G rows p) (wire G rows p)) :
    ∃ e : Fin (network G rows).nE, segmentOwner G rows e = some p ∧
      (network G rows).edge e = (number G rows z.1,number G rows z.2) := by
  have entry : (some p,z) ∈ tagged G rows := List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨p,List.mem_finRange _,List.mem_map.mpr ⟨z,member,rfl⟩⟩)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp entry
  have len : (tagged G rows).length = (internalEdges G rows).length := by
    simpa using congrArg List.length (tagged_edges G rows)
  let e : Fin (network G rows).nE := ⟨G.nE+i.val,by
    change _ < G.nE + (internalEdges G rows).length
    omega⟩
  have h : G.nE ≤ e.val := Nat.le_add_right _ _
  have old : ¬e.val < G.nE := by omega
  have sub : e.val-G.nE = i.val := by simp [e]
  refine ⟨e,?_,?_⟩
  · unfold segmentOwner
    simp only [dif_pos h, sub]
    exact congrArg Prod.fst hi
  · have mem : (internalEdges G rows).get ⟨i.val,by omega⟩ = z := by
      have hmap := congrArg (fun l => l[i.val]?) (tagged_edges G rows)
      simp [List.getElem?_eq_getElem (by omega : i.val < (internalEdges G rows).length),
        List.getElem?_eq_getElem i.isLt] at hmap
      exact hmap.symm.trans (congrArg Prod.snd hi)
    change (internalEdges G rows)[i.val] = z at mem
    simp [network,old,sub,mem]

open Multiflow.DegreeFour (Reach)

private theorem visit_reach (p : Port G) (v : Vertex G rows) (hit : v ∈ wire G rows p) :
    Reach (network G rows).edge (fun e => segmentOwner G rows e = some p)
      (number G rows (base G rows p)) (number G rows v) := by
  have walk (a : Vertex G rows) (vs : List (Vertex G rows))
      (valid : ∀ z ∈ segments a vs, z ∈ segments (base G rows p) (wire G rows p))
      (mem : v ∈ vs) : Reach (network G rows).edge (fun e => segmentOwner G rows e = some p)
        (number G rows a) (number G rows v) := by
    induction vs generalizing a with
    | nil => simp at mem
    | cons b bs ih =>
      obtain ⟨e, own, edge⟩ := segment_id G rows p (a,b) (valid _ (.head _))
      have step := Reach.edge (edge := (network G rows).edge)
        (allowed := fun e => segmentOwner G rows e = some p) e own
      rw [edge] at step
      rcases List.mem_cons.mp mem with rfl | rest
      · exact step
      · exact step.trans (ih b (fun z hz => valid z (.tail _ hz)) rest)

  exact walk _ _ (fun _ h => h) hit

/-- The actual two incident wires reach their specified crossing, using only
their own physical segment IDs. This gives each local turn in a known stock a
path, without using parity edges or edges of unrelated wires. -/
theorem turn_reach (i : Fin rows.length) :
    let a := (rows.get i).arrival
    let b := (rows.get i).departure
    Reach (network G rows).edge
      (fun e => segmentOwner G rows e = some a ∨ segmentOwner G rows e = some b)
      (number G rows (base G rows a)) (number G rows (base G rows b)) := by
  have both (p : Port G) (occurs : p = (rows.get i).arrival ∨ p = (rows.get i).departure) :
      (.inr i : Vertex G rows) ∈ wire G rows p := by
    apply List.mem_map.mpr
    refine ⟨(p,i),List.mem_filter.mpr ⟨?_,by simp⟩,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange _,?_⟩
    rcases occurs with rfl | rfl <;> simp
  have l := visit_reach G rows _ _ (both _ (.inl rfl))
  have r := visit_reach G rows _ _ (both _ (.inr rfl))
  exact (l.mono fun _ h => Or.inl h).trans (r.symm.mono fun _ h => Or.inr h)

/-- External IDs are unchanged, even when the old graph has parallel edges. -/
def external (e : Fin G.nE) : Fin (network G rows).nE :=
  ⟨e.val,Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right _ _)⟩

private def readSteps (xs : List (Fin (network G rows).nE × Fin (network G rows).nV)) :
    List (Fin G.nE × Fin G.nV) :=
  xs.filterMap fun z => if h : z.1.val < G.nE then some (⟨z.1.val,h⟩,contract G rows z.2) else none

private theorem read_walk (locality : Local G rows) {u v} {xs}
    (walk : (network G rows).WalksTo u xs v) :
    G.WalksTo (contract G rows u) (readSteps G rows xs) (contract G rows v) := by
  induction xs generalizing u with
  | nil => exact congrArg (contract G rows) walk
  | cons z xs ih =>
    obtain ⟨e,w⟩ := z
    obtain ⟨joins, rest⟩ := walk
    have tail := ih rest
    by_cases old : e.val < G.nE
    · have hit := (contract_external G rows e old).symm
      have step : G.Joins ⟨e.val,old⟩ (contract G rows u) (contract G rows w) := by
        rcases joins with j | j
        · exact Or.inl (by simpa only [j] using hit)
        · exact Or.inr (by simpa only [j] using hit)
      simpa [readSteps, old, Network.WalksTo] using And.intro step tail
    · have none := contract_internal G rows locality e (by omega)
      have eq : contract G rows u = contract G rows w := by
        rcases joins with j | j
        · simpa only [j] using none
        · simpa only [j] using none.symm
      simpa [readSteps,old,eq] using tail

private theorem read_edges (xs : List (Fin (network G rows).nE × Fin (network G rows).nV)) :
    ((readSteps G rows xs).map fun z => external G rows z.1).Sublist (xs.map Prod.fst) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons z xs ih =>
    by_cases h : z.1.val < G.nE
    · simpa [readSteps,h,external] using ih.cons₂ z.1
    · simpa [readSteps,h] using ih.cons z.1

open Island
open private eraseSteps from Multiflow.Algorithm.PathRecovery.DoubleCliqueEraseRoute
open private charge total_charge from Multiflow.Existence.Splitting.DoubleCliqueFourValentTransport
open private total total_mono load_packetStock value_packetStock from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock

/-- The executable projection reads original edge IDs, erases cycles, and cuts
at any transit terminal. Every retained edge is charged at most once. -/
def readPacket (locality : Local G rows) (q : Route (network G rows)) :
    {rs : List (Route G) // dist q.src q.dst ≤ packetReward rs ∧
      ∀ e, packetHits rs e ≤ if q.uses (external G rows e) then 1 else 0} := by
  let xs := readSteps G rows q.steps
  have walk : G.WalksTo (G.terminal q.src) xs (G.terminal q.dst) := by
    simpa only [contract_terminal] using read_walk G rows locality q.walksTo
  let simple := eraseSteps xs walk
  let packet := Sewing.cutRoutes q.src q.dst simple.val simple.property.1 simple.property.2.1
  have sub := (simple.property.2.2.map (fun z => external G rows z.1)).trans (read_edges G rows q.steps)
  refine ⟨packet.val,packet.property.2,?_⟩
  intro e
  change ((packet.val.flatMap Route.steps).map Prod.fst).count e ≤ _
  rw [packet.property.1]
  by_cases h : e ∈ simple.val.map Prod.fst
  · obtain ⟨z,mem,eq⟩ := List.mem_map.mp h
    have used : external G rows e ∈ q.steps.map Prod.fst :=
      sub.subset (List.mem_map.mpr ⟨z,mem,congrArg (external G rows) eq⟩)
    have once := List.nodup_iff_count_le_one.mp (edges_nodup _ simple.property.1 simple.property.2.1) e
    simpa only [Route.uses, List.contains_iff_mem.mpr used, if_true] using once
  · simp [List.count_eq_zero_of_not_mem h]

/-- Any feasible unit-graph output projects to the old unit graph at at least
its former reward, on exactly the supplied denominator grid. -/
theorem project_stock (locality : Local G rows) (F : Stock (network G rows))
    (fits : Feasible _ (fun _ => 1) F) :
    let old := packetStock F (fun q => (readPacket G rows locality q).val)
    Feasible G (fun _ => 1) old ∧ value F ≤ value old ∧ ∀ k, OnGrid k F → OnGrid k old := by
  let packet := fun q => (readPacket G rows locality q).val
  refine ⟨⟨?_,?_⟩,?_, fun k => packetStock_grid F packet⟩
  · intro w hw
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    exact fits.1 z hz
  · intro e
    apply (load_packetStock F packet fits.1 e).trans
    apply (total_mono F fits.1 _ (fun p => (charge p (some (external G rows e)) : ℝ)) ?_).trans
    · rw [total_charge]
      exact fits.2 _
    · intro z _ _
      apply Nat.cast_le.mpr
      exact (readPacket G rows locality z.1).property.2 e
  · rw [value_packetStock]
    apply total_mono F fits.1 (fun q => (dist q.src q.dst : ℝ)) _
    intro z _ _
    exact_mod_cast (readPacket G rows locality z.1).property.1

/-- Size of the actual network reached from the computed class packings,
shortcut uses and site matchings, before padding or recursive solving. -/
theorem generator_size
    (edges : List (SharedEdge χ ι)) (locations : χ → ι → (κ × Port G) × (κ × Port G))
    (shortcuts : List (LaneUse κ (Port G))) (k h : Nat)
    (few : ∀ e ∈ edges, e.fragments.length ≤ 2*k ∧ e.lanes.length ≤ 2*k+1)
    (chains : shortcuts.length ≤ 2*k*edges.length+h)
    (reduced : G.nE ≤ (4*k+1)*edges.length+h)
    (ordinary : List κ) (nd : ordinary.Nodup)
    (conserve : ∀ key ∈ ordinary,
      mass (fun _ => true) (arrivals (packedUses edges locations shortcuts) key) =
      mass (fun _ => true) (departures (packedUses edges locations shortcuts) key)) :
    let turns := (reports _ ordinary conserve).flatMap fun r => r.2.1
    let child := network G turns
    child.nV + child.nE ≤ G.nV + (52*k+16)*edges.length + 10*h := by
  let turns := (reports _ ordinary conserve).flatMap fun r => r.2.1
  have a := physical_size G turns
  have b : turns.length ≤ (12*k+4)*edges.length+2*h := by
    simpa [turns, List.length_flatMap] using
      generator_turns edges locations shortcuts k h few chains ordinary nd conserve
  change (network G turns).nV + (network G turns).nE ≤ _
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at b reduced ⊢
  omega

/-- The degree-zero and degree-two sites can use the existing padding graph.
Count its two reserved edge IDs per vertex even if their capacities are zero. -/
theorem padded_size :
    (FourValent.Pad.graph (network G rows)).nV + (FourValent.Pad.graph (network G rows)).nE ≤
      3*G.nV + 8*G.nE + 5*rows.length := by
  let H := network G rows
  have pad : (FourValent.Pad.graph H).nV + (FourValent.Pad.graph H).nE =
      H.nV + (H.nE + H.nV*2) := by simp [FourValent.Pad.graph, FourValent.Pad.Edge]
  rw [pad]
  have bound := internal_size G rows
  change _ + (G.nE + (internalEdges G rows).length + ((G.nV+2*G.nE)+rows.length)*2) ≤ _
  change (G.nV+2*G.nE)+rows.length + _ ≤ _
  omega

end SwitchGraph

end Multiflow.DoubleClique.SparseTurns
