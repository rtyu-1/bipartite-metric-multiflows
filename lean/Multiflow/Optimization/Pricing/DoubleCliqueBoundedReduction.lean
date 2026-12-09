import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorCore
import Multiflow.Existence.Splitting.DoubleCliqueFourValent
import Multiflow.Complexity.Arithmetic.DoubleCliqueUnitCopyRead
import Multiflow.Model.TerminalMetrics.DoubleCliquePadRead
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueSwitchReadRoute
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringRead

/-! Turn a unit-four solver into the bounded-capacity callback. The child
has one edge per positive capacity unit, incidence switches at ordinary
vertices and padding loops. Each child path returns one original path
with the same terminal pair and multiplicity. -/
namespace Multiflow.DoubleClique.BoundedReduction
open GeneratorAssembly GeneratorCore FourValent Island
open private charge total_charge from Multiflow.Existence.Splitting.DoubleCliqueFourValentTransport
open private total total_mono load_packetStock value_packetStock from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
variable {n m k : ℕ} {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ}

/-- Decode a stock on the k-grid into the physical path-count interface. -/
noncomputable def readGrid (k : ℕ) (F : Stock G) : Counts G :=
  F.map fun z => (z.1,⌊(k : ℝ)*z.2⌋₊)

theorem readGrid_spec (hk : 0 < k) (F : Stock G) (h : OnGrid k F) :
    interpret k (readGrid k F) = F := by
  simp only [readGrid,interpret,List.map_map]
  conv_rhs => rw [← List.map_id F]
  apply List.map_congr_left
  intro z hz
  obtain ⟨a,eq⟩ := h z hz
  refine Prod.ext rfl ?_
  change (⌊(k : ℝ)*z.2⌋₊ : ℝ)/(k : ℝ) = z.2
  rw [eq,Nat.floor_natCast,div_eq_iff (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)]
  linarith

/-- The packet interface also works for general wirings with several
vertices above a terminal. The concrete normalization below needs only one route. -/
def packet (D : Wiring G H c d) : Route H → List (Route G) := D.readPacket

/-- Once physical route packets are given this map uses natural numbers only. -/
def copyCounts (P : Route H → List (Route G)) (rows : Counts H) : Counts G :=
  rows.flatMap fun z => (P z.1).map fun p => (p,z.2)

theorem interpret_copyCounts (P : Route H → List (Route G)) (rows : Counts H) :
    interpret k (copyCounts P rows) = packetStock (interpret k rows) P := by
  induction rows with
  | nil => rfl
  | cons z rs ih => simpa [copyCounts,interpret,packetStock,List.map_map,Function.comp_def] using ih

private theorem packet_opt (D : Wiring G H c d) (F : Stock H) (opt : Optimal H d F) :
    Optimal G c (packetStock F (packet D)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hz
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    exact opt.1.1 a ha
  · intro e
    apply (load_packetStock F (packet D) opt.1.1 e).trans
    apply (total_mono F opt.1.1 _ (fun q => (charge q (some (D.external e)) : ℝ)) ?_).trans
    · rw [total_charge]
      simpa [D.external_cap] using opt.1.2 (D.external e)
    · intro z _ _
      have h : packetHits (packet D z.1) e ≤ charge z.1 (some (D.external e)) := D.readPacket_hits z.1 e
      exact Nat.cast_le.mpr h
  · intro J feas
    obtain ⟨J',hJ',up,_⟩ := D.lift_stock J feas
    apply up.trans ((opt.2 J' hJ').trans ?_)
    rw [value_packetStock]
    apply total_mono F opt.1.1 (fun q => (dist q.src q.dst : ℝ)) _
    intro z _ _
    exact_mod_cast D.readPacket_reward z.1

theorem wiring_opt (D : Wiring G H c d) (rows : Counts H) (opt : Optimal H d (interpret k rows)) :
    Optimal G c (interpret k (copyCounts (packet D) rows)) := by
  rw [interpret_copyCounts]
  exact packet_opt D _ opt

abbrev UnitSolver (n m k : ℕ) :=
  (U : Network n m) → (b : Fin U.nE → ℕ) → UnitFour U b →
    {rows : Counts U // Optimal U b (interpret k rows)}

/-- Instantiate the actual local normalization even on inputs with zero edges,
positive loops and repeated physical edges. -/
abbrev unitGraph (c : Fin G.nE → ℕ) := UnitCopyRead.graph G c

abbrev switchGraph (c : Fin G.nE → ℕ) (euler : InnerEuler G c) :=
  FourValent.graph (unitGraph c) (UnitCopyRead.innerEuler G c euler)

abbrev child (c : Fin G.nE → ℕ) (euler : InnerEuler G c) := Pad.graph (switchGraph c euler)
abbrev capacity (c : Fin G.nE → ℕ) (euler : InnerEuler G c) := Pad.cap (switchGraph c euler)

theorem child_normal (euler : InnerEuler G c) : UnitFour (child c euler) (capacity c euler) :=
  Pad.normal _ (ordinary_degree_cases (unitGraph c) (UnitCopyRead.innerEuler G c euler))

abbrev mergeCopies (rows : Counts (unitGraph c)) : Counts G := UnitCopyRead.mergeCopies G c rows

theorem interpret_mergeCopies (rows : Counts (unitGraph c)) :
    interpret k (mergeCopies rows) =
      (interpret k rows).map (fun z => (UnitCopyRead.project G c z.1,z.2)) := by
  simp only [mergeCopies,UnitCopyRead.mergeCopies_eq,interpret,List.map_map,Function.comp_def]

/-- Read one simple path across the three layers. Only contraction at
switches can remove a closed excursion; no stage splits a path. -/
def projectRoute (euler : InnerEuler G c) : Route (child c euler) → Route G :=
  let U := unitGraph c
  let he := UnitCopyRead.innerEuler G c euler
  let S := switchGraph c euler
  let read := (wiring U he).readSingle (switchDecoder U he) (switch_terminal_fibers U he)
  fun p => UnitCopyRead.project G c (read (PadRead.route S p))

def project (euler : InnerEuler G c) (rows : Counts (child c euler)) : Counts G :=
  let U := unitGraph c
  let he := UnitCopyRead.innerEuler G c euler
  mergeCopies ((wiring U he).readCounts (switchDecoder U he) (switch_terminal_fibers U he)
    (PadRead.counts (switchGraph c euler) rows))

theorem project_eq_map (euler : InnerEuler G c) (rows : Counts (child c euler)) :
    project euler rows = rows.map (fun z => (projectRoute euler z.1,z.2)) := by
  simp only [project,mergeCopies,UnitCopyRead.mergeCopies_eq,Wiring.readCounts,
    PadRead.counts,List.map_map,Function.comp_def,projectRoute]

theorem project_opt (euler : InnerEuler G c) (rows : Counts (child c euler))
    (opt : Optimal (child c euler) (capacity c euler) (interpret k rows)) :
    Optimal G c (interpret k (project euler rows)) :=
  UnitCopyRead.merge_opt G c _ ((wiring _ _).readCounts_opt _ _ _ (PadRead.optimal _ _ opt))

/-- The upper bounds in BoundedSolver are unnecessary for correctness. They
are the condition under which the caller pays for a bounded expansion. -/
def ofUnitSolver (solve : UnitSolver n m k) : BoundedSolver G k :=
  fun c euler _ _ =>
    let answer := solve (child c euler) (capacity c euler) (child_normal euler)
    ⟨project euler answer.val,project_opt euler answer.val answer.property⟩

/-- A proof returning a unit-four grid stock can be used through the same
interface. Only this adapter reads real-valued weights. -/
noncomputable def ofUnitGrid (hk : 0 < k) (solve : ∀ (U : Network n m) (b : Fin U.nE → ℕ),
    UnitFour U b → GridOpt U b k) : BoundedSolver G k :=
  ofUnitSolver fun U b norm =>
    let ans := solve U b norm
    ⟨readGrid k ans.choose, (readGrid_spec hk _ ans.choose_spec.2).symm ▸ ans.choose_spec.1⟩

end Multiflow.DoubleClique.BoundedReduction
