import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseStockNormalization
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueLaneCount

/-! Extract the directed class numerators, full bundles, and residual shared
slots directly from a generator's supplied rational path stock. -/
namespace Multiflow.DoubleClique.GeneratorChannels

open GeneratorAssembly RawPaths SparseTurns
open private addCells index cell get_addCells from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseStockNormalization
open private ports_injective from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseLaneFlow

variable {n m : ℕ} (G : Network n m)

abbrev Axis := LaneCount.Cell G (LaneClass.count n m)
abbrev Channel (n m : ℕ) := LaneCount.Channel (LaneClass.count n m)

def key (a : StockLanes.Record G) : Axis G := (a.edge,a.source.1,a.reverse)

private def slot : Axis G ≃ Fin (LaneClass.count n m * (G.nE*2)) :=
  (show Axis G ≃ _ from
    ⟨fun a => (a.2.1,a.1,a.2.2),fun u => (u.2.1,u.1,u.2.2),fun _ => rfl,fun _ => rfl⟩).trans (index G)

/-- Build the aggregation vector once; each returned cell reads one entry. -/
def numerator (ps : Counts G) : Axis G → ℕ :=
  let values := (addCells G (StockLanes.lanes G ps)).1
  fun a => values[(slot G a).val]

theorem numerator_eq (ps : Counts G) (a : Axis G) :
    numerator G ps a = ((StockLanes.lanes G ps).map fun u => if key G u = a then u.units else 0).sum := by
  unfold numerator
  rw [get_addCells]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  have eq : index G (cell G u) = slot G (key G u) := rfl
  simp only [eq,(slot G).injective.eq_iff]

theorem numerator_work {R : Type*} [Semiring R] (ps : Counts G) (q : Axis G → R) :
    (∑ i, q i * (numerator G ps i : R)) =
      ((StockLanes.lanes G ps).map fun a => q (key G a) * a.units).sum := by
  simp_rw [numerator_eq]
  generalize StockLanes.lanes G ps = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add,Finset.sum_add_distrib,ih]
    congr 1
    simp [Nat.cast_ite,mul_ite]

theorem edge_numerators (ps : Counts G) (e : Fin G.nE) :
    (∑ j : Channel n m, numerator G ps (e,j)) = loadUnits ps e := by
  let p := SparseTurns.SwitchGraph.port G e false
  have bill (xs : List (StockLanes.Record G)) :
      SparseTurns.SwitchGraph.laneMass G (SparseTurns.SwitchGraph.PhysicalLane.uses G xs) p =
        (xs.map fun a => (if (key G a).1=e then 1 else 0)*a.units).sum := by
    simp only [SparseTurns.SwitchGraph.laneMass,SparseTurns.SwitchGraph.PhysicalLane.uses,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases eq : a.edge=e <;> cases h : a.reverse <;>
      simp [p,SparseTurns.SwitchGraph.PhysicalLane.record,ports_injective,h,key,eq]
  have sums := numerator_work G ps (fun a => if a.1=e then (1:ℕ) else 0)
  simp only [Nat.cast_id] at sums
  rw [← bill,StockLanes.port_load] at sums
  change (∑ u : Fin G.nE × Channel n m, (if u.1=e then 1 else 0)*numerator G ps u) = _ at sums
  rw [Fintype.sum_prod_type] at sums
  have each (j : Fin G.nE) : (∑ c : Channel n m, (if j=e then 1 else 0)*numerator G ps (j,c)) =
      if j=e then ∑ c : Channel n m, numerator G ps (j,c) else 0 := by
    by_cases eq : j=e <;> simp [eq]
  simpa only [each,Finset.sum_ite_eq',Finset.mem_univ,if_true] using sums

def flow (D : ℕ) (ps : Counts G) (a : Axis G) : ℚ := (numerator G ps a : ℚ) / D

theorem flow_nonnegative (D : ℕ) (ps : Counts G) (a : Axis G) : 0 ≤ flow G D ps a := by
  unfold flow; positivity

theorem edge_flow (D : ℕ) (ps : Counts G) (e : Fin G.nE) :
    (∑ j : Channel n m, flow G D ps (e,j)) = (loadUnits ps e : ℚ) / D := by
  simp only [flow,← Finset.sum_div,← Nat.cast_sum,edge_numerators]

theorem whole_eq (D : ℕ) (ps : Counts G) (a : Axis G) :
    LaneCount.whole (flow G D ps a) = numerator G ps a / D :=
  Rat.natFloor_natCast_div_natCast _ _

private theorem residual_interval (D : ℕ) (pos : 0 < D) (ps : Counts G)
    (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    let tail := ReserveCore.tails D ps
    let cap := ReserveCore.core D ps parity e
    (∑ j : Channel n m, flow G D tail (e,j)) ≤ cap ∧
      (cap : ℚ) < (∑ j : Channel n m, flow G D tail (e,j)) + 2 := by
  let tail := ReserveCore.tails D ps
  let F := interpret D tail
  have signed : 0 ≤ load F e := by rw [load_interpret]; positivity
  have lo := (SimpleQueryCount.roundedCapacity_spec F parity e).1
  have hi : (SimpleQueryCount.roundedCapacity F parity e : ℝ) < load F e + 2 := by
    have top := Nat.ceil_lt_add_one signed
    unfold SimpleQueryCount.roundedCapacity
    dsimp only
    split <;> push_cast <;> linarith
  dsimp only
  rw [edge_flow,ReserveCore.core_eq D pos]
  change load F e ≤ _ at lo
  rw [load_interpret] at lo hi
  constructor
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact lo
  · apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    exact hi

/-- Only the residual after removing the full directed bundles is expanded
into individual shared slots. -/
def shared (D : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) : ℕ :=
  ReserveCore.core D ps parity e - ∑ j : Channel n m, numerator G (ReserveCore.tails D ps) (e,j) / D

theorem shared_eq (D : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    shared G D ps parity e = LaneCount.shared (ReserveCore.core D ps parity)
      (flow G D (ReserveCore.tails D ps)) e := by simp [shared,LaneCount.shared,whole_eq]

theorem shared_le (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    shared G D ps parity e ≤ 2 * LaneClass.count n m + 1 := by
  rw [shared_eq]
  have lim := residual_interval G D pos ps parity e
  exact LaneCount.shared_edge _ _ e (fun j => flow_nonnegative G D _ _) lim.1 lim.2

/-- Remaining class numerators fit the actual shared slots after integer
quotients are removed. This uses the residual capacity from the generator. -/
theorem remainder_fits (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    (∑ j : Channel n m, numerator G (ReserveCore.tails D ps) (e,j) % D) ≤ shared G D ps parity e * D := by
  let x (j : Channel n m) := numerator G (ReserveCore.tails D ps) (e,j)
  let cap := ReserveCore.core D ps parity e
  have bound : (∑ j, x j) ≤ cap*D := by
    have fits := (residual_interval G D pos ps parity e).1
    rw [edge_flow,div_le_iff₀ (show 0 < (D : ℚ) by exact_mod_cast pos)] at fits
    rw [show (∑ j, x j) = _ from edge_numerators G (ReserveCore.tails D ps) e]
    exact_mod_cast fits
  have parts : (∑ j, x j / D)*D + (∑ j, x j % D) = ∑ j, x j := by
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [Nat.mul_comm, Nat.div_add_mod])
  have paid : (∑ j, x j / D) ≤ cap :=
    (Nat.le_of_mul_le_mul_right (by omega : (∑ j, x j / D) * D ≤ cap * D) pos)
  change (∑ j, x j % D) ≤ (cap - ∑ j, x j / D)*D
  rw [Nat.sub_mul]
  omega


private def lots {α : Type*} {N : ℕ} (label : Fin N → α) (units : Fin N → ℕ) : List (Lot α) :=
  (List.finRange N).filterMap fun i =>
    if h : 0 < units i then some ⟨label i,units i,h⟩ else none

private theorem lots_size {α : Type*} {N : ℕ} (label : Fin N → α) (units : Fin N → ℕ) :
    (lots label units).length ≤ N := (List.length_filterMap_le ..).trans_eq List.length_finRange

private theorem lots_mass {α : Type*} {N : ℕ} (label : Fin N → α) (units : Fin N → ℕ) (t : α → Bool) :
    mass t (lots label units) = ∑ i, if t (label i) then units i else 0 := by
  let emit (i : Fin N) : Option (Lot α) :=
    if h : 0 < units i then some ⟨label i,units i,h⟩ else none
  have eval (xs : List (Fin N)) : mass t (xs.filterMap emit) =
      (xs.map fun i => if t (label i) then units i else 0).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      by_cases pos : 0 < units i
      · have pick : emit i = some ⟨label i,units i,pos⟩ := dif_pos pos
        simpa only [List.filterMap_cons,pick,mass,List.map_cons,List.sum_cons] using
          congrArg ((if t (label i) then units i else 0) + ·) ih
      · have drop : emit i = none := dif_neg pos
        have zero : units i = 0 := by omega
        simp only [List.filterMap_cons,drop,List.map_cons,List.sum_cons,ih,zero,ite_self,zero_add]
  change mass t ((List.finRange N).filterMap emit) = _
  rw [eval,← List.ofFn_eq_map,Fin.sum_ofFn]

private def chanIndex : Channel n m ≃ Fin (LaneClass.count n m * 2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

/-- A valid slot identifier names its physical parent and a bounded ordinal. -/
abbrev SharedSlot (D : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2) :=
  (e : Fin G.nE) × Fin (shared G D ps parity e)

/-- Allocate only positive class remainders as fragments and give each emitted
shared slot capacity equal to the common denominator. The slot ID identifies
its physical parent and the index on that edge. -/
def edgeInput (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    SharedEdge (Channel n m) (SharedSlot G D ps parity) :=
  let rem (c : Channel n m) := numerator G (ReserveCore.tails D ps) (e,c) % D
  let fragments := lots chanIndex.symm (fun i => rem (chanIndex.symm i))
  let slots := List.ofFn fun i : Fin (shared G D ps parity e) => (⟨⟨e,i⟩,D,pos⟩ : Lot (SharedSlot G D ps parity))
  ⟨fragments,slots,by
    rw [lots_mass]
    simp only [if_true]
    rw [chanIndex.symm.sum_comp rem]
    simpa [mass,slots,List.map_ofFn,Fin.sum_ofFn] using remainder_fits G D pos ps parity e⟩

def edgeInputs (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2) :=
  List.ofFn (edgeInput G D pos ps parity)

theorem edgeInputs_spec (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2) :
    (edgeInputs G D pos ps parity).length = G.nE ∧
      ∀ x ∈ edgeInputs G D pos ps parity,
        x.fragments.length ≤ 2 * LaneClass.count n m ∧ x.lanes.length ≤ 2 * LaneClass.count n m + 1 := by
  refine ⟨List.length_ofFn,?_⟩
  intro x hx
  obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hx
  refine ⟨(lots_size _ _).trans_eq (Nat.mul_comm _ _),?_⟩
  simpa only [edgeInput,List.length_ofFn] using shared_le G D pos ps parity e

/-- The shared-edge part of the generator is obtained from its own sparse
path rays and parity bits. Neither its original capacities nor full class
quotients are materialized as unit copies. -/
theorem piece_edgeInputs {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l) :
    let inputs := edgeInputs G g.den (GeneratorCore.commonDen_pos _) g.paths g.parity
    inputs.length = G.nE ∧ ∀ x ∈ inputs, x.fragments.length ≤ 2 * LaneClass.count n m ∧
      x.lanes.length ≤ 2 * LaneClass.count n m + 1 :=
  edgeInputs_spec G _ _ _ _

end Multiflow.DoubleClique.GeneratorChannels
