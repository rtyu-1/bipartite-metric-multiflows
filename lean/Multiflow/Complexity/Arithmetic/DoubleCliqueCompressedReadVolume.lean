import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
import Multiflow.Algorithm.PathRecovery.DoubleCliquePositiveCounts

/-! Bound all actual parent-edge steps fed into erasure by the target grid
and the residual physical capacities, before deleting repeated vertices. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly RawPaths
open private expand cost expand_cost used_sum readBatch readSteps cachedSteps from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2)

def expandedSteps (rows : Counts (compressed G D ps parity)) :=
  rows.flatMap fun z => expand G D ps parity z.1.steps

private theorem total_cost (xs : List (Fin G.nE × Fin G.nV)) :
    (∑ e, cost G e xs) = xs.length := by
  induction xs with
  | nil => simp [cost]
  | cons z xs ih =>
    have eq (e) : cost G e (z::xs) = (if z.1=e then 1 else 0) + cost G e xs := rfl
    simp [eq,Finset.sum_add_distrib,ih,Nat.add_comm]

private theorem stock_cost {H : Network n m} (rows : Counts H) (b : Fin H.nE → ℕ) :
    (rows.map fun z => (∑ f, if z.1.uses f then b f else 0)*z.2).sum = ∑ f, b f*loadUnits rows f := by
  induction rows with
  | nil => simp [loadUnits]
  | cons z rows ih =>
    rw [List.map_cons,List.sum_cons,ih,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    cases h : z.1.uses f <;> simp [loadUnits,h,Nat.mul_add]

private theorem expanded_bill (rows : Counts (compressed G D ps parity)) (e : Fin G.nE)
    (positive : ∀ z∈rows, 0<z.2) :
    cost G e (expandedSteps G D ps parity rows) ≤
      ∑ f, (expansion G D ps parity f).bill G e * loadUnits rows f := by
  rw [←stock_cost]
  induction rows with
  | nil => simp [expandedSteps,cost]
  | cons z rows ih =>
    have all : cost G e (expandedSteps G D ps parity (z::rows)) =
        cost G e (expand G D ps parity z.1.steps) + cost G e (expandedSteps G D ps parity rows) := by
      simp [cost,expandedSteps]
    rw [all,expand_cost,used_sum z.1 (fun f => (expansion G D ps parity f).bill G e),List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (positive z List.mem_cons_self))
      (ih (fun a h => positive a (.tail _ h)))

/-- All calls to the physical walk reader together consume at most K copies
of every compressed edge expansion, even if many answer rows share it. -/
theorem expanded_length (pos : 0 < D) {K : ℕ} (hk : 0<K)
    (rows : Counts (compressed G D ps parity)) (positive : ∀ z∈rows, 0<z.2)
    (feasible : Feasible _ (fun _ => 1) (interpret K rows)) :
    (expandedSteps G D ps parity rows).length ≤ K * ∑ e, ReserveCore.core D ps parity e := by
  rw [←total_cost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have cap (f : Fin (compressed G D ps parity).nE) : loadUnits rows f ≤ K := by
    have h := feasible.2 f
    rw [load_interpret,div_le_iff₀ (show 0<(K:ℝ) by exact_mod_cast hk)] at h
    exact_mod_cast (show (loadUnits rows f:ℝ) ≤ K by simpa using h)
  apply (expanded_bill G D ps parity rows e positive).trans
  calc
    _ ≤ ∑ f, (expansion G D ps parity f).bill G e * K :=
      Finset.sum_le_sum (fun f _ => Nat.mul_le_mul_left _ (cap f))
    _ = K * (∑ f, (expansion G D ps parity f).bill G e) := by rw [←Finset.sum_mul,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (expansion_capacity G D ps pos parity e)

theorem piece_expanded_length {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l)
    {K : ℕ} (hk : 0<K) (rows : Counts (compressed G g.den g.paths g.parity))
    (feasible : Feasible _ (fun _ => 1) (interpret K rows)) :
    (expandedSteps G g.den g.paths g.parity (positiveCounts rows)).length ≤ K * (G.nE*(G.nE+1)) := by
  have clean : Feasible _ (fun _ => 1) (interpret K (positiveCounts rows)) := by
    refine ⟨nonneg_interpret _ _,fun e => ?_⟩
    simpa only [load_interpret,positiveCounts_load] using feasible.2 e
  have cap := (g.residual_spec adm).2.2.1
  apply (expanded_length G _ _ _ (GeneratorCore.commonDen_pos _) hk _ (fun _ h =>
    of_decide_eq_true (List.mem_filter.mp h).2) clean).trans
  apply Nat.mul_le_mul_left
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => cap e)).trans_eq (by simp [Nat.mul_comm])

private def stepSum {H : Network n m} (rows : Counts H) := (rows.map fun z => z.1.steps.length).sum

private theorem step_volume {H : Network n m} {K : ℕ} (hk : 0<K) (rows : Counts H)
    (positive : ∀ z ∈ rows, 0<z.2) (fit : Feasible H (fun _ => 1) (interpret K rows)) :
    rows.length ≤ stepSum rows ∧ stepSum rows ≤ K*H.nE := by
  have per (p : Route H) : p.steps.length = ∑ e, if p.uses e then (1:ℕ) else 0 := by
    simpa using used_sum p (fun _ => (1:ℕ))
  have rows_le (rs : Counts H) : rs.length ≤ stepSum rs := by
    induction rs with
    | nil => exact le_rfl
    | cons z rest ih =>
      have has : z.1.steps ≠ [] := by
        intro h
        have w := z.1.walksTo
        rw [h] at w
        exact z.1.distinct (H.terminal_injective w)
      have len := List.length_pos_iff.mpr has
      change rest.length+1 ≤ z.1.steps.length+stepSum rest
      omega
  have paid (rs : Counts H) (pos : ∀ z∈rs, 0<z.2) :
      stepSum rs ≤ (rs.map fun z => (∑ e, if z.1.uses e then (1:ℕ) else 0)*z.2).sum := by
    induction rs with
    | nil => exact le_rfl
    | cons z rs ih =>
      change z.1.steps.length + stepSum rs ≤ _ + _
      rw [per]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (pos _ List.mem_cons_self))
        (ih (fun a h => pos a (.tail _ h)))
  refine ⟨rows_le rows,(paid rows positive).trans ?_⟩
  rw [stock_cost]
  have cap (e : Fin H.nE) : loadUnits rows e ≤ K := by
    have h := fit.2 e
    rw [load_interpret, div_le_iff₀ (show 0<(K:ℝ) by exact_mod_cast hk)] at h
    exact_mod_cast (show (loadUnits rows e:ℝ) ≤ K by simpa using h)
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => cap e)

private theorem batch_work (rows : Counts (compressed G D ps parity)) :
    (readCompressedWithWork G D ps parity rows).2 ≤
      (OptimizedPricing.SparseNewton.Prepared.ownerTable G).ops + (G.nV+1)*rows.length +
        stepSum rows + 3*(expandedSteps G D ps parity rows).length := by
  let table := (expansions G D ps parity).toArray
  let roots := OptimizedPricing.SparseNewton.Prepared.owners G
  have each (rs : Counts (compressed G D ps parity)) :
      (readBatch G D ps parity table rfl roots rfl rs).2 ≤ (G.nV+1)*rs.length +
        stepSum rs + 3*(expandedSteps G D ps parity rs).length := by
    induction rs with
    | nil => exact le_rfl
    | cons z rs ih =>
      let xs := cachedSteps G D ps parity table rfl z.1
      let emit := readSteps G D ps parity roots rfl z.1 xs.val xs.property
      have bound := emit.property.2.trans_eq (congrArg (fun a => G.nV+z.1.steps.length+3*a.length+1) xs.property)
      change emit.val.2 + _ ≤ _
      simp only [List.length_cons,Nat.mul_succ,stepSum,List.map_cons,List.sum_cons,expandedSteps,
        List.flatMap_cons,List.length_append] at ih ⊢
      omega
  exact (Nat.add_le_add_left (each rows) _).trans_eq (by omega)

/-- The reader used by the sparse general solver counts the indexed edge
lookups, owner-table initialization, loop-erasure accesses and terminal probes
for all positive rows in a generator's compressed answer. -/
theorem piece_read_work {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l)
    {K : ℕ} (hk : 0<K) (rows : Counts (compressed G g.den g.paths g.parity))
    (fit : Feasible _ (fun _ => 1) (interpret K rows)) :
    (readCompressedWithWork G g.den g.paths g.parity (positiveCounts rows)).2 ≤
      G.nV*(n+m)+(G.nV+2)*(K*((4*LaneClass.count n m + 2)*G.nE))+3*(K*(G.nE*(G.nE+1))) := by
  have positive (z) (h : z∈positiveCounts rows) : 0<z.2 := of_decide_eq_true (List.mem_filter.mp h).2
  have clean : Feasible _ (fun _ => 1) (interpret K (positiveCounts rows)) :=
    ⟨nonneg_interpret _ _,fun e => by simpa only [load_interpret,positiveCounts_load] using fit.2 e⟩
  obtain ⟨rc,steps⟩ := step_volume hk _ positive clean
  have lim := steps.trans (Nat.mul_le_mul_left K (piece_compressed_size G g).2)
  have init := OptimizedPricing.SparseNewton.Prepared.owner_table_ops G
  have len := piece_expanded_length G g adm hk rows fit
  exact (batch_work G g.den g.paths g.parity _).trans ((Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add init (Nat.mul_le_mul_left _ (rc.trans lim))) lim)
    (Nat.mul_le_mul_left 3 len)).trans_eq (by ring))

end Multiflow.DoubleClique.GeneratorChannels
