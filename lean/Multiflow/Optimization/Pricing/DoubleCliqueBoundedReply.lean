import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorCore
import Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityTrim
import Multiflow.Algorithm.PathRecovery.DoubleCliqueCoordinateStock
import Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop

/-! A bounded primal reply built from rational physical routes. Exact common
denominators preserve the edge sequence, load and reward of every row.
Trimming repairs all edge capacities and loses at most twice total overload
in ordinary reward (four times in the doubled objective). -/
namespace Multiflow.DoubleClique.BoundedReply
open GeneratorAssembly RawPaths Island Island.EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

abbrev Rows (G : Network n m) := List (Route G × ℚ)

def physicalLoad (xs : Rows G) (e : Fin G.nE) : ℚ :=
  (xs.map fun z => if z.1.uses e then z.2 else 0).sum

def physicalReward (xs : Rows G) : ℚ :=
  (xs.map fun z => (dist z.1.src z.1.dst : ℚ) * z.2).sum

/-- The conversion is exact as a physical stock before the excess-capacity
repair; neither path identity nor its position in the table is changed. -/
theorem quantize (xs : Rows G) (nn : ∀ z ∈ xs, 0 ≤ z.2) :
    let den := GeneratorCore.commonDen xs
    let ps := GeneratorCore.counts xs
    0 < den ∧ ps.map Prod.fst = xs.map Prod.fst ∧
    (∀ e, load (interpret den ps) e = (physicalLoad xs e : ℝ)) ∧
    value (interpret den ps) = (physicalReward xs : ℝ) := by
  have exactRows := GeneratorCore.interpret_counts xs nn
  refine ⟨GeneratorCore.commonDen_pos xs, by simp [GeneratorCore.counts, Function.comp_def],
    ?_, ?_⟩
  · intro e
    rw [exactRows]
    clear nn exactRows
    induction xs with
    | nil => simp [physicalLoad,load]
    | cons z zs ih =>
      cases hv : z.1.uses e <;> simp [physicalLoad,load,hv] at ih ⊢ <;>
        simpa [Function.comp_def] using ih
  · rw [exactRows]
    clear nn exactRows
    induction xs with
    | nil => simp [physicalReward,value]
    | cons z zs ih =>
      simp [physicalReward,value,Function.comp_def] at ih ⊢

/-- The same common scale is used for the budgets and the
returned integer multiplicities, including when the input table is empty. -/
private theorem assemble_spec (b : Fin G.nE → ℕ) (xs : Rows G) (label : Pinned G) (H : ℕ)
    (nn : ∀ z ∈ xs, 0 ≤ z.2) (size : xs.length + G.nE ≤ H)
    (u : Fin G.nE → ℚ) (u0 : ∀ e, 0 ≤ u e)
    (over : ∀ e, physicalLoad xs e ≤ (b e : ℚ) + u e)
    (budget : (bill b label : ℚ) + 4*∑ e, u e < 2*physicalReward xs+1) :
    let den := GeneratorCore.commonDen xs
    let out := CapacityTrim.trim (fun e => den*b e) (GeneratorCore.counts xs)
    out.length + G.nE ≤ H ∧ Feasible G b (interpret den out) ∧
    (bill b label : ℚ) < 2*(rewardUnits out : ℚ)/den+1 := by
  let den := GeneratorCore.commonDen xs
  let ps := GeneratorCore.counts xs
  let out := CapacityTrim.trim (fun e => den*b e) ps
  obtain ⟨positive, ids, loads, reward⟩ := quantize xs nn
  have len : ps.length = xs.length := by simp [ps, GeneratorCore.counts]
  have room (e) : load (interpret den ps) e ≤ (b e : ℝ) + (u e : ℝ) := by
    rw [loads]
    exact_mod_cast over e
  obtain ⟨ok, _, rows, loss⟩ := CapacityTrim.trim_rational b den positive ps u u0 room
  have size' : out.length ≤ ps.length := rows
  refine ⟨(Nat.add_le_add_right (size'.trans_eq len) G.nE).trans size, ok, ?_⟩
  rw [reward,RawPaths.value_interpret] at loss
  have near : (bill b label : ℝ) + 4 * ∑ e, (u e : ℝ) < 2*(physicalReward xs : ℝ) + 1 := by
    exact_mod_cast budget
  have close : (bill b label : ℝ) < 2*(rewardUnits out : ℝ)/den + 1 := by
    change (physicalReward xs : ℝ) ≤ (rewardUnits out : ℝ)/den + 2*∑ e, (u e : ℝ) at loss
    rw [mul_div_assoc]
    linarith only [loss, near]
  exact Rat.cast_lt (K:=ℝ) |>.mp (by push_cast; exact close)

def assemble (b : Fin G.nE → ℕ) (xs : Rows G) (label : Pinned G) (H : ℕ)
    (nn : ∀ z ∈ xs, 0 ≤ z.2) (size : xs.length + G.nE ≤ H)
    (u : Fin G.nE → ℚ) (u0 : ∀ e, 0 ≤ u e)
    (over : ∀ e, physicalLoad xs e ≤ (b e : ℚ) + u e)
    (budget : (bill b label : ℚ) + 4*∑ e, u e < 2*physicalReward xs+1) : RawPriceLoop.Reply G b H :=
  let den := GeneratorCore.commonDen xs
  let ps := GeneratorCore.counts xs
  let cert := assemble_spec b xs label H nn size u u0 over budget
  ⟨den, CapacityTrim.trim (fun e => den*b e) ps, label, cert.1, cert.2.1, cert.2.2⟩

/-- In particular the copyable raw edge-ID certificate decodes to precisely
the constructed rows. The trimming sweep preserves their original order. -/
theorem assemble_physical (b : Fin G.nE → ℕ) (xs : Rows G) (label : Pinned G) (H : ℕ)
    (nn : ∀ z ∈ xs, 0 ≤ z.2) (size : xs.length + G.nE ≤ H)
    (u : Fin G.nE → ℚ) (u0 : ∀ e, 0 ≤ u e)
    (over : ∀ e, physicalLoad xs e ≤ (b e : ℚ) + u e)
    (budget : (bill b label : ℚ) + 4*∑ e, u e < 2*physicalReward xs+1) :
    let r := assemble b xs label H nn size u u0 over budget
    (r.paths.map Prod.fst).Sublist (xs.map Prod.fst) ∧
    RawPaths.parse G (r.paths.map RawPaths.render) = some r.paths := by
  have h := CapacityTrim.trim_units (fun e => GeneratorCore.commonDen xs * b e) (GeneratorCore.counts xs)
  exact ⟨(quantize xs nn).2.1 ▸ h.2.1, RawPaths.parse_of_render _ h.2.2.1⟩



open CoordinateStock

def groupedRows {k : ℕ} (xs : Fin k → List (Strand G)) : Rows G :=
  (List.finRange k).flatMap fun i => rows (xs i)

private theorem grouped_sum {k : ℕ} {α : Type*} [AddCommMonoid α]
    (xs : Fin k → List (Strand G)) (f : Route G × ℚ → α) :
    ((groupedRows xs).map f).sum = ∑ i, ((rows (xs i)).map f).sum := by
  rw [Fin.sum_univ_def]
  have aux (us : List (Fin k)) :
      ((us.flatMap (fun i => rows (xs i))).map f).sum =
        (us.map (fun i => ((rows (xs i)).map f).sum)).sum := by
    induction us with
    | nil => simp
    | cons i us ih => simp [ih]
  exact aux _

private theorem grouped_length {k : ℕ} (xs : Fin k → List (Strand G))
    (small : ∀ i, (xs i).length ≤ G.nE + G.nV) :
    (groupedRows xs).length ≤ k*(G.nE+G.nV) := by
  have aux (us : List (Fin k)) :
      (us.flatMap (fun i => rows (xs i))).length ≤ us.length*(G.nE+G.nV) := by
    induction us with
    | nil => simp
    | cons i us ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add ((rows_length_le (xs i)).trans (small i)) ih).trans_eq (Nat.add_comm ..)
  simpa [groupedRows] using aux (List.finRange k)

/-- Keep the balance estimate separate for each directed coordinate: two
coordinates with opposite ordinary imbalances cannot cancel one another. -/
def imbalance (xs : List (Strand G)) : ℚ :=
  ∑ v, ordinaryEnd G v |outMass xs v - inMass xs v|

/-- Construct the raw-price oracle answer from the outputs of all physical
coordinate decompositions. A k-coordinate network needs at most k(E+V)
source path records and E slack rays. Ordinary imbalance and capacity repair
are both paid for before claiming the strict doubled objective gap. -/
def fromAxes {k : ℕ} (b : Fin G.nE → ℕ) (xs : Fin k → List (Strand G)) (label : Pinned G)
    (small : ∀ i, (xs i).length ≤ G.nE + G.nV) (single : ∀ i, OneSided (xs i))
    (u : Fin G.nE → ℚ) (u0 : ∀ e, 0 ≤ u e)
    (over : ∀ e, (∑ i, ((xs i).map (fun p => edgeUse p e)).sum) ≤ (b e : ℚ) + u e)
    (budget : (bill b label : ℚ) + 4*∑ e, u e + 2*∑ i, imbalance (xs i) <
      2*(∑ i, ((xs i).map profit).sum)+1) : RawPriceLoop.Reply G b (k*(G.nE+G.nV)+G.nE) := by
  apply assemble b (groupedRows xs) label _ _ _ u u0
  · intro e
    apply (grouped_sum xs (fun z => if z.1.uses e then z.2 else 0)).le.trans
    exact (Finset.sum_le_sum (fun i _ => rows_load (xs i) e)).trans (over e)
  · have gain := Finset.sum_le_sum (s:=Finset.univ) fun i _ => reward_and_imbalance (xs i) (single i)
    change (∑ i, ((xs i).map profit).sum) ≤
        ∑ i, (((rows (xs i)).map reward).sum + imbalance (xs i)) at gain
    rw [Finset.sum_add_distrib, ← grouped_sum] at gain
    change (∑ i, ((xs i).map profit).sum) ≤ physicalReward (groupedRows xs) +
      ∑ i, imbalance (xs i) at gain
    linarith only [budget, gain]
  · intro z h
    obtain ⟨i, _, hz⟩ := List.mem_flatMap.mp h
    exact rows_nonneg (xs i) z hz
  · exact Nat.add_le_add_right (grouped_length xs small) _

end Multiflow.DoubleClique.BoundedReply
