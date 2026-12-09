import Multiflow.Existence.Reassembly.DoubleCliqueIntegralAssemblyBills
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueIntegralAssemblyPhysical
import Multiflow.Algorithm.Certificates.DoubleCliqueGlobalBillSum

/-! Sew the actual distributed stocks on the original graph. The real
assembly preserves the given red share on every paid sleeve, and for
bijectively matched unit records it gives a half-grid optimum. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island RealSewing
open scoped Classical

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))
  (crossings : D.HasCrossings sleeve) (complete : D.MaskComplete sleeve)
  (dual : PinnedDuality G) (original : ∀ {v} (a : Arm G (zeroComponent G c v)), a.OriginalWitness)
  (terminal : D.TerminalLinks (sleeve := sleeve) classify)

local notation "entry" => D.center_entrances M classify crossings complete
local notation "assembly" => D.physicalAssembly M classify crossings dual original terminal entry

private theorem record_nonnegative (sat : D.Saturated sleeve x) (r : D.Record) : 0 ≤ D.recordMass r :=
  div_nonneg (sat.nonnegative _ _ (List.get_mem _ _)) (by norm_num)

theorem physical_edge_identity (sat : D.Saturated sleeve x) (e : Fin G.nE) :
    (assembly).edgeMass e = D.physicalBill sleeve e := by
  rw [D.physicalAssembly_edgeMass,D.slotBill_uncolored,D.slots_cost_records M classify crossings complete terminal
    (D.record_nonnegative sat)]
  simpa [coreCost,apply_ite (fun n : ℕ => (n : ℝ))] using D.records_edge good e

variable (sat : D.Saturated sleeve x)
  (mark : ∀ e, 0 < c e → IsOrdinaryEdge G e → 0 < cutLength c e → sleeve e = true)
  (nd : NoSleeves.NoDirect c)
  (core : ∀ f ∈ minimizers G c, ∀ v, Ordinary G v → CoreSite (f.val v))

include sat mark nd in
theorem assembled_bounds (e : Fin G.nE) :
    (assembly).edgeMass e ≤ c e ∧ (0 < cutLength c e → (assembly).edgeMass e = c e) := by
  rw [D.physical_edge_identity M classify crossings complete dual original terminal sat e]
  exact D.physical_budget sat good mark nd e

include M crossings complete dual original terminal sat mark nd core in
theorem original_sewn_stock :
    ∃ S : Stock G, Optimal G c S ∧ ∀ e, sleeve e = true →
      tagColorLoad S e (fun r => terminalBlue r.src) false = (c e : ℝ) * x e := by
  obtain ⟨scale,adm,_⟩ := all_minimizers_price c dual
  have bounds := D.assembled_bounds M classify crossings complete dual original terminal sat mark nd
  have cap := fun e => (bounds e).1
  have full := fun e => (bounds e).2
  refine ⟨routeStock (assembly).journeys,((assembly).optimal scale c adm cap full).1,?_⟩
  intro e he
  obtain ⟨ord,priced⟩ := good e he
  let k : Key (G := G) sleeve := ⟨(e,true),he⟩
  have red := D.physicalAssembly_red M classify crossings dual original terminal entry scale adm cap full
    e ord priced (fun f hf => ⟨core f hf _ ord.1,core f hf _ ord.2⟩)
  change _ = D.slotsBill M classify _ redRoot at red
  rw [red,D.slotBill_red M classify crossings dual original e ord priced,D.slots_cost_records M classify
    crossings complete terminal (D.record_nonnegative sat)]
  exact (D.records_copy k good).trans (D.paid_copy sat good k)

include crossings complete dual original terminal sat mark nd in
theorem original_sewn_half (atom : D.Atomic)
    (traffic : ∀ a b, M.traffic a b = 0 ∨ M.traffic a b = 1/2) : GridOpt G c 2 := by
  have bounds := D.assembled_bounds M classify crossings complete dual original terminal sat mark nd
  exact D.gridOpt_of_physicalAssembly M atom traffic classify crossings dual original terminal entry
    (fun e => (bounds e).1) (fun e => (bounds e).2)

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
