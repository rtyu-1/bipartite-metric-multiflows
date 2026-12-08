import Multiflow.Algorithm.Recursion.DoubleCliqueMixedSharp
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPricingWork
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitReports

/-! A unit-capacity generator first asks for the optimum scalar on its
own graph. The scalar is unique even when several physical labels attain
it. A rounded price solve can therefore seed the published mixed recursion
with exactly the same scalar. A midpoint leaf also uses the label itself
to serialize its dual, so its checked answer is rebuilt with that label. -/
namespace Multiflow.DoubleClique.OptimizedPricing.RoundedScalar

open AlgorithmArithmeticSparse SparseNewton SparseNewton.Barrier SparseValue
open Island Island.EdgePriceQuery
open private objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
variable {n m : ℕ} {G : Network n m}

/-- Compute both outputs from one metered rounded price call. The readout
allowance is the physical owner-table, rounding, and billing allowance
proved for every feasible price witness by `BoundedQuery.readout_charge`. -/
def report (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Work (Pinned G × ℕ) := by
  let p := objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  have bound := objective_budget c _ (BoundedQuery.le_upper c)
  let out := RoundedWork.pricePoint G p B
  have inter : interior G out.value := by
    rw [show out.value = _ from RoundedWork.pricePoint_value G p B bound]
    exact (RoundedPriceCertificate.last_state G p B bound).2.1
  let f := (readPrices out.value (fun r hr => (inter r hr).le)).witness hn hm c
  exact ⟨(f,bill c f),out.ops+128*(QueryBudget.graphSize G)^2⟩

theorem label_optimal (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (report hn hm c).value.1 ∈ minimizers G c := by
  have bound := objective_budget c _ (BoundedQuery.le_upper c)
  have same : (report hn hm c).value.1 = (RoundedPriceCertificate.solve hn hm c).label := by
    unfold report RoundedPriceCertificate.solve
    dsimp only
    simp only [RoundedWork.pricePoint_value _ _ _ bound]
  exact same ▸ (RoundedPriceCertificate.solve_spec hn hm c).1

/-- All measured scalar calls agree with the value required by the mixed
solver on that graph, for each capacity query including its probe calls. -/
theorem scalar_value (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (report hn hm c).value.2 = BoundedQuery.value hn hm c := by
  apply le_antisymm
  · exact (minimum_iff ..).mp (label_optimal hn hm c) _
  · exact (minimum_iff ..).mp (BoundedQuery.labels_minimize hn hm c) _

theorem charge (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (report hn hm c).ops =
      (RoundedWork.pricePoint G (objectiveVector G c) (BoundedQuery.ratio G (BoundedQuery.upper c))).ops
        +128*(QueryBudget.graphSize G)^2 := rfl

end Multiflow.DoubleClique.OptimizedPricing.RoundedScalar

namespace Multiflow.DoubleClique.Island.MixedSharp.RoundedRoot

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing
open BridgeMassOrder (score)
open BridgeGateQueue (Seed)
open private attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m : ℕ} {G : Network n m}

/-- Start the same recursive driver with the rounded report. The count
uses the real rounded solver's charge plus the queue and recursive work. -/
def start (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (run : RootRun hn hm G c) : Work (UnitCleanup.Rows G c 2) := by
  let b := G.nV+11*G.nE
  let out := RoundedScalar.report hn hm c
  let seed : Seed hn hm G c := ⟨List.finRange G.nV,out.value.2,
    fun v gone => (gone (List.mem_finRange v)).elim,
    attained hn hm ((RoundedScalar.scalar_value hn hm c).symm : _ = out.value.2)⟩
  have fits : score G c≤b := by
    have cap : (∑j,c j)≤G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => normal.1 j)).trans_eq (by simp)
    have ord := ForkTagPotential.mass_le G c
    rw [ForkTagPotential.mass_eq] at ord
    dsimp only [score,b]; omega
  let ans := run seed b fits (by dsimp [b];omega)
  exact ⟨ans.val.value,out.ops+(2*G.nV+8)+ans.val.ops⟩

/-- A concrete unit solver retaining `MixedSharp.drive` and the chosen
center classification. Its own opening is computed with rounded pricing. -/
def solve (centers : Classification) (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ)
    (normal : UnitFour G c) : Work (ForkGridPhase.Answer G c 2) :=
  let r := start (by omega : 0<n) (by omega : 0<m) c normal fun seed b rank width =>
    drive (@centers) b (b+1) hn hm G c normal seed b rank le_rfl (Nat.lt_succ_self _) width
  ⟨⟨r.value.paths,r.value.optimal⟩,r.ops⟩

/-- The recursive result is optimal and contains only positively weighted
rows, as required by the generator interface. -/
theorem solve_positive (centers : Classification) (hn : 3≤n) (hm : 3≤m) (G : Network n m)
    (c : Fin G.nE→ℕ) (normal : UnitFour G c) :
    ∀ z ∈ (solve (@centers) hn hm G c normal).value.val, 0 < z.2 :=
  (start (by omega : 0<n) (by omega : 0<m) c normal (fun seed b rank width =>
    drive (@centers) b (b+1) hn hm G c normal seed b rank le_rfl (Nat.lt_succ_self _) width)).value.positive

end Multiflow.DoubleClique.Island.MixedSharp.RoundedRoot
