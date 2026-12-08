import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPole
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFallbackExecution

/-! The register bounds of the rounded price, basis and cone apply to the
same prepared input used by the integral-grid solver. Its final writer
multiplies the original edge records before dropping zeros. -/
namespace Multiflow.DoubleClique.RoundedTwoPole
open Island GeneratorAssembly GeneratorChannels CapacityRays CapacityReduction SparseCapacityReduction
open private piece aggregate_reads from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPoleCone
open private certificate from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPole
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
open private uses_some_edge loadUnits_le row_le_loadUnits from Multiflow.Complexity.Registers.DoubleCliquePathBitSize
variable {r p : ℕ} [NeZero r] {G : Network 2 r} {c : Fin G.nE→ℕ} {l : Fin G.nE→ℝ}

def operands {S : Start G c l p} (run : ConeRun S) (adm : Admissible G l) : List (ℕ × Route G × ℕ) :=
  (entries run adm).flatMap fun e => e.paths.map (e.copies,·)

theorem join_rows {S : Start G c l p} (run : ConeRun S) (adm : Admissible G l) :
    (assemble run adm).answer.val=RawPaths.positiveCounts ((operands run adm).map fun v => (v.2.1,v.1*v.2.2)) := by
  simp only [assemble,WeightedOutput.join_spec,operands,List.map_flatMap,multiply,List.map_map,Function.comp_def]

theorem join_charge {S : Start G c l p} (run : ConeRun S) (adm : Admissible G l) :
    (assemble run adm).outputOps=2*(operands run adm).length := by
  simp only [assemble,WeightedOutput.join_spec,operands,multiply,List.length_flatMap,List.length_map,List.map_map,Function.comp_def]

theorem join_bounds {d : Fin G.nE→ℕ} {S : Start G d l p} (run : ConeRun S) (adm : Admissible G l)
    (cap : ∀e,d e≤2*c e) (v : ℕ × Route G × ℕ) (h : v∈operands run adm) :
    (∃e,v.1≤2*c e) ∧ ∃e,v.2.1.uses e ∧ v.2.2≤v.1*v.2.2 ∧ v.1*v.2.2≤2*c e := by
  obtain ⟨entry,hw,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hw
  obtain ⟨row,atRow,rfl⟩ := List.mem_map.mp hv
  obtain ⟨e,_,_,copies⟩ := FinalOutputBits.copies_le_capacity w
  refine ⟨⟨e,copies.trans (cap e)⟩,?_⟩
  let method : FrameSolver.PieceMethod G l 1 := fun g => (piece g adm).answer
  have scaled : (row.1,w.copies*row.2)∈run.solve method := by
    apply List.mem_flatMap.mpr
    exact ⟨w,mem,List.mem_map.mpr ⟨row,atRow,rfl⟩⟩
  obtain ⟨j,used⟩ := uses_some_edge row.1
  have yes := w.positive
  rw [←FrameSolver.copies_eq,←w.copies_eq] at yes
  have pos : 0<w.copies := by exact_mod_cast yes
  have bound := (row_le_loadUnits scaled used).trans (loadUnits_le (by decide : 0<1)
    ((run.solve_correct method adm (by decide)).1.1) j)
  exact ⟨j,used,Nat.le_mul_of_pos_left _ pos,(by simpa only [Nat.one_mul] using bound : w.copies*row.2≤d j).trans (cap j)⟩

def programOperands (G : Network 2 r) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :=
  let out := RoundedOriginalSolver.certificate (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c
  let P := RoundedFallbackExecution.prepared (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c even
  operands (S:=P.setup.value) P.generators (admissible (initial G out.val) (check_initial G c _ out.property))

/-- The reported cost combines the rounded certificate, the very prepared
cone whose registers are certified below, and all its generator callbacks. -/
theorem euler_charge (G : Network 2 r) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    let first := certificate G c
    let cert := RoundedOriginalSolver.certificate (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c
    let P := RoundedFallbackExecution.prepared (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c even
    let out := assemble (S:=P.setup.value) P.generators
      (admissible (initial G cert.val) (check_initial G c _ cert.property))
    (euler G c even).ops=first.ops+(P.ops+out.toCharges.ops) := by
  dsimp only [euler,finish]
  rw [certificate_value]
  rfl

theorem euler_writes (G : Network 2 r) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    (euler G c even).value.val=RawPaths.positiveCounts ((programOperands G c even).map fun v => (v.2.1,v.1*v.2.2)) := by
  dsimp only [euler,finish]
  rw [certificate_value]
  apply join_rows

theorem general_writes (G : Network 2 r) (c : Fin G.nE→ℕ) :
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let eq : d=doubleCapacity (G:=G) c := StrongSparseSpectrum.doubledTable_eq c
    let even : InnerEuler G d := eq.symm ▸ innerEuler_doubleCapacity c
    (general G c).value.val=RawPaths.positiveCounts ((programOperands G d even).map fun v => (v.2.1,v.1*v.2.2)) := by
  apply euler_writes

theorem original_registers :
    ∃ C k : ℕ, ∀ {r : ℕ} [NeZero r] (G : Network 2 r) (c d : Fin G.nE→ℕ),
      (d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) → ∀even : InnerEuler G d,
      RoundedFallbackExecution.Checked (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) d even
        (C*(InputPolynomial.input G c)^k) ∧
      ∀v∈programOperands G d even, (∃e,v.1≤2*c e) ∧
        ∃e,v.2.1.uses e ∧ v.2.2≤v.1*v.2.2 ∧ v.1*v.2.2≤2*c e := by
  obtain ⟨C,k,cost⟩ := RoundedFallbackExecution.original
  refine ⟨C,k,?_⟩
  intro r _ G c d whereFrom even
  refine ⟨cost (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) G c d whereFrom even,?_⟩
  intro v hit
  apply join_bounds _ _ _ v hit
  intro j
  rcases whereFrom with h|h
  · rw [h]; omega
  · rw [h,StrongSparseSpectrum.doubledTable_eq]; rfl

end Multiflow.DoubleClique.RoundedTwoPole
