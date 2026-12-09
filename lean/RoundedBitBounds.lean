import RoundedBitSolver
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds
import Multiflow.Complexity.Registers.DoubleCliqueBitComplexity
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedObjective
import Multiflow.Complexity.Rounding.DoubleCliqueCompactDecodeBits
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorRootBits

/-! Input-size bounds at the interfaces of the executable quarter-grid
solver. All assertions refer to the same input and concrete backend, including
the distinction between an immediately successful grid test and a reassembly.
The separate audit checks the compiled call graph. -/
namespace Multiflow.DoubleClique.RoundedBitBounds
open OptimizedPricing GeneratorAssembly CompactTightSystem Island

variable {n m : ℕ} {G : Network n m}

/-- A single original-input statement for the outer price search, decoded
certificate, unit roots, emitted rows and the multiplications before zero
rows are discarded. The Newton and support traces feeding these interfaces
are verified in the imported component theorems. -/
theorem general (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) :
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let cert := RoundedOriginalSolver.certificate hn hm d
    let L := PathBitSize.capacityBits c+1
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) ((Finset.univ.sup c).size+1)
    let ps := (RoundedBitSolver.general hn hm G c).val
    let calls := GeneratorRootBits.generalCalls hn hm G c
    let even : InnerEuler G d := by
      dsimp only [d]; rw [StrongSparseSpectrum.doubledTable_eq]; exact innerEuler_doubleCapacity c
    let writer := RoundedOriginalSolver.writerAfterMiss (RoundedBitSolver.unit hn hm) G d even cert
    (Optimal G c (interpret 4 ps) ∧ OnGrid 4 (interpret 4 ps)) ∧
    ((ProjectionSearchBits.sites hn hm d).length = (RoundedGridReply.original hn hm d).2.1 ∧
      ∀ a∈ProjectionSearchBits.sites hn hm d, ProjectionSearchBits.RoundBounds hn hm d a L) ∧
    (0<cert.val.pathDen ∧ cert.val.pathDen ≤ 2^H ∧ ∀ r∈cert.val.paths, r.units ≤ 2^H ∧
      ((r.units:ℚ)/cert.val.pathDen).num.natAbs ≤ 2^H ∧ ((r.units:ℚ)/cert.val.pathDen).den ≤ 2^H) ∧
    (calls.length≤G.nE ∧ ∀ x∈calls, GeneratorRootBits.RootBound G x) ∧
    (∀ r∈ps, ∃ e, r.1.uses e ∧ r.2.size≤(c e).size+2 ∧
        ((r.2:ℚ)/4).num.natAbs.size≤(c e).size+2 ∧ ((r.2:ℚ)/4).den.size≤3) ∧
    ((GridReweight.attempt (by decide : 0<2) d cert.val cert.property).value = none →
      ps = RawPaths.positiveCounts (writer.map fun v => (v.2.1,v.1*v.2.2)) ∧ FinalOutputBits.ProductsFit G c writer) := by
  have roots := GeneratorRootBits.original_generator_roots hn hm G c
  have optimum := RoundedBitSolver.general_spec hn hm G c
  refine ⟨optimum,ProjectionSearchBits.general_search hn hm c,CompactDecodeBits.general_weights hn hm c,
    ⟨roots.1,roots.2.1⟩,?_,?_⟩
  · intro r mem
    exact PathBitSize.row_bits (by decide : 0<4) le_rfl optimum.1.1 mem
  · exact RoundedOriginalSolver.general_writer_bits hn hm (fun ha hb =>
      RoundedMixed.solve (fun a b => AlgorithmFinal.classified a b) ha hb) G c

/-- Bounds for the path weights and the intermediate sums obtained while
reading an edge load from any part of the actual output table. -/
def OutputRegisters (G : Network n m) (c : Fin G.nE → ℕ) (grid W : ℕ)
    (rows : Counts G) : Prop :=
  let paths := interpret grid rows
  (Optimal G c paths ∧ OnGrid grid paths) ∧
  (∀ r ∈ rows, r.2.size≤W ∧ InputPolynomial.numdenWidth ((r.2:ℚ)/grid)≤W) ∧
  ∀ part, part.Sublist rows → ∀ e,
    let u := RawPaths.loadUnits part e
    u.size≤W ∧ InputPolynomial.numdenWidth ((u:ℚ)/grid)≤W

private theorem output_registers {grid : ℕ} {rows : Counts G} (c : Fin G.nE → ℕ)
    (pos : 0<grid) (gridBound : grid≤4)
    (opt : Optimal G c (interpret grid rows) ∧ OnGrid grid (interpret grid rows)) :
    OutputRegisters G c grid (3*InputPolynomial.input G c) rows := by
  have fits (e : Fin G.nE) : (c e).size+2 ≤ 3*InputPolynomial.input G c := by
    have bound := Nat.size_le_size (Finset.le_sup (f:=c) (Finset.mem_univ e))
    unfold InputPolynomial.input
    omega
  have den : 3≤3*InputPolynomial.input G c := by unfold InputPolynomial.input; omega
  refine ⟨opt,?_,?_⟩
  · intro r mem
    obtain ⟨e,_,units,num,bot⟩ := PathBitSize.row_bits pos gridBound opt.1.1 mem
    exact ⟨units.trans (fits e),max_le (num.trans (fits e)) (bot.trans den)⟩
  · intro part sub e
    obtain ⟨units,num,bot⟩ := PathBitSize.partial_load_bits pos gridBound opt.1.1 sub e
    exact ⟨units.trans (fits e),max_le (num.trans (fits e)) (bot.trans den)⟩

/-- The same input polynomial applies to the audited stages and output of
both concrete solvers. The precise scope of the internal operations is
given by the fields of RoundedRunBounds.Stages. -/
theorem both_solvers :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      let W := C*(InputPolynomial.input G c)^k
      RoundedRunBounds.Stages hn hm G c W ∧
      OutputRegisters G c 4 W (RoundedBitSolver.general hn hm G c).val ∧
      ∀ even : InnerEuler G c, OutputRegisters G c 2 W (RoundedBitSolver.euler hn hm G c even).val := by
  obtain ⟨A,j,stages⟩ := RoundedRunBounds.original
  refine ⟨A+3,j+1,?_⟩
  intro n m hn hm G c
  let S := InputPolynomial.input G c
  let W := (A+3)*S^(j+1)
  have pos : 0<S := by unfold S InputPolynomial.input; omega
  have base : A*S^j≤W := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right pos (Nat.le_succ _))
  have grow : S≤S^(j+1) := Nat.le_self_pow (by omega) S
  have bound : 3*S≤W := Nat.mul_le_mul (Nat.le_add_left ..) grow
  have read {grid : ℕ} {rows : Counts G} (gpos : 0<grid) (small : grid≤4)
      (op : Optimal G c (interpret grid rows) ∧ OnGrid grid (interpret grid rows)) :
      OutputRegisters G c grid W rows := by
    obtain ⟨ok,row,load⟩ := output_registers c gpos small op
    exact ⟨ok,fun r mem => ⟨((row r mem).1).trans bound,((row r mem).2).trans bound⟩,
      fun part sub e => ⟨((load part sub e).1).trans bound,((load part sub e).2).trans bound⟩⟩
  exact ⟨(stages hn hm G c).mono base,read (by decide) (by decide) (RoundedBitSolver.general_spec hn hm G c),
    fun even => read (by decide) (by decide) (RoundedBitSolver.euler_spec hn hm G c even)⟩

/-- Read the objective of the computed paths and the label used by the same
solver. Both sides use the original capacities, including the quarter-grid
case in which the label was obtained on doubled capacities. -/
theorem objective_readouts (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) :
    let d := StrongSparseSpectrum.doubledTable (G := G) c
    RoundedObjective.Readout c 4 (RoundedBitSolver.general hn hm G c).val
      (RoundedGridReply.original hn hm d).1.val ∧
    ∀ even : InnerEuler G c,
      RoundedObjective.Readout c 2 (RoundedBitSolver.euler hn hm G c even).val
        (RoundedGridReply.original hn hm c).1.val := by
  dsimp only
  constructor
  · apply RoundedObjective.readout hn hm (by decide) (by decide)
      (RoundedBitSolver.general_spec hn hm G c).1
    apply RoundedObjective.minimum_of_doubled
    rw [← StrongSparseSpectrum.doubledTable_eq c]
    exact (RoundedGridReply.original_spec hn hm _).1
  · intro even
    exact RoundedObjective.readout hn hm (by decide) (by decide)
      (RoundedBitSolver.euler_spec hn hm G c even).1 (RoundedGridReply.original_spec hn hm c).1

open Lean Elab Command in
run_cmd do
  for name in #[``general, ``both_solvers, ``objective_readouts] do
    let ax ← collectAxioms name
    unless ax.all (#[``propext, ``Classical.choice, ``Quot.sound].contains) do
      throwError "Unexpected axioms in {name}: {ax}"

end Multiflow.DoubleClique.RoundedBitBounds
