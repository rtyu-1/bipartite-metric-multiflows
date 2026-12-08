import RoundedCertifiedOutput
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedPairingBounds
import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartReturnedRows
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedReturnedRows

/-! Return optimal paths on the sharp grid for every pair of nonempty
terminal groups. The integral two-pole construction tests pairings by
calling the same rounded LP oracle on each candidate graph. -/
namespace Multiflow.DoubleClique.RoundedSharpSpectrum

open Island Island.EdgePriceQuery GeneratorAssembly
open private StrongBackendDispatch.appendTerminal StrongBackendDispatch.unchanged
  from Multiflow.Algorithm.Recursion.DoubleCliqueStrongBackendDispatch

open private pack from RoundedCertifiedOutput
variable {n m : ℕ} {G : Network n m}

/-- A total oracle for the two-pole driver. The padding case supplies the
empty arities admitted by the polymorphic LP interface. -/
private def certificate (G : Network n m) (c : Fin G.nE → ℕ) :
    {a : Answer G // a.check c = true} := by
  if h : 0 < n ∧ 0 < m then
    exact RoundedOriginalSolver.certificate h.1 h.2 c
  else
    let left := StrongBackendDispatch.appendTerminal G
    let exchanged := swapParts left.network
    let right := StrongBackendDispatch.appendTerminal exchanged.network
    let out := RoundedOriginalSolver.certificate (G := right.network)
      (Nat.zero_lt_succ m) (Nat.zero_lt_succ n) c
    let r := StrongBackendDispatch.unchanged right c (fun _ => rfl) out.val out.property
    let s := StrongBackendDispatch.unchanged exchanged c (fun _ => rfl) r.val r.property
    exact StrongBackendDispatch.unchanged left c (fun _ => rfl) s.val s.property

def oracle : AlgorithmCorrect.LP := fun G c => (certificate G c).val

theorem checked : AlgorithmCorrect.Checked oracle := fun G c => (certificate G c).property

/-- The scalar queried by the recursive pairing test comes from the
rounded pricing and rounded phase-I certificate on that very graph. -/
theorem pairing_query {r : ℕ} (hr : 0 < r) (H : Network 2 r) (d : Fin H.nE → ℕ) :
    TwoSide.SmallPartScan.read (fun U b => oracle U b) H d =
      (RoundedOriginalSolver.certificate (by decide : 0 < 2) hr d).val.doubled := by
  simp only [TwoSide.SmallPartScan.read, oracle, certificate,
    dif_pos (And.intro (by decide : 0 < 2) hr)]

private theorem euler_length (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    (RoundedBitSolver.euler hn hm G c even).val.length ≤ 5*G.nE^2 :=
  RoundedOriginalSolver.finish_length (RoundedBitSolver.unit hn hm) c even
    (RoundedOriginalSolver.certificate hn hm c) (RoundedOriginalSolver.atLabel_length hn hm c _)

private theorem general_length (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) :
    (RoundedBitSolver.general hn hm G c).val.length ≤ 5*G.nE^2 := by
  let d := StrongSparseSpectrum.doubledTable (G := G) c
  have even : InnerEuler G d := by
    dsimp only [d]
    rw [StrongSparseSpectrum.doubledTable_eq]
    exact innerEuler_doubleCapacity c
  exact euler_length hn hm G d even

/-- Each row represents a path on original physical edges and its
multiplicity at the stated denominator. -/
abbrev Output (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) :=
  {ps : Counts G // (Optimal G c (interpret k ps) ∧ OnGrid k (interpret k ps)) ∧
    ps.length ≤ 5*G.nE^2}

def euler (hn : 0 < n) (hm : 0 < m) (G : Network n m) (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) : Output G c (denominators n m).1 := by
  by_cases small : min n m ≤ 2
  · have den : (denominators n m).1 = 1 := by
      simp [denominators,small]; split <;> rfl
    rw [den]
    let rows := SmallPartCapacity.solveEuler hn hm small oracle checked G c even
    exact ⟨rows.val,rows.property,(SmallPartCapacity.solveEuler_length hn hm small oracle checked G c even).trans (by omega)⟩
  · have den : (denominators n m).1 = 2 := by
      simp [denominators,small,show ¬ n+m≤3 by omega]
    rw [den]
    let rows := RoundedBitSolver.euler hn hm G c even
    exact ⟨rows.val,rows.property,euler_length hn hm G c even⟩

def general (hn : 0 < n) (hm : 0 < m) (G : Network n m) (c : Fin G.nE → ℕ) :
    Output G c (denominators n m).2 := by
  by_cases small : min n m ≤ 2
  · have den : (denominators n m).2 = (if n+m≤3 then 1 else 2) := by
      unfold denominators; split <;> simp [*,small]
    rw [den]
    let rows := SmallPartCapacity.solveGeneral hn hm small oracle checked G c
    exact ⟨rows.val,rows.property,(SmallPartCapacity.solveGeneral_length hn hm small oracle checked G c).trans (by omega)⟩
  · have den : (denominators n m).2 = 4 := by
      simp [denominators,small,show ¬ n+m≤3 by omega]
    rw [den]
    let rows := RoundedBitSolver.general hn hm G c
    exact ⟨rows.val,rows.property,general_length hn hm G c⟩

/-- The length in bits of returned weights, edge-load subtotals and
objective subtotals, read on the actual grid of the corresponding arity. -/
def OutputBits (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) (rows : Counts G) : Prop :=
  (∀ r ∈ rows, ∃ e, r.1.uses e ∧ r.2.size ≤ (c e).size + 2 ∧
    ((r.2:ℚ)/k).num.natAbs.size ≤ (c e).size + 2 ∧ ((r.2:ℚ)/k).den.size ≤ 3) ∧
  ∀ part : Counts G, part.Sublist rows →
    (∀ e, let a := RawPaths.loadUnits part e
      a.size ≤ (c e).size + 2 ∧ ((a:ℚ)/k).num.natAbs.size ≤ (c e).size + 2 ∧
      ((a:ℚ)/k).den.size ≤ 3) ∧
    (let a := RawPaths.rewardUnits part
     a.size ≤ PathBitSize.capacityBits c + 3 ∧
      ((a:ℚ)/k).num.natAbs.size ≤ PathBitSize.capacityBits c + 3 ∧ ((a:ℚ)/k).den.size ≤ 3)

private theorem output_bits (c : Fin G.nE → ℕ) {k : ℕ} (pos : 0 < k) (grid : k ≤ 4)
    (out : Output G c k) : OutputBits G c k out.val := by
  have feasible := out.property.1.1.1
  exact ⟨fun _ mem => PathBitSize.row_bits pos grid feasible mem,
    fun _ sub => ⟨PathBitSize.partial_load_bits pos grid feasible sub,
      PathBitSize.partial_reward_bits pos grid feasible sub⟩⟩

theorem returned_bits (hn : 0 < n) (hm : 0 < m) (G : Network n m) (c : Fin G.nE → ℕ) :
    OutputBits G c (denominators n m).2 (general hn hm G c).val ∧
    ∀ even : InnerEuler G c, OutputBits G c (denominators n m).1 (euler hn hm G c even).val := by
  have bounds : (0 < (denominators n m).1 ∧ (denominators n m).1 ≤ 4) ∧
      (0 < (denominators n m).2 ∧ (denominators n m).2 ≤ 4) := by
    unfold denominators
    split
    · decide
    · split <;> decide
  exact ⟨output_bits c bounds.2.1 bounds.2.2 (general hn hm G c),
    fun even => output_bits c bounds.1.1 bounds.1.2 (euler hn hm G c even)⟩

/-- Pack a sharp path table together with a minimizing label for the original capacities. -/
def certify {k : ℕ} (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (label : {f : Pinned G // f∈minimizers G c}) (rows : Output G c k) :
    RoundedCertifiedOutput.Solution G c k :=
  pack hn hm label.val label.property ⟨rows.val,rows.property.1⟩ rows.property.2

/-- On small groups the sharp path constructor and the rounded price search
supply the two certificates. On large groups one original solve returns both. -/
def eulerCertificate (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    RoundedCertifiedOutput.Solution G c (denominators n m).1 := by
  by_cases small : min n m≤2
  · exact certify hn hm c (OptimizedPricing.RoundedGridReply.original hn hm c).1 (euler hn hm G c even)
  · have den : (denominators n m).1=2 := by simp [denominators,small,show ¬n+m≤3 by omega]
    rw [den]
    exact RoundedCertifiedOutput.euler hn hm c even

def generalCertificate (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :
    RoundedCertifiedOutput.Solution G c (denominators n m).2 := by
  by_cases small : min n m≤2
  · exact certify hn hm c (OptimizedPricing.RoundedGridReply.original hn hm c).1 (general hn hm G c)
  · have den : (denominators n m).2=4 := by simp [denominators,small,show ¬n+m≤3 by omega]
    rw [den]
    exact RoundedCertifiedOutput.general hn hm c

private theorem rows_cast {k j : ℕ} {c : Fin G.nE→ℕ} (h : k=j)
    (hs : RoundedCertifiedOutput.Solution G c k=RoundedCertifiedOutput.Solution G c j)
    (hp : Output G c k=Output G c j)
    (out : RoundedCertifiedOutput.Solution G c j) (ps : Output G c j) (same : out.rows=ps.val) :
    (hs.mpr out).rows=(hp.mpr ps).val := by
  subst k
  exact same

theorem certificate_rows (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :
    (generalCertificate hn hm G c).rows=(general hn hm G c).val ∧
      ∀ even : InnerEuler G c, (eulerCertificate hn hm G c even).rows=(euler hn hm G c even).val := by
  by_cases sm : min n m≤2
  · exact ⟨by simp [generalCertificate,sm,certify,pack],
      fun even => by simp [eulerCertificate,sm,certify,pack]⟩
  · have den : (denominators n m)=(2,4) := by simp [denominators,sm,show ¬n+m≤3 by omega]
    constructor
    · simp only [generalCertificate,general,dif_neg sm]
      apply rows_cast (congrArg Prod.snd den) _ _
      exact RoundedCertifiedOutput.general_rows hn hm c
    · intro even
      simp only [eulerCertificate,euler,dif_neg sm]
      apply rows_cast (congrArg Prod.fst den) _ _
      exact RoundedCertifiedOutput.euler_rows hn hm c even

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``euler, ``general, ``pairing_query, ``returned_bits, ``certificate_rows,
      ``RoundedPairingBounds.generated_pairings] do
    let ax ← collectAxioms name
    unless ax.all allowed.contains do
      throwError "Unexpected axioms in {name}: {ax}"

end Multiflow.DoubleClique.RoundedSharpSpectrum
