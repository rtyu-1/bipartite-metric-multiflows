import RoundedBitWork
import RoundedSharpSpectrum
import Multiflow.Complexity.Arithmetic.DoubleCliqueSharpArityWork
import Multiflow.Algorithm.LineMetrics.DoubleCliqueSharpLineWork
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPole
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedDualOutput

/-! The small denominator and the arithmetic charge are attached to the same
returned table. The line case rounds the half table produced in this call. -/
namespace Multiflow.DoubleClique.RoundedSharpWork
open Island GeneratorAssembly GeneratorChannels SharpArityWork
open SharpPaddingWork (Output)
open AlgorithmArithmeticSparse (Work)
variable {n m : ℕ}

private def eulerReq : Requirement := fun G c => InnerEuler G c
private def anyReq : Requirement := fun _ _ => True

private def pairEuler : PairSolver (@eulerReq) 1 RoundedTwoPole.coefficient := by
  intro r hr H b even N room
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let ans := RoundedTwoPole.euler H b even
  have short := RoundedTwoPole.euler_rows H b even
  have fee := RoundedTwoPole.euler_work H b even
  exact ⟨⟨⟨ans.value.val,ans.value.property,short.trans (by omega)⟩,ans.ops⟩,
    fee.trans (Nat.mul_le_mul_left _ (rate_mono room))⟩

private def pairGeneral : PairSolver (@anyReq) 2 RoundedTwoPole.coefficient := by
  intro r hr H b _ N room
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let ans := RoundedTwoPole.general H b
  have short := RoundedTwoPole.general_rows H b
  have fee := RoundedTwoPole.general_work H b
  exact ⟨⟨⟨ans.value.val,ans.value.property,short.trans (by omega)⟩,ans.ops⟩,
    fee.trans (Nat.mul_le_mul_left _ (rate_mono room))⟩

def smallEuler (hn : 0<n) (hm : 0<m) (small : min n m≤2) (G : Network n m) (c : Fin G.nE→ℕ)
    (even : InnerEuler G c) :=
  solveSmall (@eulerReq) (fun D b h => D.innerEuler b h) (@pairEuler) (by decide)
    hn hm small G c even

def smallHalf (hn : 0<n) (hm : 0<m) (small : min n m≤2) (G : Network n m) (c : Fin G.nE→ℕ) :=
  solveSmall (@anyReq) (fun _ _ _ => trivial) (@pairGeneral) (by decide) hn hm small G c trivial

private def broad := GeneratorUnitRate.coefficient RoundedMixed.unitCoefficient 6 + RoundedSolveWork.coefficient + 1
private def narrow := RoundedTwoPole.coefficient+51+51
def pathCoefficient := broad+narrow+180

private def fit {G : Network n m} {c : Fin G.nE→ℕ} {k A B N : ℕ} (h : A≤B) (x : Paid G c k A N) : Paid G c k B N :=
  ⟨x.val,x.property.trans (Nat.mul_le_mul_right _ h)⟩

def eulerRows (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    Paid G c (denominators n m).1 pathCoefficient (inputSize G+1) := by
  by_cases small : min n m≤2
  · have den : (denominators n m).1=1 := by simp [denominators,small]; split <;> rfl
    rw [den]
    exact fit (A:=narrow) (by unfold pathCoefficient; omega) (smallEuler hn hm small G c even)
  · have den : (denominators n m).1=2 := by simp [denominators,small,show ¬n+m≤3 by omega]
    rw [den]
    let ans := RoundedSolveWork.euler hn hm (RoundedBitSolver.unit hn hm) c even
    have checked := RoundedBitWork.euler_total hn hm c even
    have eq := checked.1
    have fee := checked.2
    have short : ans.answer.val.length≤5*G.nE^2 := by
      rw [show ans.answer=_ from eq,←RoundedCertifiedOutput.euler_rows hn hm c even]
      exact (RoundedCertifiedOutput.euler hn hm c even).short
    refine fit (A:=broad) (by unfold pathCoefficient; omega) ⟨⟨⟨ans.answer.val,ans.answer.property,short⟩,ans.recorded⟩,?_⟩
    exact fee.trans (Nat.mul_le_mul_left _ (rate_mono (Nat.le_succ (inputSize G))))

def generalRows (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :
    Paid G c (denominators n m).2 pathCoefficient (inputSize G+1) := by
  by_cases small : min n m≤2
  · have den : (denominators n m).2=(if n+m≤3 then 1 else 2) := by
      unfold denominators; split <;> simp [*,small]
    rw [den]
    let half := smallHalf hn hm small G c
    by_cases line : n+m≤3
    · rw [if_pos line]
      let ps := half.val.value
      let out := LineFlow.roundCountsWithWork hn hm line ps.val c ps.property.1.1
      have len := LineFlow.roundCountsWithWork_length hn hm line ps.val c ps.property.1.1
      have smallRows : out.value.val.length≤5*G.nE^2 := len.trans (by nlinarith [Nat.le_mul_self G.nE])
      let N := inputSize G+1
      have s : 1+G.nV+G.nE≤N := by dsimp [N,inputSize]; omega
      have fee := (LineFlow.roundCountsWithWork_bound hn hm line ps.val c ps.property.1.1 ps.property.2).trans
        (Nat.mul_le_mul_left 180 ((Nat.pow_le_pow_left s 4).trans (quartic N)))
      refine fit (A:=narrow+180) (by unfold pathCoefficient; omega)
        ⟨⟨⟨out.value.val,out.value.property,smallRows⟩,half.val.ops+out.ops⟩,?_⟩
      exact (Nat.add_le_add half.property fee).trans_eq (Nat.add_mul narrow 180 (rate N)).symm
    · rw [if_neg line]
      exact fit (A:=narrow) (by unfold pathCoefficient; omega) half
  · have den : (denominators n m).2=4 := by simp [denominators,small,show ¬n+m≤3 by omega]
    rw [den]
    let ans := RoundedSolveWork.general hn hm (RoundedBitSolver.unit hn hm) c
    have checked := RoundedBitWork.general_total hn hm c
    have eq := checked.1
    have fee := checked.2
    have short : ans.answer.val.length≤5*G.nE^2 := by
      rw [show ans.answer=_ from eq,←RoundedCertifiedOutput.general_rows hn hm c]
      exact (RoundedCertifiedOutput.general hn hm c).short
    refine fit (A:=broad) (by unfold pathCoefficient; omega) ⟨⟨⟨ans.answer.val,ans.answer.property,short⟩,ans.recorded⟩,?_⟩
    exact fee.trans (Nat.mul_le_mul_left _ (rate_mono (Nat.le_succ (inputSize G))))

open Island.EdgePriceQuery in
private def pack {G : Network n m} {c : Fin G.nE→ℕ} {k : ℕ} (hn : 0<n) (hm : 0<m)
    (out : Output G c k) (f : {f : Pinned G // f∈minimizers G c}) (lengths : Vector ℕ G.nE)
    (read : ∀ e : Fin G.nE, lengths[e]=edgeLength f.val e) : RoundedCertifiedOutput.Solution G c k := by
  have same : (fun e : Fin G.nE => (lengths[e]:ℝ)/2) = lengthOf (G:=G) f.val.val := by
    funext e; rw [read]; rfl
  refine ⟨out.val,lengths,out.property.1.1,out.property.1.2,out.property.2,?_,?_,?_⟩
  · intro e; rw [read]; exact edgeLength_le_four f.val e
  · rw [same]; exact pinned_admissible f.val.val f.val.property
  · rw [same]; exact tight_at_minimizer c (pinned_minmax G hn hm) out.property.1.1 f.property

def coefficient := pathCoefficient+RoundedDualOutput.coefficient

private def finish {G : Network n m} {c : Fin G.nE→ℕ} {k : ℕ} (hn : 0<n) (hm : 0<m)
    (out : Paid G c k pathCoefficient (inputSize G+1)) :
    Work (RoundedCertifiedOutput.Solution G c k) :=
  let prices := RoundedDualOutput.solve hn hm c
  ⟨pack hn hm out.val.value prices.value.2 prices.value.1 (RoundedDualOutput.solve_lengths hn hm c),
    out.val.ops+prices.ops⟩

def euler (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :=
  finish hn hm (eulerRows hn hm G c even)

def general (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :=
  finish hn hm (generalRows hn hm G c)

private theorem finish_ops {G : Network n m} {c : Fin G.nE→ℕ} {k : ℕ} (hn : 0<n) (hm : 0<m)
    (out : Paid G c k pathCoefficient (inputSize G+1)) :
    (finish hn hm out).ops ≤ coefficient*rate (inputSize G+1) :=
  (Nat.add_le_add out.property (RoundedDualOutput.solve_work hn hm c)).trans_eq
    (Nat.add_mul pathCoefficient RoundedDualOutput.coefficient (rate _)).symm

theorem euler_work (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    (euler hn hm G c even).ops≤coefficient*rate (inputSize G+1) :=
  finish_ops hn hm _

theorem general_work (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :
    (general hn hm G c).ops≤coefficient*rate (inputSize G+1) :=
  finish_ops hn hm _

/-- Both returned certificates use their arity's grid, in the same run whose
work is bounded. A path count, a capacity subtotal and the dual coordinates
are all measured in the physical units of the original graph. -/
structure Certified {G : Network n m} (c : Fin G.nE→ℕ) {k : ℕ}
    (r : Work (RoundedCertifiedOutput.Solution G c k)) : Prop where
  work : r.ops≤coefficient*rate (inputSize G+1)
  optimal : Optimal G c (interpret k r.value.rows)
  grid : OnGrid k (interpret k r.value.rows)
  paths : r.value.rows.length≤5*G.nE^2
  lengths : ∀ e : Fin G.nE, r.value.twiceLength.get e≤4
  feasibleDual : Admissible G (fun e => (r.value.twiceLength.get e:ℝ)/2)
  minmax : value (interpret k r.value.rows)=dualCost G c (fun e => (r.value.twiceLength.get e:ℝ)/2)
  weightBits : RoundedSharpSpectrum.OutputBits G c k r.value.rows

open private RoundedSharpSpectrum.output_bits from RoundedSharpSpectrum in
private theorem certified {G : Network n m} {c : Fin G.nE→ℕ} {k : ℕ} (r : Work (RoundedCertifiedOutput.Solution G c k))
    (pos : 0<k) (grid : k≤4) (paid : r.ops≤coefficient*rate (inputSize G+1)) : Certified c r :=
  ⟨paid,r.value.optimal,r.value.grid,r.value.short,r.value.smallLength,r.value.admissible,r.value.tight,
    RoundedSharpSpectrum.output_bits c pos grid ⟨r.value.rows,⟨r.value.optimal,r.value.grid⟩,r.value.short⟩⟩

theorem both (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :
    Certified c (general hn hm G c) ∧ ∀ even : InnerEuler G c, Certified c (euler hn hm G c even) := by
  have grids : (0<(denominators n m).1 ∧ (denominators n m).1≤4) ∧ (0<(denominators n m).2 ∧ (denominators n m).2≤4) := by
    unfold denominators
    split
    · decide
    · split <;> decide
  exact ⟨certified _ grids.2.1 grids.2.2 (general_work hn hm G c),
    fun even => certified _ grids.1.1 grids.1.2 (euler_work hn hm G c even)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``both,``euler,``general,``euler_work,``general_work] do
    let ax ← collectAxioms decl
    unless ax.all (#[``propext, ``Classical.choice, ``Quot.sound].contains) do
      throwError "Unexpected axioms in {decl}: {ax}"

end Multiflow.DoubleClique.RoundedSharpWork
