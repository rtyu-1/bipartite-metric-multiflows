import Multiflow.Complexity.Rounding.DoubleCliqueSignReader
import Multiflow.Optimization.Rounding.DoubleCliqueRepairRound

/-! Eliminate the signed-anchor, column-reader and correction subroutines
from nonnegative feasibility for an integral equality system. -/
namespace Multiflow.DoubleClique.StrongFeasibility
open Matrix KernelSnap SignProtection AlgorithmArithmeticCG
variable {E d : ℕ}

/-- One integer scale pays for the protected-column reader, the Hoffman
correction and the exact projection back to the equation kernel. -/
def scale (E d M : ℕ) : ℕ :=
  let B := M+1
  1+d*SignReader.height E d B+
    d*((E+1).factorial*((E+1)*B^2+1)^(E+1))+KernelSnap.factor E B

/-- Recover a nonnegative point in the same affine fiber as the given signed
anchor. A nonnegative solution occurs only in the proof argument. -/
def solve (C : ZMatrix E d) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (x : Fin d → ℚ)
    (feasible : ∃ z, (rational C).mulVec x = (rational C).mulVec z ∧ ∀ i, 0 ≤ z i) :
    Answer (rational C) ((rational C).mulVec x) d := by
  let B := M+1
  let K := scale E d M
  let H := SignReader.height E d B
  have bounded (e j) : |C e j| ≤ B := (small e j).trans (by exact_mod_cast Nat.le_succ M)
  have positive : 0<K := by dsimp [K,scale]; omega
  have rebase : 1+d*H ≤ K := by dsimp [K,scale,H,B]; omega
  have hoff : d*((E+1).factorial*((E+1)*B^2+1)^(E+1)) ≤ K := by dsimp [K,scale,B]; omega
  have snap : KernelSnap.factor E B ≤ K := by dsimp [K,scale,B]; omega
  refine SignProtection.solve (rational C) K H (Nat.cast_nonneg _)
    (by exact_mod_cast rebase) (fun I => SignReader.build C I B bounded) x (fun I a aff err =>
      (RepairRound.run C B K (by dsimp [B]; omega) bounded positive hoff snap I a err ?_).value)
  obtain ⟨z,eq,nn⟩ := feasible
  exact ⟨z,aff.trans eq,fun i _ => nn i⟩

/-- Compute the signed anchor by exact projection on independent columns
before running sign protection. The input is the coefficient matrix and
right-hand side, with no prescribed basis, anchor or executable oracle. -/
def solveRhs (C : ZMatrix E d) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (b : Fin E → ℚ)
    (feasible : ∃ z, (rational C).mulVec z = b ∧ ∀ i, 0 ≤ z i) :
    Answer (rational C) b d := by
  let input := Vector.ofFn b
  let anchor := SignReader.signedAnchor C (coordinates input)
  let x := coordinates anchor.value
  have read : coordinates input = b := funext fun i => Vector.getElem_ofFn i.isLt
  have image : ∃ z, (rational C).mulVec z = coordinates input := by
    obtain ⟨z,h,_⟩ := feasible
    exact ⟨z,h.trans read.symm⟩
  have exactX : (rational C).mulVec x = b := (SignReader.signedAnchor_spec C M small _ image).trans read
  let out := solve C M small x (by
    obtain ⟨z,h,nn⟩ := feasible
    exact ⟨z,exactX.trans h.symm,nn⟩)
  exact ⟨out.point,out.affine.trans exactX,out.nonnegative,out.rounds,out.rounds_le⟩

theorem solveRhs_spec (C : ZMatrix E d) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (b : Fin E → ℚ)
    (feasible : ∃ z, (rational C).mulVec z = b ∧ ∀ i, 0 ≤ z i) :
    let result := solveRhs C M small b feasible
    (rational C).mulVec result.point = b ∧ (∀ i, 0 ≤ result.point i) ∧ result.rounds ≤ d :=
  ⟨(solveRhs C M small b feasible).affine,(solveRhs C M small b feasible).nonnegative,
    (solveRhs C M small b feasible).rounds_le⟩

/-- Read the maximum entry magnitude directly, including empty dimensions. -/
def maxEntry (C : ZMatrix E d) : ℕ :=
  Finset.univ.sup fun e => Finset.univ.sup fun j => (C e j).natAbs

theorem entry_le (C : ZMatrix E d) (e j) : |C e j| ≤ (maxEntry C : ℤ) := by
  have h : (C e j).natAbs ≤ maxEntry C :=
    (Finset.le_sup (f:=fun j => (C e j).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun e => Finset.univ.sup fun j => (C e j).natAbs) (Finset.mem_univ e))
  rw [←Int.natCast_natAbs]
  exact_mod_cast h

/-- Numerical inputs are just the original integer matrix and right-hand
side. The feasibility witness is erased by the compiler. -/
def feasiblePoint (C : ZMatrix E d) (b : Fin E → ℚ)
    (feasible : ∃ z, (rational C).mulVec z=b ∧ ∀ i, 0 ≤ z i) :
    Answer (rational C) b d := solveRhs C (maxEntry C) (entry_le C) b feasible

end Multiflow.DoubleClique.StrongFeasibility
