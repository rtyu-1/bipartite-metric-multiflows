import Multiflow.Optimization.Pricing.DoubleCliqueMeasuredCapacityBasis
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueLaneClass

/-! All starting-frame arithmetic after parsing the physical route records:
positive-support thinning, spanning-axis completion, chart construction,
column encoding, and initialization of the scaled inverse and residues. -/
namespace Multiflow.DoubleClique.CapacityRays
open GeneratorAssembly AlgorithmArithmeticCG
variable {n m : ℕ} {G : Network n m}

def buildMeasured (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (den : ℕ) (ps : Counts G)
    (l : Fin G.nE → ℝ) (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps) = dualCost G c l) : Work (Start G c l G.nE) :=
  let b := measuredBasis c den ps l valid adm opt
  let out := measuredStart b.value euler
  ⟨out.value,b.ops+out.ops⟩

theorem initialize_work (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (den : ℕ) (ps : Counts G)
    (l : Fin G.nE → ℝ) (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps) = dualCost G c l) :
    let s := 1+G.nV+G.nE
    (buildMeasured c euler den ps l valid adm opt).ops ≤
    128*(ps.length+G.nE+1)*(G.nE+1)^3+180*s^4*(1+Nat.clog 2 s) :=
  Nat.add_le_add (measuredBasis_work ..) (measuredStart_work ..)

theorem initialize_sparse (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (den : ℕ) (ps : Counts G)
    (l : Fin G.nE → ℝ) (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps) = dualCost G c l)
    (size : ps.length ≤ LaneClass.count n m * G.nE) :
    let s := 1+G.nV+G.nE
    (buildMeasured c euler den ps l valid adm opt).ops ≤ 1100*s^4*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have e : G.nE+1≤s := by dsimp [s];omega
  have v : G.nV≤s := by dsimp [s];omega
  have term : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have lg {z : ℕ} (h : z≤s) : z.log2 ≤ Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_mono_right h).trans (Nat.log_le_clog 2 s)
  have ln := lg (z:=n) (by omega)
  have lm := lg (z:=m) (by omega)
  have classes : LaneClass.count n m ≤ 6*L := by
    dsimp only [LaneClass.count,OptimizedPricing.SparseNewton.k,L]; omega
  have count : ps.length+G.nE+1 ≤ 6*L*s+s := by
    have rows := size.trans (Nat.mul_le_mul classes (show G.nE≤s by omega))
    omega
  have raw := initialize_work c euler den ps l valid adm opt
  apply raw.trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 128 count) (Nat.pow_le_pow_left e 3)) _ |>.trans ?_)
  change 128*(6*L*s+s)*s^3+180*s^4*L ≤ 1100*s^4*L
  have pos : 0<L := by dsimp [L];omega
  have large : s^4 ≤ s^4*L := Nat.le_mul_of_pos_right _ pos
  nlinarith only [large,Nat.zero_le (s^4*L)]

end Multiflow.DoubleClique.CapacityRays
