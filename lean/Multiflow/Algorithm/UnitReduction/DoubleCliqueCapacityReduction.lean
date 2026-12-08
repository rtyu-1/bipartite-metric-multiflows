import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityStart
import Multiflow.Algorithm.Recursion.DoubleCliqueMeasuredStart
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueFrameSolver
import Multiflow.Algorithm.PathRecovery.DoubleCliquePositiveCounts
import Multiflow.Algorithm.Certificates.DoubleCliqueOutputCheck
import Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork

/-! A checked arbitrary-denominator fractional optimum and a solver for small
Eulerian capacities suffice on every physical network. The parity chart,
basis completion, integral generators, tails, and output are computed here. -/
namespace Multiflow.DoubleClique.CapacityReduction

open GeneratorAssembly GeneratorCore CapacityRays
variable {n m k : ℕ} {G : Network n m}

/-- The numerical part of a fractional primal/dual answer. -/
structure Fractional (G : Network n m) where
  pathDen : ℕ
  paths : List RawPaths.Record
  dualDen : ℕ
  lengths : Fin G.nE → ℕ

def Fractional.check (a : Fractional G) (c : Fin G.nE → ℕ) :=
  OutputCheck.check G c a.pathDen a.paths a.dualDen a.lengths

def Fractional.price (a : Fractional G) (e : Fin G.nE) : ℝ := ((a.lengths e : ℚ) / a.dualDen : ℚ)

private theorem price_eq (a : Fractional G) : a.price = fun e => (a.lengths e : ℝ)/a.dualDen := by
  funext e
  simp [Fractional.price]

private def finishStart (c : Fin G.nE → ℕ) (euler : InnerEuler G c)
    (a : Fractional G) (checked : a.check c = true)
    (rows : Option (Counts G)) (eq : rows = RawPaths.parse G a.paths) :
    AlgorithmArithmeticCG.Work (Start G c a.price G.nE) :=
  match rows with
  | none => False.elim (by
      obtain ⟨ps,h,_⟩ := OutputCheck.check_primal_dual G c _ _ _ _ checked
      rw [←eq] at h; contradiction)
  | some ps =>
    have spec : Feasible G c (interpret a.pathDen ps) ∧ Admissible G a.price ∧
        value (interpret a.pathDen ps) = dualCost G c a.price := by
      obtain ⟨qs,hq,_,sol⟩ := OutputCheck.check_primal_dual G c _ _ _ _ checked
      rw [←eq] at hq
      obtain rfl := Option.some.inj hq
      simpa only [price_eq] using sol
    buildMeasured c euler a.pathDen ps _ spec.1 spec.2.1 spec.2.2

/-- The checked numerical records are decoded once. The two counters distinguish
the raw path decoder from all subsequent basis and frame arithmetic. -/
structure FrameReport (α : Type) where
  value : α
  parseOps : ℕ
  initOps : ℕ

def FrameReport.ops {α : Type} (r : FrameReport α) : ℕ := r.parseOps+r.initOps

def frameReport (c : Fin G.nE → ℕ) (euler : InnerEuler G c)
    (a : Fractional G) (checked : a.check c = true) : FrameReport (Start G c a.price G.nE) :=
  let parsed := RawParseWork.parseWithWork G a.paths
  let init := finishStart c euler a checked parsed.value (RawParseWork.parse_spec G a.paths).1
  ⟨init.value,parsed.ops,init.ops⟩

/-- Starting-frame arithmetic after parsing, projected from the shared execution. -/
def frameSetup (c : Fin G.nE → ℕ) (euler : InnerEuler G c)
    (a : Fractional G) (checked : a.check c = true) :
    AlgorithmArithmeticCG.Work (Start G c a.price G.nE) :=
  let r := frameReport c euler a checked
  ⟨r.value,r.initOps⟩

private def frame (c : Fin G.nE → ℕ) (euler : InnerEuler G c)
    (a : Fractional G) (checked : a.check c = true) : Start G c a.price G.nE :=
  (frameSetup c euler a checked).value

private theorem finishStart_sparse (c : Fin G.nE → ℕ) (euler : InnerEuler G c)
    (a : Fractional G) (checked : a.check c=true)
    (rows : Option (Counts G)) (eq : rows = RawPaths.parse G a.paths)
    (size : a.paths.length ≤ LaneClass.count n m * G.nE) :
    let s := 1+G.nV+G.nE
    (finishStart c euler a checked rows eq).ops ≤ 1100*s^4*(1+Nat.clog 2 s) := by
  cases rows with
  | none =>
    obtain ⟨ps,yes,_⟩ := OutputCheck.check_primal_dual G c _ _ _ _ checked
    rw [←eq] at yes
    contradiction
  | some ps =>
    apply initialize_sparse
    rw [←RawPaths.parse_render _ eq.symm,List.length_map] at size
    exact size

theorem frameSetup_sparse (c : Fin G.nE → ℕ) (euler : InnerEuler G c)
    (a : Fractional G) (checked : a.check c=true)
    (size : a.paths.length ≤ LaneClass.count n m * G.nE) :
    let s := 1+G.nV+G.nE
    (frameSetup c euler a checked).ops ≤ 1100*s^4*(1+Nat.clog 2 s) :=
  finishStart_sparse c euler a checked _ (RawParseWork.parse_spec G a.paths).1 size

/-- Arithmetic on the single parse and initialization run, including every
accepted raw row of the supplied sparse certificate. -/
theorem frameReport_sparse (c : Fin G.nE → ℕ) (euler : InnerEuler G c)
    (a : Fractional G) (checked : a.check c=true)
    (size : a.paths.length ≤ LaneClass.count n m * G.nE) :
    let s := 1+G.nV+G.nE
    (frameReport c euler a checked).ops ≤ 1209*s^4*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have sv : G.nV+1≤s := by dsimp [s]; omega
  have se : G.nE≤s := by dsimp [s]; omega
  have sp : 0<s := by dsimp [s]; omega
  have lp : 0<L := by dsimp [L]; omega
  have term : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have lg {z : ℕ} (h : z≤s) : z.log2≤Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_mono_right h).trans (Nat.log_le_clog 2 s)
  have ln := lg (z:=n) (by omega)
  have lm := lg (z:=m) (by omega)
  have cls : LaneClass.count n m≤6*L := by dsimp [LaneClass.count,OptimizedPricing.SparseNewton.k,L]; omega
  obtain ⟨ps,accepted,_⟩ := OutputCheck.check_primal_dual G c _ _ _ _ checked
  have scan := (RawParseWork.parse_accepted G accepted).trans (Nat.add_le_add (show G.nV≤s by omega)
    (Nat.mul_le_mul (size.trans (Nat.mul_le_mul cls se)) (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left sv 2))))
  have s3 : s^3≤s^4 := Nat.pow_le_pow_right sp (by decide)
  have sv4 : s≤s^4*L := (show s≤s^4 by simpa using Nat.pow_le_pow_right sp (by decide : 1≤4)).trans
    (Nat.le_mul_of_pos_right _ lp)
  have bill : (RawParseWork.parseWithWork G a.paths).ops≤109*s^4*L := scan.trans (by
    nlinarith only [sv4,Nat.mul_le_mul_right L s3])
  have init := frameSetup_sparse c euler a checked size
  exact (Nat.add_le_add bill init).trans_eq (by dsimp [s,L]; ring)

/-- Reduce an arbitrary Eulerian capacity vector to bounded Eulerian problems,
and return grid counts in original physical edge IDs. -/
def solveEuler (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (hk : 0 < k)
    (a : Fractional G) (ok : a.check c = true) (leaf : BoundedSolver G k) :
    {ps : Counts G // Optimal G c (interpret k ps) ∧ OnGrid k (interpret k ps)} :=
  let S := frame c euler a ok
  have adm : Admissible G a.price := by
    obtain ⟨_,_,_,_,h,_⟩ := OutputCheck.check_primal_dual G c _ _ _ _ ok
    simpa only [price_eq] using h
  let ps := FrameSolver.solve S adm hk leaf
  ⟨RawPaths.positiveCounts ps, RawPaths.positiveCounts_optimal (FrameSolver.solve_correct S adm hk leaf).1,
    grid_interpret _ hk _⟩

theorem render_roundtrip (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (hk : 0 < k)
    (a : Fractional G) (ok : a.check c = true) (leaf : BoundedSolver G k) :
    let ps := (solveEuler c euler hk a ok leaf).val
    RawPaths.parse G (ps.map RawPaths.render) = some ps :=
  RawPaths.parse_positiveCounts _

/-- On arbitrary capacities use the same bounded Euler callback at scale k.
The initial rational certificate is for the doubled capacity vector. -/
def solveGeneral (c : Fin G.nE → ℕ) (hk : 0 < k) (a : Fractional G)
    (ok : a.check (doubleCapacity (G:=G) c) = true) (leaf : BoundedSolver G k) :
    {ps : Counts G // Optimal G c (interpret (2*k) ps) ∧ OnGrid (2*k) (interpret (2*k) ps)} :=
  let ans := solveEuler (doubleCapacity (G:=G) c) (innerEuler_doubleCapacity c) hk a ok leaf
  ⟨ans.val, from_doubled k hk c ans.val ans.property.1⟩

end Multiflow.DoubleClique.CapacityReduction
