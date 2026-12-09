import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityRayStock
import Multiflow.Algorithm.Certificates.DoubleCliqueReserveCore
import Mathlib.Data.Nat.GCD.Basic

/-! An individual cone generator and the physical bounded problem sent to the
Euler solver. Spare-capacity rays contribute to capacities but not to paths. -/
namespace Multiflow.DoubleClique.GeneratorCore

open GeneratorAssembly CapacityRays SimpleQueryCount
variable {n m : ℕ} {G : Network n m}

def commonDen : List (Route G × ℚ) → ℕ
  | [] => 1
  | a :: rows => a.2.den.lcm (commonDen rows)

theorem commonDen_pos (rows : List (Route G × ℚ)) : 0 < commonDen rows := by
  induction rows with
  | nil => exact Nat.zero_lt_one
  | cons a rows ih => exact Nat.lcm_pos a.2.den_pos ih

private theorem den_dvd {a : Route G × ℚ} {rows : List (Route G × ℚ)} (mem : a ∈ rows) :
    a.2.den ∣ commonDen rows := by
  induction rows with
  | nil => simp at mem
  | cons b rows ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (ih h).trans (Nat.dvd_lcm_right _ _)

def counts (rows : List (Route G × ℚ)) : Counts G :=
  rows.map fun a => (a.1, a.2.num.natAbs * (commonDen rows / a.2.den))

private theorem weight_eq (q : ℚ) (d : ℕ) (hd : 0 < d) (nn : 0 ≤ q) (dvd : q.den ∣ d) :
    ((q.num.natAbs * (d / q.den) : ℕ) : ℝ)/d = (q : ℝ) := by
  have h : ((d / q.den : ℕ) : ℝ) * (q.den : ℝ) = (d : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel dvd
  have hn : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    have hi := congrArg (fun x : ℤ => (x : ℝ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr nn))
    simpa only [Int.cast_natCast] using hi
  rw [Nat.cast_mul, hn, Rat.cast_def, div_eq_div_iff (by exact_mod_cast hd.ne')
    (by exact_mod_cast q.den_nz : (q.den:ℝ) ≠ 0), mul_assoc, h]

theorem interpret_counts (rows : List (Route G × ℚ)) (nn : ∀ z ∈ rows, 0 ≤ z.2) :
    interpret (commonDen rows) (counts rows) = rows.map fun a => (a.1, (a.2 : ℝ)) := by
  simp only [interpret,counts,List.map_map]
  apply List.map_congr_left
  intro a ha
  exact Prod.ext rfl (weight_eq _ _ (commonDen_pos _) (nn a ha) (den_dvd ha))

/-- The positive physical generator data produced by lattice descent. -/
structure Piece (G : Network n m) (l : Fin G.nE → ℝ) where
  capacity : Fin G.nE → ℕ
  euler : InnerEuler G capacity
  rays : Pool G
  sparse : rays.length ≤ G.nE
  nonnegative : ∀ z ∈ rays, 0 ≤ z.2
  represented_eq : ∀ e, represented rays e = capacity e
  tight : ∀ z ∈ rays, 0 < z.2 → z.1.Tight l

variable {l : Fin G.nE → ℝ}

def Piece.den (g : Piece G l) := commonDen (rationalStock g.rays)
def Piece.paths (g : Piece G l) := counts (rationalStock g.rays)

theorem Piece.stock_eq (g : Piece G l) : interpret g.den g.paths = stock g.rays := by
  apply interpret_counts
  intro z hz
  have h := stock_nonnegative g.rays g.nonnegative (z.1,(z.2:ℝ)) (List.mem_map.mpr ⟨z,hz,rfl⟩)
  change (0:ℝ) ≤ (z.2:ℝ) at h
  exact_mod_cast h

theorem Piece.optimal (g : Piece G l) (adm : Admissible G l) :
    Optimal G g.capacity (interpret g.den g.paths) ∧ value (interpret g.den g.paths) = dualCost G g.capacity l := by
  rw [g.stock_eq]
  exact stock_optimal _ _ _ g.nonnegative g.represented_eq adm g.tight

/-- Only a generator capacity is inspected for parity here. -/
def Piece.parity (g : Piece G l) (e : Fin G.nE) : Fin 2 :=
  ⟨ReserveCore.available g.capacity g.den g.paths e % 2, Nat.mod_lt _ (by decide)⟩

def Piece.residual (g : Piece G l) : Fin G.nE → ℕ :=
  ReserveCore.core g.den g.paths g.parity

theorem Piece.residual_spec (g : Piece G l) (adm : Admissible G l) :
    Optimal G g.residual (interpret g.den (ReserveCore.tails g.den g.paths)) ∧
    InnerEuler G g.residual ∧ (∀ e, g.residual e ≤ G.nE+1) ∧
    (∀ v, degree G g.residual v ≤ 4*G.nE) :=
  ReserveCore.core_spec (commonDen_pos _) (g.optimal adm).1 g.euler
    (by simpa [Piece.paths, counts] using (stock_count g.rays).trans g.sparse) g.parity (fun _ => rfl)

/-- The callback sees only a bounded inner-Eulerian instance. -/
abbrev BoundedSolver (G : Network n m) (k : ℕ) :=
  (b : Fin G.nE → ℕ) → InnerEuler G b → (∀ e, b e ≤ G.nE+1) → (∀ v, degree G b v ≤ 4*G.nE) →
    {a : Counts G // Optimal G b (interpret k a)}

private theorem zero_reward (ps : Counts G) (h : ∀ a ∈ ps, a.2 = 0) :
    RawPaths.rewardUnits ps = 0 := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (.tail _ hb))
    change dist a.1.src a.1.dst * a.2 + RawPaths.rewardUnits ps = 0
    simp [ha,ht]

/-- An integral generator already attains its best value with the reserved
paths. In this case no bounded-solver call is made, even if a slack edge
has odd unused capacity. -/
private def Piece.solveTail (g : Piece G l) (adm : Admissible G l) (k : ℕ)
    (leaf : BoundedSolver G k) : {a : Counts G // Optimal G g.residual (interpret k a)} :=
  let spec := g.residual_spec adm
  if test : (ReserveCore.tails g.den g.paths).all (fun a => a.2 == 0) then
    ⟨[], by
      refine ⟨⟨by simp [interpret], by simp [interpret,load]⟩, fun H hH => ?_⟩
      have upper := spec.1.2 H hH
      rw [RawPaths.value_interpret, zero_reward _ (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp test a ha))] at upper
      simpa [value,interpret] using upper⟩
  else leaf g.residual spec.2.1 spec.2.2.1 spec.2.2.2

def Piece.solve (g : Piece G l) (adm : Admissible G l) (k : ℕ) (hk : 0 < k)
    (solver : BoundedSolver G k) : {a : Counts G // Optimal G g.capacity (interpret k a) ∧ OnGrid k (interpret k a)} :=
  let a := g.solveTail adm k solver
  ⟨ReserveCore.restore g.den k g.paths a.val,
    ReserveCore.restore_correct (commonDen_pos _) hk (g.optimal adm).1 g.parity (fun _ => rfl) a.property⟩

end Multiflow.DoubleClique.GeneratorCore
