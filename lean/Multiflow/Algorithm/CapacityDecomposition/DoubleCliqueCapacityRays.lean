import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
import Multiflow.Model.Duality.DoubleCliquePrice
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin

/-! Build the tight capacity cone from a rational physical optimum. Path
columns use their edge IDs, slack columns are twice a single edge so they
belong to the inner-Euler lattice. No numerical expansion of the input. -/
namespace Multiflow.DoubleClique.CapacityRays

open GeneratorAssembly
variable {n m : ℕ} {G : Network n m}

inductive Ray (G : Network n m)
  | path (p : Route G)
  | slack (e : Fin G.nE)

/-- Entries of the physical integer matrix. -/
def Ray.column : Ray G → Fin G.nE → ℕ
  | .path p, e => if p.uses e then 1 else 0
  | .slack j, e => if j = e then 2 else 0

def Ray.Tight (l : Fin G.nE → ℝ) : Ray G → Prop
  | .path p => pathLength l p = (dist p.src p.dst : ℝ)
  | .slack e => l e = 0

abbrev Pool (G : Network n m) := List (Ray G × ℚ)

def represented (rows : Pool G) (e : Fin G.nE) : ℚ :=
  (rows.map (fun z => z.2 * (z.1.column e : ℚ))).sum

def pathRows (den : ℕ) (ps : Counts G) : Pool G :=
  ps.map fun z => (.path z.1, (z.2 : ℚ)/den)

def slackAmount (c : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) (e : Fin G.nE) : ℚ :=
  ((c e : ℚ) - (RawPaths.loadUnits ps e : ℚ)/den)/2

def pool (c : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) : Pool G :=
  pathRows den ps ++ (List.finRange G.nE).map (fun e => (.slack e,slackAmount c den ps e))

theorem represented_paths (den : ℕ) (ps : Counts G) (e : Fin G.nE) :
    represented (pathRows den ps) e = (RawPaths.loadUnits ps e : ℚ)/den := by
  induction ps with
  | nil => simp [pathRows,represented,RawPaths.loadUnits]
  | cons z ps ih =>
    simp only [pathRows,represented,RawPaths.loadUnits,List.map_cons,List.sum_cons] at ih ⊢
    rw [Nat.cast_add,add_div,←ih]
    by_cases used : z.1.uses e = true <;> simp [Ray.column,used]

theorem represented_pool (c : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) (e : Fin G.nE) :
    represented (pool c den ps) e = c e := by
  have total : represented ((List.finRange G.nE).map (fun i => (Ray.slack i,slackAmount c den ps i))) e =
      2 * slackAmount c den ps e := by
    unfold represented
    rw [List.map_map, ←List.ofFn_eq_map, Fin.sum_ofFn]
    simp [Function.comp_def, Ray.column, mul_ite, mul_comm]
  change represented (pathRows den ps ++ _) e = _
  rw [show ∀ (a b : Pool G), represented (a ++ b) e = represented a e + represented b e by
    intro a b; simp [represented], represented_paths,total]
  unfold slackAmount
  ring

theorem pool_nonnegative (c : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G)
    (valid : Feasible G c (interpret den ps)) :
    ∀ z ∈ pool c den ps, 0 ≤ z.2 := by
  intro z hz
  rcases List.mem_append.mp hz with hp | hs
  · obtain ⟨row,_,rfl⟩ := List.mem_map.mp hp
    dsimp; positivity
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hs
    have h := valid.2 e
    rw [RawPaths.load_interpret] at h
    change 0 ≤ ((c e : ℚ) - (RawPaths.loadUnits ps e : ℚ)/den)/2
    exact div_nonneg (sub_nonneg.mpr (Rat.cast_le_natCast (K:=ℝ) |>.mp (by simpa using h))) (by norm_num)

theorem positive_tight (c : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps) = dualCost G c l) :
    ∀ z ∈ pool c den ps, 0 < z.2 → z.1.Tight l := by
  intro z hz pos
  rcases List.mem_append.mp hz with hp | hs
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hp
    apply tight_of_positive_weight adm valid opt (row.1,(row.2 : ℝ)/den)
    · exact List.mem_map.mpr ⟨row,hr,rfl⟩
    · change 0 < (row.2 : ℚ)/den at pos
      change (0 : ℝ) < (row.2 : ℝ)/den
      simpa using (Rat.cast_pos (K:=ℝ)).mpr pos
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hs
    change l e = 0
    apply le_antisymm _ (adm.1 e)
    by_contra! hp
    have full := full_of_positive_price adm valid opt hp
    rw [RawPaths.load_interpret] at full
    have eq : (RawPaths.loadUnits ps e : ℚ) / den = c e := by
      apply Rat.cast_injective (α:=ℝ)
      simpa using full
    change 0 < ((c e : ℚ) - (RawPaths.loadUnits ps e : ℚ)/den)/2 at pos
    rw [eq] at pos
    linarith

end Multiflow.DoubleClique.CapacityRays
