import Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction

/-! A generator starts with at most one row per original edge. Its remainders
have weight less than one, so their total reward is at most twice the row
count. Every positive returned row consumes at least one unit of reward. -/
namespace Multiflow.DoubleClique.GeneratorReturnedRows

open GeneratorAssembly GeneratorCore CapacityRays RawPaths
open private GeneratorCore.Piece.solveTail from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorCore
open private FrameSolver.column from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueFrameSolver

variable {n m p k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private theorem distance_bounds (s t : Terminal n m) (ne : s≠t) :
    1 ≤ dist s t ∧ dist s t ≤ 2 := by
  cases s <;> cases t <;> simp_all [dist]

private theorem positive_reward (xs : Counts G) :
    (positiveCounts xs).length ≤ rewardUnits xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have d := (distance_bounds _ _ a.1.distinct).1
    by_cases pos : 0<a.2
    · have one : 1≤dist a.1.src a.1.dst*a.2 := Nat.mul_pos d pos
      have both := Nat.add_le_add one ih
      simpa [positiveCounts,rewardUnits,pos,Nat.add_comm] using both
    · have z : a.2=0 := by omega
      simpa [positiveCounts,rewardUnits,z] using ih

private theorem tail_reward (d : ℕ) (hd : 0<d) (xs : Counts G) :
    rewardUnits (ReserveCore.tails d xs) ≤ 2*d*xs.length := by
  induction xs with
  | nil => simp [rewardUnits,ReserveCore.tails]
  | cons a xs ih =>
    have one := Nat.mul_le_mul (distance_bounds _ _ a.1.distinct).2 (Nat.mod_lt a.2 hd).le
    simp only [rewardUnits,ReserveCore.tails,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    omega

theorem path_count (g : Piece G l) : g.paths.length≤G.nE := by
  simpa [Piece.paths,counts] using (stock_count g.rays).trans g.sparse

/-- Any feasible residual table has only linearly many positive rows. -/
theorem residual_rows (g : Piece G l) (adm : Admissible G l) (hk : 0<k) (ys : Counts G)
    (fit : Feasible G g.residual (interpret k ys)) :
    (positiveCounts ys).length ≤ 2*k*G.nE := by
  have hd := commonDen_pos (rationalStock g.rays)
  have upper : value (interpret g.den (ReserveCore.tails g.den g.paths)) ≤ 2*(G.nE:ℝ) := by
    rw [value_interpret,div_le_iff₀ (show 0<(g.den:ℝ) by exact_mod_cast hd)]
    have raw := (tail_reward g.den hd g.paths).trans (Nat.mul_le_mul_left _ (path_count g))
    rw [mul_right_comm] at raw
    exact_mod_cast raw
  have best := ((g.residual_spec adm).1.2 _ fit).trans upper
  rw [value_interpret,div_le_iff₀ (show 0<(k:ℝ) by exact_mod_cast hk)] at best
  have paid : rewardUnits ys ≤ 2*G.nE*k := by exact_mod_cast best
  exact (positive_reward ys).trans (paid.trans_eq (by ring))

theorem add_count (xs ys : Counts G) :
    (positiveCounts (xs++ys)).length = (positiveCounts xs).length+(positiveCounts ys).length := by
  simp [positiveCounts]

theorem scale_count (q : ℕ) (xs : Counts G) :
    (positiveCounts (multiply q xs)).length ≤ (positiveCounts xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases pos : 0<a.2
    · by_cases qpos : 0<q
      · simpa [positiveCounts,multiply,pos,Nat.mul_pos qpos pos] using ih
      · obtain rfl : q=0 := by omega
        simpa [positiveCounts,multiply,pos] using ih.trans (Nat.le_succ _)
    · have zero : a.2=0 := by omega
      simpa [positiveCounts,multiply,zero] using ih

theorem restored_rows (g : Piece G l) (adm : Admissible G l) (hk : 0<k) (ys : Counts G)
    (fit : Feasible G g.residual (interpret k ys)) :
    (positiveCounts (ReserveCore.restore g.den k g.paths ys)).length ≤ (1+2*k)*G.nE := by
  rw [ReserveCore.restore,add_count]
  have a : (positiveCounts (multiply k (ReserveCore.whole g.den g.paths))).length ≤ G.nE := by
    exact (List.length_filter_le ..).trans (by simpa [multiply,ReserveCore.whole] using path_count g)
  simpa [Nat.add_mul] using Nat.add_le_add a (residual_rows g adm hk ys fit)

private theorem functional_rows (g : Piece G l) (adm : Admissible G l) (hk : 0<k)
    (method : BoundedSolver G k) :
    (positiveCounts (g.solve adm k hk method).val).length ≤ (1+2*k)*G.nE :=
  restored_rows g adm hk _ (GeneratorCore.Piece.solveTail g adm k method).property.1

private theorem assembled_counts (xs : List (Generator G)) (K B : ℕ)
    (rows : ∀ g∈xs, g.reserved=[] ∧ (positiveCounts g.solution).length ≤ B) :
    (positiveCounts (GeneratorAssembly.assemble K xs)).length ≤ xs.length*B := by
  induction xs with
  | nil => simp [GeneratorAssembly.assemble,positiveCounts]
  | cons g gs ih =>
    obtain ⟨empty,room⟩ := rows g List.mem_cons_self
    have next := ih (fun x hx => rows x (List.mem_cons_of_mem g hx))
    simp only [GeneratorAssembly.assemble,empty,multiply,List.map_nil,List.nil_append,
      List.length_cons,Nat.succ_mul,add_count]
    exact (Nat.add_le_add ((scale_count g.copies g.solution).trans room) next).trans_eq (Nat.add_comm ..)

theorem frame_rows (S : Start G c l p) (adm : Admissible G l) (hk : 0<k) (method : BoundedSolver G k) :
    (positiveCounts (FrameSolver.solve S adm hk method)).length ≤ (1+2*k)*G.nE^2 := by
  let pick : FrameSolver.PieceMethod G l k := fun g => g.solve adm k hk method
  let gs := List.ofFn (FrameSolver.column S pick)
  have h := assembled_counts gs k ((1+2*k)*G.nE) (by
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    refine ⟨rfl,?_⟩
    by_cases pos : 0<S.run.b i
    · simpa only [FrameSolver.column,dif_pos pos,pick] using functional_rows (FrameSolver.piece S i pos) adm hk method
    · simp [FrameSolver.column,pos,positiveCounts])
  have count : gs.length≤G.nE := by simpa only [gs,List.length_ofFn] using S.width
  exact h.trans ((Nat.mul_le_mul_right _ count).trans_eq (by ring))

theorem capacity_euler (c : Fin G.nE → ℕ) (eu : InnerEuler G c) (hk : 0<k)
    (a : CapacityReduction.Fractional G) (ok : a.check c=true) (method : BoundedSolver G k) :
    (CapacityReduction.solveEuler c eu hk a ok method).val.length ≤ (1+2*k)*G.nE^2 := by
  unfold CapacityReduction.solveEuler
  apply frame_rows

theorem capacity_general (c : Fin G.nE → ℕ) (hk : 0<k) (a : CapacityReduction.Fractional G)
    (ok : a.check (doubleCapacity (G:=G) c)=true) (method : BoundedSolver G k) :
    (CapacityReduction.solveGeneral c hk a ok method).val.length ≤ (1+2*k)*G.nE^2 :=
  capacity_euler _ _ hk a ok method

end Multiflow.DoubleClique.GeneratorReturnedRows
