import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGGeometry
import Mathlib.Tactic.Abel

/-! In dimension d, d iterations suffice to solve the rational SPD system,
including dimension zero and exact convergence in an earlier iteration. -/
namespace Multiflow.AlgorithmArithmeticCG
variable {d : Nat}

abbrev Realizes (h : Product d) (A : Operator d) :=
  ∀ v,coordinates (h v).value=A (coordinates v)

structure Tracks (A : Operator d) (u : Space d) (s : State d) : Prop where
  residual : coordinates s.r + A (coordinates s.x) = u
  squared : s.rho = dotProduct (coordinates s.r) (coordinates s.r)

theorem step_x (h : Product d) (A : Operator d) (model : Realizes h A)
    {u : Space d} {s : State d} (t : Tracks A u s) :
    coordinates (step h s).value.x =
      coordinates s.x + alpha A (coordinates s.r) (coordinates s.p) • coordinates s.p := by
  simp only [step,axpy_add,dot_value,model,t.squared,alpha]

theorem step_r (h : Product d) (A : Operator d) (model : Realizes h A)
    {u : Space d} {s : State d} (t : Tracks A u s) :
    coordinates (step h s).value.r = afterR A (coordinates s.r) (coordinates s.p) := by
  simp only [step,axpy_sub,dot_value,model,t.squared,afterR,alpha]

theorem step_p (h : Product d) (A : Operator d) (model : Realizes h A)
    {u : Space d} {s : State d} (t : Tracks A u s) :
    coordinates (step h s).value.p = afterP A (coordinates s.r) (coordinates s.p) := by
  simp only [step,axpy_add,axpy_sub,dot_value,model,t.squared,afterP,beta,afterR,alpha]

theorem Tracks.step_tracks (h : Product d) (A : Operator d) (model : Realizes h A)
    {u : Space d} {s : State d} (t : Tracks A u s) : Tracks A u (step h s).value := by
  constructor
  · rw [step_x h A model t, step_r h A model t, afterR, map_add, map_smul, ←t.residual]
    abel
  · exact dot_value _ _

private theorem iterate_exact (h : Product d) (A : Operator d) (model : Realizes h A)
    (positive : SPD A) (u : Space d) (k : Nat) (s : State d) (t : Tracks A u s)
    (U : Submodule ℚ (Space d)) (flag : Flag A U (coordinates s.r) (coordinates s.p))
    (enough : d≤Module.finrank ℚ U+k) :
    A (coordinates (iterate h k s).value.x)=u := by
  have solved (z : dotProduct (coordinates s.r) (coordinates s.r)=0) :
      A (coordinates s.x)=u := by simpa [(norm_zero _).mp z] using t.residual
  induction k generalizing s U with
  | zero =>
    have full : U=⊤ := Submodule.eq_top_of_finrank_eq (by
      have bound := U.finrank_le
      rw [Module.finrank_fin_fun] at bound ⊢
      omega)
    have mem : coordinates s.r∈U := full ▸ Submodule.mem_top
    exact solved (flag.orth _ mem)
  | succ k ih =>
    by_cases zero : s.rho=0
    · simpa only [iterate,if_pos zero] using solved (t.squared ▸ zero)
    · simp only [iterate,if_neg zero]
      have live : dotProduct (coordinates s.r) (coordinates s.r)≠0 := t.squared ▸ zero
      let W := grow U (coordinates s.p)
      have dim := flag.dimension_grows live
      have edge : Flag A W (coordinates (step h s).value.r) (coordinates (step h s).value.p) := by
        rw [step_r h A model t,step_p h A model t]
        exact flag.next positive live
      have t' := t.step_tracks h A model
      exact ih _ t' W edge (by dsimp [W];omega) (fun z => by
        simpa [(norm_zero _).mp z] using t'.residual)

theorem solve_exact (h : Product d) (A : Operator d) (model : Realizes h A)
    (positive : SPD A) (u : Vec d) :
    A (coordinates (solve h u).value)=coordinates u := by
  have z : coordinates (Vector.replicate d (0:ℚ))=0 := by funext i; simp [coordinates]
  have t : Tracks A (coordinates u) (initial u).value := by
    constructor
    · change coordinates u + A (coordinates (Vector.replicate d 0)) = _
      simp [z]
    · exact dot_value u u
  exact iterate_exact h A model positive _ d _ t ⊥ (Flag.start A _) (by omega)

end Multiflow.AlgorithmArithmeticCG
