import Multiflow.Center.Matchings.DoubleCliqueCenterTopologySubcubic
import Mathlib.GroupTheory.Perm.List

/-! Rotate the terminal arms at each ordinary vertex. When no vertex has
exactly one arm, the successor is always different and every arm occurs
once in each orientation in the resulting half-unit path stock. -/
namespace Multiflow.DoubleClique.Island.ArmCycles
noncomputable section
open scoped Classical
open CutParity
variable {n m : ℕ} {G : Network n m}

theorem rotate_fibers {A V : Type} [Fintype A] (base : A → V)
    (noSingle : ∀ v, ¬ ∃! a, base a = v) :
    ∃ σ : Equiv.Perm A, (∀ a, base (σ a) = base a) ∧ ∀ a, σ a ≠ a := by
  classical
  let L (v : V) := (Finset.univ : Finset {a // base a = v}).toList
  have nofix v (x : {a // base a = v}) : (L v).formPerm x ≠ x := by
    have ns (y : {a // base a = v}) : L v ≠ [y] := by
      intro eq
      apply noSingle v
      refine ⟨y.val,y.property,fun z hz => ?_⟩
      have mem : (⟨z,hz⟩ : {a // base a = v}) ∈ L v := by simp [L]
      rw [eq,List.mem_singleton] at mem
      exact congrArg Subtype.val mem
    have supp := (L v).support_formPerm_of_nodup' Finset.univ.nodup_toList ns
    change x ∈ {a | (L v).formPerm a ≠ a}
    rw [supp]
    simp [L]
  let E := Equiv.sigmaFiberEquiv base
  let σ := E.symm.trans ((Equiv.sigmaCongrRight (fun v => (L v).formPerm)).trans E)
  let nxt (a : A) := (L (base a)).formPerm ⟨a,rfl⟩
  refine ⟨σ,fun a => (nxt a).property,fun a eq => nofix (base a) ⟨a,rfl⟩ (Subtype.ext eq)⟩

private theorem diff_root {s t : Terminal n m} (h : dist s t = 2) : s ≠ t := by
  rintro rfl
  cases s <;> simp [dist] at h

variable {A : Type} [Fintype A] (edge : A ↪ Fin G.nE) (base : A → Fin G.nV) (root : A → Terminal n m)
  (ord : ∀ a, Ordinary G (base a)) (joins : ∀ a, G.Joins (edge a) (base a) (G.terminal (root a)))
  (σ : Equiv.Perm A) (same : ∀ a, base (σ a) = base a) (reward : ∀ a, dist (root a) (root (σ a)) = 2)

private def turn (a : A) : Route G where
  src := root a
  dst := root (σ a)
  distinct := diff_root (reward a)
  steps := [(edge a,base a),(edge (σ a),G.terminal (root (σ a)))]
  walksTo := ⟨(joins a).symm,same a ▸ joins (σ a),rfl⟩
  simple := by
    have ne := G.terminal_injective.ne (diff_root (reward a))
    simp [ne,(ord a (root a)).symm,ord a (root (σ a))]
  interior := by
    intro v hv
    have h : v = base a := by simpa using hv
    exact h ▸ ord a

include base root ord joins σ same reward in
/-- Every path is a pair of physical terminal arms with its one ordinary
interior vertex. Each physical edge occurs in at most two half-unit paths. -/
theorem stock (inject : ∀ a, σ a ≠ a) :
    ∃ F : Stock G, (∀ a ∈ F, a.2 = (1:ℝ)/2) ∧ value F = (Fintype.card A : ℝ) ∧
      ∀ e, load F e = if e ∈ Set.range edge then 1 else 0 := by
  classical
  let p := turn edge base root ord joins σ same reward
  let F : Stock G := Finset.univ.toList.map (fun a => (p a,1/2))
  have weights {z} (hz : z ∈ F) : z.2 = (1:ℝ)/2 := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    rfl
  refine ⟨F,fun _ h => weights h,?_,?_⟩
  · simp [value,F,p,turn,Finset.sum_map_toList,Function.comp_def,reward]
  · intro e
    let half (a : A) : ℝ := if edge a = e then 1/2 else 0
    have pay (a : A) : (if (p a).uses e then (1:ℝ)/2 else 0) = half a + half (σ a) := by
      have diff := edge.injective.ne (inject a)
      have used : (p a).uses e = true ↔ edge a = e ∨ edge (σ a) = e := by
        change [edge a,edge (σ a)].contains e = true ↔ _
        rw [List.contains_iff_mem]
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact or_congr eq_comm eq_comm
      simp only [used,half]
      by_cases l : edge a = e <;> by_cases r : edge (σ a) = e
      · exact (diff (r.trans l.symm)).elim
      all_goals simp only [l,r,or_true,true_or,false_or,if_true,if_false,add_zero,zero_add]
    have total : (∑ a, half a) = if e ∈ Set.range edge then 1/2 else 0 := by
      by_cases he : ∃ a, edge a = e
      · obtain ⟨a,rfl⟩ := he
        simp [half,edge.injective.eq_iff]
      · push_neg at he
        simp [half,Set.mem_range,he]
    simp only [load,F,List.map_map,Function.comp_apply,Finset.sum_map_toList]
    change (∑ a, if (p a).uses e then (1:ℝ)/2 else 0) = _
    simp_rw [pay]
    rw [Finset.sum_add_distrib,Equiv.sum_comp σ half,total]
    split <;> norm_num

end
end Multiflow.DoubleClique.Island.ArmCycles
