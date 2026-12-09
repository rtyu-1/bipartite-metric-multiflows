import Multiflow.Existence.Splitting.DoubleCliqueSleeveMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-! Matching real weights on two lists of ports, with optional preservation
of a common denominator. Taking denominator zero imposes no restriction. -/
namespace Multiflow.DoubleClique.WeightedPackets
open Sewing
noncomputable section
variable {I J A T : Type*} [Fintype I] [Fintype J]

def GridWeight (k : ℕ) (z : ℝ) : Prop := ∃ n : ℕ, (k : ℝ)*z = n

theorem zero_grid (k : ℕ) : GridWeight k 0 := ⟨0,by simp⟩

theorem couple (k : ℕ) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (mass : ∑ i, u i = ∑ j, v j)
    (ug : ∀ i, GridWeight k (u i)) (vg : ∀ j, GridWeight k (v j)) :
    ∃ w : I → J → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i j, GridWeight k (w i j)) ∧
      (∀ i, ∑ j, w i j = u i) ∧ (∀ j, ∑ i, w i j = v j) := by
  classical
  by_cases hk : k=0
  · obtain ⟨w,nn,row,col,_⟩ := real_coupling (fun _ : I => ()) (fun _ : J => ()) u v hu hv
      (fun _ => by simpa [bankMass] using mass)
    exact ⟨w,nn,fun _ _ => ⟨0,by simp [hk]⟩,row,col⟩
  · choose a ha using ug
    choose b hb using vg
    have balance : ∑ i, a i = ∑ j, b j := by
      have h := congrArg ((k : ℝ)*·) mass
      simp only [Finset.mul_sum,ha,hb] at h
      exact_mod_cast h
    obtain ⟨w,row,col,_⟩ := integral_coupling (fun _ : I => ()) (fun _ : J => ()) a b
      (fun _ => by simpa [bankMass] using balance)
    have ne : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    refine ⟨fun i j => (w i j : ℝ)/k,fun _ _ => by positivity,
      fun i j => ⟨w i j,by field_simp⟩,?_,?_⟩
    · intro i
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum,row,← ha]
      field_simp
    · intro j
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum,col,← hb]
      field_simp

def eval (F : List (A × ℝ)) (f : A → ℝ) : ℝ := (F.map fun z => z.2*f z.1).sum

@[simp] theorem eval_append (F H : List (A × ℝ)) (f : A → ℝ) :
    eval (F++H) f = eval F f + eval H f := by simp [eval]

omit [Fintype I] in
private theorem mass_packets (rows : I → List A) (w : I → ℝ) (f : A → ℝ) (indices : List I) :
    eval (indices.flatMap (fun i => (rows i).map (fun p => (p,w i)))) f =
      (indices.map fun i => w i*((rows i).map f).sum).sum := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,eval_append,ih,List.map_cons,List.sum_cons]
    congr 1
    change ((rows i).map _ |>.map _).sum = _
    simp [List.map_map,Function.comp_def,List.sum_map_mul_left]

/-- The same weighted packet list realizes all tested linear charges. A
zero-weight input slot may be left empty without choosing a dummy path. -/
theorem emit (k : ℕ) (w : I → ℝ) (nn : ∀ i,0 ≤ w i) (grid : ∀ i,GridWeight k (w i))
    (cost : T → A → ℝ) (budget : I → T → ℝ)
    (active : ∀ i, 0 < w i → ∃ rows : List A, ∀ t, (rows.map (cost t)).sum ≤ budget i t) :
    ∃ F : List (A × ℝ), (∀ a ∈ F,0 ≤ a.2) ∧ (∀ a ∈ F,GridWeight k a.2) ∧
      ∀ t, eval F (cost t) ≤ ∑ i, w i*budget i t := by
  classical
  have blocks (i : I) : ∃ rows : List A, ∀ t, w i*(rows.map (cost t)).sum ≤ w i*budget i t := by
    by_cases h : 0 < w i
    · obtain ⟨rows,fit⟩ := active i h
      exact ⟨rows,fun t => mul_le_mul_of_nonneg_left (fit t) (nn i)⟩
    · exact ⟨[],fun t => by simp [le_antisymm (le_of_not_gt h) (nn i)]⟩
  choose rows fit using blocks
  let F := (Finset.univ : Finset I).toList.flatMap fun i => (rows i).map fun p => (p,w i)
  have source (z : A × ℝ) (hz : z∈F) : ∃ i, z.2=w i := by
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨i,rfl⟩
  refine ⟨F,(fun z hz => ?_),(fun z hz => ?_),?_⟩
  · obtain ⟨i,eq⟩ := source z hz; exact eq ▸ nn i
  · obtain ⟨i,eq⟩ := source z hz; exact eq ▸ grid i
  · intro t
    unfold F
    rw [mass_packets,Finset.sum_map_toList]
    exact Finset.sum_le_sum fun i _ => fit i t

theorem paired_budget (w : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) (a : I → ℝ) (b : J → ℝ)
    (extra : ℝ) (row : ∀ i,∑ j,w i j=u i) (col : ∀ j,∑ i,w i j=v j) :
    (∑ i, ∑ j, w i j*(a i+b j+extra)) =
      (∑ i, u i*a i) + (∑ j, v j*b j) + (∑ i,u i)*extra := by
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp_rw [← Finset.sum_mul,row]
    · rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,col]
  · simp_rw [← Finset.sum_mul,row]

end
end Multiflow.DoubleClique.WeightedPackets
