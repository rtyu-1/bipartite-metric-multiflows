import Multiflow.Existence.Splitting.DoubleCliqueUnitPacket

/-! Expand individual grid weights as equal units, while preserving each
physical route and all linear observables of a stock. -/
namespace Multiflow.DoubleClique.Sewing
variable {n m : ℕ} {G : Network n m}

theorem copies_of_onGrid {k : ℕ} (hk : 0 < k) (F : Stock G) (grid : OnGrid k F) :
    ∃ P : List (Route G),
      (∀ p ∈ P, ∃ w : ℝ, (p,w) ∈ F ∧ 0 < w) ∧
      ∀ f : Route G → ℝ, (P.map f).sum =
        (k : ℝ) * (F.map fun z => z.2 * f z.1).sum := by
  have kpos : (0 : ℝ) < k := by exact_mod_cast hk
  induction F with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨R,supp,test⟩ := ih (fun a ha => grid a (List.mem_cons_of_mem _ ha))
    obtain ⟨z,hz⟩ := grid x List.mem_cons_self
    refine ⟨List.replicate z x.1 ++ R,?_,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with inCopies | tail
      · have he := List.mem_replicate.mp inCopies
        obtain ⟨nz,rfl⟩ := he
        refine ⟨x.2,List.mem_cons_self,?_⟩
        have positive : 0 < (z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
        exact pos_of_mul_pos_right (hz.symm ▸ positive) kpos.le
      · obtain ⟨w,mem,pos⟩ := supp p tail
        exact ⟨w,List.mem_cons_of_mem _ mem,pos⟩
    · intro f
      simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
        nsmul_eq_mul,List.map_cons,List.sum_cons,test,mul_add,← hz,mul_assoc]

/-- At a unit-capacity tag whose load is one, a k-grid stock therefore
contains exactly k copies reaching that physical arm. The same list works
simultaneously for every old edge and for the total reward. -/
theorem grid_edge_copies {k : ℕ} (hk : 0 < k) (F : Stock G) (grid : OnGrid k F) :
    ∃ P : List (Route G),
      (∀ p ∈ P, ∃ w : ℝ, (p,w) ∈ F ∧ 0 < w) ∧
      (∀ e, ((P.filter (fun p => p.uses e)).length : ℝ) = (k : ℝ) * load F e) ∧
      (((P.map fun p => dist p.src p.dst).sum : ℕ) : ℝ) = (k : ℝ) * value F := by
  obtain ⟨P,supp,test⟩ := copies_of_onGrid hk F grid
  refine ⟨P,supp,fun e => ?_,?_⟩
  · have count (R : List (Route G)) : (R.filter (fun p => p.uses e)).length =
        (R.map fun p => if p.uses e then 1 else 0).sum := by
      induction R with
      | nil => rfl
      | cons p R ih =>
        by_cases h : p.uses e = true <;> simp [h,ih,Nat.add_comm]
    rw [count]
    have h := test (fun p => if p.uses e then 1 else 0)
    simpa [load,mul_ite,Function.comp_def,apply_ite (fun z : ℕ => (z : ℝ))] using h
  · have h := test (fun p => (dist p.src p.dst : ℝ))
    simpa [value,mul_comm] using h

end Multiflow.DoubleClique.Sewing
