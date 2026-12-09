import Multiflow.Center.Matchings.DoubleCliqueSaturatedCenterShaving

/-! Prices of the four physical arms under uniform real capacity reduction. -/
namespace Multiflow.DoubleClique.Island.FourFork
open Finset
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
  (D : FourFork G c v)
noncomputable section
open scoped Classical

def armSet : Finset (Fin G.nE) := univ.map D.arm

def starCapacity (ε : ℝ) (e : Fin G.nE) : ℝ :=
  if e ∈ D.armSet then 1 - ε else c e

@[simp] theorem mem_armSet (i) : D.arm i ∈ D.armSet :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

def starScore (f : Pinned G) : ℝ := ∑ i, lengthOf f.val (D.arm i)
def exteriorScore (f : Pinned G) : ℝ :=
  ∑ e ∈ univ \ D.armSet, lengthOf f.val e * (c e : ℝ)
def uniformPrice (ε : ℝ) (f : Pinned G) : ℝ := ∑ e, lengthOf f.val e * D.starCapacity ε e

theorem uniformPrice_eq (ε : ℝ) (f : Pinned G) :
    D.uniformPrice ε f = D.exteriorScore f + (1-ε)*D.starScore f := by
  unfold uniformPrice
  rw [← sum_sdiff (subset_univ D.armSet)]
  congr 1
  · apply sum_congr rfl
    intro e he
    simp [starCapacity,(mem_sdiff.mp he).2]
  · rw [armSet,sum_map]
    simp only [Function.Embedding.coeFn_mk,starCapacity,D.mem_armSet,if_true]
    rw [starScore,← sum_mul,mul_comm]

theorem oldPrice_eq (f : Pinned G) : pinnedCost c f = D.exteriorScore f + D.starScore f := by
  have orig (e : Fin G.nE) : D.starCapacity 0 e = c e := by
    unfold starCapacity
    split_ifs with h
    · obtain ⟨i,_,rfl⟩ := mem_map.mp h
      simp [D.live]
    · rfl
  simpa only [uniformPrice,orig,pinnedCost,dualCost,sub_zero,one_mul] using D.uniformPrice_eq 0 f

def atSite (f : Pinned G) (p : Site n m) : Pinned G :=
  ⟨fun w => if w = v then p else f.val w,fun t => by simp [(D.ordinary t).symm,f.property]⟩

@[simp] theorem atSite_here (f : Pinned G) (p : Site n m) : (D.atSite f p).val v = p := if_pos rfl

theorem exterior_unchanged (f : Pinned G) (p : Site n m) :
    D.exteriorScore (D.atSite f p) = D.exteriorScore f := by
  apply sum_congr rfl
  intro e he
  by_cases zero : c e = 0
  · simp [zero]
  · have avoid : ¬ ((G.edge e).1 = v ∨ (G.edge e).2 = v) := by
      intro h
      obtain ⟨i,rfl⟩ := D.cover e (Nat.pos_of_ne_zero zero) h
      exact (mem_sdiff.mp he).2 (D.mem_armSet i)
    simp only [not_or] at avoid
    simp [lengthOf,atSite,avoid.1,avoid.2]

theorem length_arm (f : Pinned G) (i) :
    lengthOf f.val (D.arm i) = (siteDist (f.val v) (f.val (D.neighbor i)) : ℝ) / 2 := by
  rcases D.joined i with h|h
  · simp [lengthOf,h]
  · simp [lengthOf,h,siteDist_symm (f.val (D.neighbor i)) (f.val v)]

theorem atSite_arm (f : Pinned G) (p : Site n m) (i) :
    lengthOf (D.atSite f p).val (D.arm i) = (siteDist p (f.val (D.neighbor i)) : ℝ) / 2 := by
  rw [D.length_arm]
  simp [atSite,D.away]

theorem arm_sum_one : (∑ _i : Fin 2 × Bool, (1 : ℝ)) = 4 := by norm_num [Fintype.card_prod]

theorem center_arm_le (f : Pinned G) (i) :
    lengthOf (D.atSite f .center).val (D.arm i) ≤ 1 := by
  rw [D.atSite_arm]
  cases f.val (D.neighbor i) <;> norm_num [siteDist]

theorem center_star_le (f : Pinned G) : D.starScore (D.atSite f .center) ≤ 4 := by
  unfold starScore
  exact (sum_le_sum (fun i _ => D.center_arm_le f i)).trans_eq arm_sum_one

theorem star_half_value (f : Pinned G) : ∃ k : ℕ, 2 * D.starScore f = (k : ℝ) := by
  refine ⟨∑ i, siteDist (f.val v) (f.val (D.neighbor i)),?_⟩
  simp [starScore,D.length_arm,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem recover_naturals (f : Pinned G) (full : D.starScore (D.atSite f .center) = 4) (i) :
    ∃ t, f.val (D.neighbor i) = natural t := by
  have all : ∀ j ∈ (univ : Finset (Fin 2 × Bool)), lengthOf (D.atSite f .center).val (D.arm j) = 1 :=
    (sum_eq_sum_iff_of_le (fun j _ => D.center_arm_le f j)).mp (full.trans arm_sum_one.symm)
  have h := all i (mem_univ i)
  rw [D.atSite_arm] at h
  cases eq : f.val (D.neighbor i) with
  | center => simp [eq,siteDist] at h
  | midpoint a b => norm_num [eq,siteDist] at h
  | left a => exact ⟨.inl a,rfl⟩
  | right b => exact ⟨.inr b,rfl⟩

end
end Multiflow.DoubleClique.Island.FourFork
