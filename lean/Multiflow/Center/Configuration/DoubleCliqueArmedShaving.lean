import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyArms

/-! Simultaneously shave the ordinary arms at a site with two or three
true terminal arms. Recentering never increases the protected terminal
charge; the integer price gap then pays one unit of total loss. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open Finset
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

namespace FourFork
variable (D : FourFork G c v)

def shavedArmCapacity (S : Finset (Fin 2 × Bool)) (ε : ℝ) (e : Fin G.nE) : ℝ :=
  if e ∈ S.map D.arm then 1-ε else c e

def selectedScore (S : Finset (Fin 2 × Bool)) (f : Pinned G) : ℝ :=
  ∑ i ∈ S, lengthOf f.val (D.arm i)

theorem partial_price (S : Finset (Fin 2 × Bool)) (ε : ℝ) (f : Pinned G) :
    (∑ e, lengthOf f.val e * D.shavedArmCapacity S ε e) = pinnedCost c f - ε * D.selectedScore S f := by
  have eq (e : Fin G.nE) : lengthOf f.val e * D.shavedArmCapacity S ε e =
      lengthOf f.val e * (c e : ℝ) - (if e ∈ S.map D.arm then ε * lengthOf f.val e else 0) := by
    by_cases h : e ∈ S.map D.arm
    · obtain ⟨i,_,rfl⟩ := mem_map.mp h
      simp only [shavedArmCapacity,if_pos h,D.live,Nat.cast_one,mul_one]
      ring
    · simp only [shavedArmCapacity,if_neg h,sub_zero]
  simp_rw [eq]
  have filter : (Finset.univ.filter (fun e => e ∈ S.map D.arm)) = S.map D.arm := by ext e; simp only [mem_filter,mem_univ,true_and]
  rw [sum_sub_distrib,← sum_filter,filter,sum_map]
  simp only [pinnedCost,dualCost,selectedScore,mul_sum]

theorem pair_price (f : Pinned G) {i j : Fin 2 × Bool} {s t : Terminal n m}
    (l : D.neighbor i = G.terminal s) (r : D.neighbor j = G.terminal t) (score : dist s t = 2) :
    2 ≤ lengthOf f.val (D.arm i) + lengthOf f.val (D.arm j) := by
  have tri := siteDist_triangle (natural s) (f.val v) (natural t)
  rw [natural_distance,score,siteDist_symm (natural s)] at tri
  rw [D.length_arm,D.length_arm,l,r,f.property,f.property]
  exact_mod_cast (show (2 : ℝ) ≤ (siteDist (f.val v) (natural s) : ℝ) / 2 +
    (siteDist (f.val v) (natural t) : ℝ) / 2 by
    have : (4 : ℝ) ≤ (siteDist (f.val v) (natural s) : ℝ) + (siteDist (f.val v) (natural t) : ℝ) := by
      exact_mod_cast tri
    linarith)

theorem center_true_fee (f : Pinned G) {i} {s : Terminal n m} (a : D.neighbor i = G.terminal s) :
    lengthOf (D.atSite f .center).val (D.arm i) = 1 := by
  rw [D.atSite_arm,a,f.property]
  cases s <;> norm_num [natural,siteDist]

end FourFork

namespace CenterCase
variable (B : CenterCase n m centerOrigin) {v : Fin B.G.nV} (D : FourFork B.G B.c v)

/-- Comparison for an arbitrary choice of the arms which may be shaved.
The protected charge is the sum on the three or two fixed terminal
arms. Its minimum is attained at the center. -/
theorem partial_star_stock (S : Finset (Fin 2 × Bool)) (ε : ℝ) (e0 : 0 ≤ ε) (e1 : ε ≤ 1)
    (budget : ε * S.card ≤ 1)
    (ord : ∀ i ∈ S, CutParity.Ordinary B.G (D.neighbor i))
    (protected_le : ∀ f : Pinned B.G,
      D.starScore (D.atSite f .center) - D.selectedScore S (D.atSite f .center) ≤
        D.starScore f - D.selectedScore S f)
    (dual : PinnedDuality B.G) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ e, load F e ≤ D.shavedArmCapacity S ε e := by
  let Q := terminalCeiling B.G B.c
  let price := fun f : Pinned B.G => ∑ e, lengthOf f.val e * D.shavedArmCapacity S ε e
  have small (f : Pinned B.G) (h : D.selectedScore S f ≤ (S.card : ℝ)) : Q ≤ price f := by
    rw [show price f = _ from D.partial_price S ε f]
    by_cases eq : f = SaturatedCenter.pin B.G
    · subst f
      have zero : D.selectedScore S (SaturatedCenter.pin B.G) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [D.length_arm,SaturatedCenter.pin_ordinary D.ordinary,SaturatedCenter.pin_ordinary (ord i hi)]
        norm_num [siteDist]
      obtain ⟨F,valid,sat⟩ := B.saturated
      rw [zero,mul_zero,sub_zero,(SaturatedCenter.pin_minimum F valid sat).2]
    · have gap := B.price_gap f eq
      have cut := (mul_le_mul_of_nonneg_left h e0).trans budget
      dsimp only [Q]
      linarith
  have prices (f : Pinned B.G) : Q ≤ price f := by
    by_cases low : D.selectedScore S f ≤ (S.card : ℝ)
    · exact small f low
    · let g := D.atSite f .center
      have light : D.selectedScore S g ≤ (S.card : ℝ) := by
        unfold FourFork.selectedScore
        exact (sum_le_sum (fun i _ => D.center_arm_le f i)).trans_eq (by simp)
      have compensated := mul_le_mul_of_nonneg_left (light.trans (le_of_not_ge low))
        (sub_nonneg.mpr e1)
      apply (small g light).trans
      dsimp only [price]
      rw [D.partial_price,D.partial_price,D.oldPrice_eq,D.oldPrice_eq]
      change D.exteriorScore (D.atSite f .center) + _ - _ ≤ _
      rw [D.exterior_unchanged]
      have good := protected_le f
      change D.starScore g - D.selectedScore S g ≤ _ at good
      linarith
  have bounds (e) : 0 ≤ D.shavedArmCapacity S ε e ∧ D.shavedArmCapacity S ε e ≤ (B.c e : ℝ) := by
    unfold FourFork.shavedArmCapacity
    rw [B.one,Nat.cast_one]
    split
    · exact ⟨sub_nonneg.mpr e1,sub_le_self _ e0⟩
    · exact ⟨zero_le_one,le_rfl⟩
  obtain ⟨F,f,nn,cap,tight⟩ := dual _ (fun e => (bounds e).1)
  have valid : Feasible B.G B.c F := ⟨nn,fun e => (cap e).trans (bounds e).2⟩
  exact ⟨F,valid,(ceiling_iff_saturated valid).mp
    ((value_le_ceiling valid).antisymm ((prices f).trans_eq tight.symm)),cap⟩

theorem two_terminal_half (dual : PinnedDuality B.G) {s t : Terminal n m}
    (a : D.neighbor (0,false) = B.G.terminal s) (b : D.neighbor (0,true) = B.G.terminal t)
    (ordinary : ∀ bit, CutParity.Ordinary B.G (D.neighbor (1,bit))) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ bit, load F (D.arm (1,bit)) ≤ 1/2 := by
  let S : Finset (Fin 2 × Bool) := {(1,false),(1,true)}
  have protected_le (f : Pinned B.G) :
      D.starScore (D.atSite f .center) - D.selectedScore S (D.atSite f .center) ≤
        D.starScore f - D.selectedScore S f := by
    have pair := D.pair_price f a b (B.terminal_arm_pair D a b)
    simp only [FourFork.starScore,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool]
    simp [FourFork.selectedScore,S,D.center_true_fee f a,D.center_true_fee f b]
    linarith
  obtain ⟨F,valid,sat,bounds⟩ := B.partial_star_stock D S (1/2) (by norm_num) (by norm_num)
    (by norm_num [S]) (by intro i hi; simp [S] at hi; rcases hi with rfl|rfl <;> apply ordinary)
    protected_le dual
  refine ⟨F,valid,sat,fun bit => ?_⟩
  have eq : D.arm (1,bit) ∈ S.map D.arm := by apply mem_map.mpr; exact ⟨_,by cases bit <;> simp [S],rfl⟩
  have bound := bounds (D.arm (1,bit))
  rw [FourFork.shavedArmCapacity,if_pos eq] at bound
  linarith

/-- Three terminal arms leave enough room to delete the last ordinary
edge completely. The three pair inequalities use the actual true labels. -/
theorem three_terminal_delete (dual : ∀ H : Network n m, PinnedDuality H) {s t u : Terminal n m}
    (a : D.neighbor (0,false) = B.G.terminal s) (b : D.neighbor (0,true) = B.G.terminal t)
    (d : D.neighbor (1,false) = B.G.terminal u)
    (ordinary : CutParity.Ordinary B.G (D.neighbor (1,true))) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      load F (D.arm (1,true)) = 0 := by
  let S : Finset (Fin 2 × Bool) := {(1,true)}
  have apart {i j : Fin 2 × Bool} (ne : i ≠ j) {p q : Terminal n m}
      (l : D.neighbor i = B.G.terminal p) (r : D.neighbor j = B.G.terminal q) : dist p q = 2 :=
    B.distinct_same_color_arms dual D.ordinary (D.arm i) (D.arm j) (D.arm.injective.ne ne) p q
      (l ▸ D.joined i) (r ▸ D.joined j)
  have protected_le (f : Pinned B.G) :
      D.starScore (D.atSite f .center) - D.selectedScore S (D.atSite f .center) ≤
        D.starScore f - D.selectedScore S f := by
    have st := D.pair_price f a b (apart (by decide) a b)
    have su := D.pair_price f a d (apart (by decide) a d)
    have tu := D.pair_price f b d (apart (by decide) b d)
    simp only [FourFork.starScore,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool]
    simp [FourFork.selectedScore,S,D.center_true_fee f a,D.center_true_fee f b,D.center_true_fee f d]
    linarith
  obtain ⟨F,valid,sat,bounds⟩ := B.partial_star_stock D S 1 (by norm_num) le_rfl
    (by norm_num [S]) (by intro i hi; obtain rfl := Finset.mem_singleton.mp hi; exact ordinary)
    protected_le (dual B.G)
  have nn : 0 ≤ load F (D.arm (1,true)) := by
    unfold load
    apply List.sum_nonneg
    intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    split <;> first | exact valid.1 z hz | rfl
  refine ⟨F,valid,sat,le_antisymm ?_ nn⟩
  have he : D.arm (1,true) ∈ S.map D.arm := mem_map.mpr ⟨_,by simp [S],rfl⟩
  have bound := bounds (D.arm (1,true))
  rwa [FourFork.shavedArmCapacity,if_pos he,sub_self] at bound

end CenterCase
end
end Multiflow.DoubleClique.Island

