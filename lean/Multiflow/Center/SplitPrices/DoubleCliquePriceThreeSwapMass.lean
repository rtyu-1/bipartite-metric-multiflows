import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns

/-! A weighted cross-color swap at a physical fork. The two kinds of
incompatible turn may carry unequal real masses. Pair the smaller mass
against the larger by bounding the cheapest exterior segment in the
latter group. -/
namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open Finset CenterSplit SplitMetric PriceFour.Mixed
open private d_nonneg from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem exterior_nonneg (P : Ports G) (g : Pinned G) (p : Route G) : 0 ≤ exteriorLength P g.val p := by
  apply List.sum_nonneg
  intro w hw
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
  unfold toll
  split <;> first | exact le_rfl | exact d_nonneg _ _

theorem swapped_mass_bound (P : Ports G) (F : Stock G) (nn : ∀ z∈F, 0≤z.2) (g : Pinned G)
    (a b : ℝ) (na : 0≤a) (nb : 0≤b) (strong : ∀ z∈F, 0<z.2 → dist z.1.src z.1.dst=2)
    (compare : mass F P 0 3 ≤ mass F P 2 1)
    (paired : ∀ z∈F, 0<z.2 → mark P z.1 0=true → mark P z.1 3=true →
      ∀ t∈F, 0<t.2 → mark P t.1 2=true → mark P t.1 1=true →
        4 ≤ exteriorLength P g.val z.1 + exteriorLength P g.val t.1 + a + b)
    (plain : ∀ z∈F, 0<z.2 → ¬(mark P z.1 0=true ∧ mark P z.1 3=true) →
      ¬(mark P z.1 2=true ∧ mark P z.1 1=true) →
      2*(dist z.1.src z.1.dst : ℝ) ≤ exteriorLength P g.val z.1 +
        double (mark P z.1) 0 1*a+double (mark P z.1) 2 3*b) :
    2*value F ≤ bill F (exteriorLength P g.val) + (mass F P 0 1+mass F P 0 3)*a +
      (mass F P 2 3+mass F P 0 3)*b + 4*mass F P 2 1 := by
  classical
  let E := exteriorLength P g.val
  let right (t : Route G × ℝ) := 0<t.2 ∧ mark P t.1 2=true ∧ mark P t.1 1=true
  let S := insert (4 : ℝ) ((F.toFinset.filter right).image (fun t => E t.1))
  let k := S.min' (Finset.insert_nonempty _ _)
  have upper : k≤4 := S.min'_le _ (mem_insert_self _ _)
  have member : k∈S := S.min'_mem _
  have nk : 0≤k := by
    rcases mem_insert.mp member with h|h
    · rw [h]; norm_num
    · obtain ⟨t,_,rfl'⟩ := mem_image.mp h
      exact rfl' ▸ exterior_nonneg P g t.1
  have cheapest (t : Route G × ℝ) (ht : t∈F) (rt : right t) : k ≤ E t.1 :=
    S.min'_le _ (mem_insert_of_mem (mem_image.mpr ⟨t,mem_filter.mpr ⟨List.mem_toFinset.mpr ht,rt⟩,rfl⟩))
  have wrongA (z : Route G × ℝ) (hz : z∈F) (pos : 0<z.2) (i : mark P z.1 0=true) (j : mark P z.1 3=true) :
      4 ≤ E z.1+a+b+k := by
    rcases mem_insert.mp member with h|h
    · rw [h]; linarith [exterior_nonneg P g z.1]
    · obtain ⟨t,ht,eq⟩ := mem_image.mp h
      obtain ⟨ht,rt⟩ := mem_filter.mp ht
      have bound := paired z hz pos i j t (List.mem_toFinset.mp ht) rt.1 rt.2.1 rt.2.2
      change 4≤E z.1 + E t.1+a+b at bound
      linarith only [eq,bound]
  have posTurn (p : Route G) (i j) : 0≤double (mark P p) i j := by unfold double; split <;> norm_num
  have paid := bill_mono_on F nn (fun p => 2*(dist p.src p.dst : ℝ)) (fun p => E p+
    double (mark P p) 0 1*a+double (mark P p) 2 3*b+
    double (mark P p) 0 3*(a+b+k)+double (mark P p) 2 1*(4-k)) (by
    intro z hz pos
    dsimp only
    have v0 := mul_nonneg (posTurn z.1 0 1) na
    have v1 := mul_nonneg (posTurn z.1 2 3) nb
    have v2 := mul_nonneg (posTurn z.1 0 3) (add_nonneg (add_nonneg na nb) nk)
    have v3 := mul_nonneg (posTurn z.1 2 1) (sub_nonneg.mpr upper)
    by_cases A : mark P z.1 0=true ∧ mark P z.1 3=true
    · have hit : double (mark P z.1) 0 3=1 := by simp [double,A.1,A.2]
      rw [strong z hz pos,hit,Nat.cast_ofNat,one_mul]
      linarith only [wrongA z hz pos A.1 A.2,v0,v1,v3]
    by_cases R : mark P z.1 2=true ∧ mark P z.1 1=true
    · have hit : double (mark P z.1) 2 1=1 := by simp [double,R.1,R.2]
      rw [strong z hz pos,hit,Nat.cast_ofNat,one_mul]
      linarith only [cheapest z hz ⟨pos,R⟩,v0,v1,v2]
    · have row := plain z hz pos A R
      change _ ≤ E z.1+_+_ at row
      linarith only [row,v2,v3])
  simp only [bill_reward,bill_add,bill_mul] at paid
  change 2*value F ≤ bill F (exteriorLength P g.val)+mass F P 0 1*a+mass F P 2 3*b+
    mass F P 0 3*(a+b+k)+mass F P 2 1*(4-k) at paid
  nlinarith only [paid,mul_nonneg (sub_nonneg.mpr compare) nk]

end
end Multiflow.DoubleClique.Island.PriceThree
