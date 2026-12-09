import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPartners

/-! At a half-loaded four-price port, neither nonsaturated ordinary
neighbor can be its only partner. Consequently both physical turns are
present and restrict every potential geodesic on that same stock. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open Finset CenterSplit
open private tight_of_weighted_eq weightedLength value_le_weighted interchange from Multiflow.Model.Duality.DoubleCliquePrice
open private other_used from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPorts
variable {n m : ℕ} {G : Network n m}

/-- Two distinct physical edges in a geodesic terminal route have
combined doubled price bounded by its endpoint distance times two. -/
theorem turn_price_bound (g : Pinned G) (p : Route G) {e k : Fin G.nE} (apart : e ≠ k)
    (he : p.uses e = true) (hk : p.uses k = true)
    (geo : pathLength (lengthOf g.val) p = (dist p.src p.dst : ℝ)) :
    price g e + price g k ≤ 4 := by
  have bound : (∑ j ∈ ({e,k} : Finset (Fin G.nE)), if p.uses j then lengthOf g.val j else 0) ≤
      pathLength (lengthOf g.val) p := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    split <;> first | exact (pinned_admissible g.val g.property).1 j | exact le_rfl
  simp only [sum_pair apart,he,hk,if_pos rfl,geo] at bound
  have small : dist p.src p.dst ≤ 2 := by
    cases p.src <;> cases p.dst <;> simp [dist] <;> split <;> decide
  change (price g e : ℝ)/2 + (price g k : ℝ)/2 ≤ _ at bound
  have rr : (dist p.src p.dst : ℝ) ≤ 2 := by exact_mod_cast small
  exact_mod_cast (show (price g e : ℝ) + price g k ≤ 4 by linarith)

/-- For each remaining port, take a positive route at i bypassing its
competitor. The positively priced protected arm cannot carry that route,
so it must turn through the designated port. -/
theorem both_half_partners (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (i h : FourPorts) (hi : h ≠ i) (four : price f (D.arm i) = 4) (protectedFee : 0 < price f (D.arm h))
    (half : load F (D.arm i) = 1/2) (unused : ∀ k, k≠i → k≠h → load F (D.arm k)<1) :
    ∀ j, j≠i → j≠h →
      ∃ z∈F, 0<z.2 ∧ z.1.uses (D.arm i)=true ∧ z.1.uses (D.arm j)=true ∧
        ∀ g : Pinned B.G, pathLength (lengthOf g.val) z.1 = dist z.1.src z.1.dst →
          price g (D.arm i) + price g (D.arm j) ≤ 4 := by
  intro j ji jh
  have fourth : ∀ a b c : FourPorts, b≠a → c≠a → c≠b →
      ∃ d, d≠a ∧ d≠b ∧ d≠c ∧ ∀ l, l=a ∨ l=b ∨ l=c ∨ l=d := by decide +kernel
  obtain ⟨k,ki,kh,_,cover⟩ := fourth i h j hi ji jh
  have gap : load F (D.arm k) - load F (D.arm i) < 1/2 := by
    rw [half]
    linarith [unused k ki kh]
  obtain ⟨z,mem,pos,ai,skip⟩ := bypass_partner_of_gap B dual D F feas sat i k ki gap
  obtain ⟨a,ea⟩ := slot_bijective.2 i
  have ua : z.1.uses ((ports D).edge a)=true := by change z.1.uses (D.arm (slot a))=true; rwa [ea]
  obtain ⟨l,la,ul⟩ := other_used D B.one z.1 a ua
  change z.1.uses (D.arm (slot l))=true at ul
  have notH := excludes_other_positive f z.1 (D.arm.injective.ne hi.symm) ai four protectedFee (geo z mem pos)
  have hit : z.1.uses (D.arm j)=true := by
    rcases cover (slot l) with eq|eq|eq|eq
    · exact (la (slot_bijective.1 (eq.trans ea.symm))).elim
    · rw [eq,notH] at ul; contradiction
    · rwa [eq] at ul
    · rw [eq,skip] at ul; contradiction
  exact ⟨z,mem,pos,ai,hit,fun g => turn_price_bound g z.1 (D.arm.injective.ne ji.symm) ai hit⟩

/-- A tight pin at any real interpolated capacities on this same physical
stock satisfies the two inequalities needed to bound restoration. -/
theorem tight_half_partners (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (i h : FourPorts) (hi : h ≠ i) (four : price f (D.arm i) = 4) (protectedFee : 0 < price f (D.arm h))
    (half : load F (D.arm i) = 1/2) (unused : ∀ k, k≠i → k≠h → load F (D.arm k)<1)
    (g : Pinned B.G) (cap : Fin B.G.nE → ℝ) (fits : ∀ e, load F e ≤ cap e)
    (tight : value F = ∑ e, lengthOf g.val e * cap e) :
    ∀ j, j≠i → j≠h → price g (D.arm i) + price g (D.arm j) ≤ 4 := by
  have adm := pinned_admissible g.val g.property
  have geod : value F = weightedLength (lengthOf g.val) F := by
    apply (value_le_weighted adm F feas.1).antisymm
    rw [interchange,tight]
    exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (fits e) (adm.1 e))
  intro j ji jh
  obtain ⟨z,mem,pos,_,_,bound⟩ := both_half_partners B dual D f F feas sat geo i h hi four protectedFee half unused j ji jh
  exact bound g (tight_of_weighted_eq adm F feas.1 geod z mem pos)

end
end Multiflow.DoubleClique.Island.PriceFour
