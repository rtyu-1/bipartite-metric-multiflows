import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked

/-! Every fully used port at a four-valent obstruction has two distinct
partners with strictly positive physical traffic. Applied to a fully
used price-four port, both of these partner legs have zero price. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open Finset CenterSplit
open private other_used from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPorts
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def amount (z : Route G × ℝ) (e : Fin G.nE) : ℝ := if z.1.uses e then z.2 else 0

private theorem align (i j : FourPorts) (ne : j ≠ i) :
    ∃ σ : Equiv.Perm FourPorts, σ (0,false) = i ∧ σ (0,true) = j := by
  let P : Equiv.Perm FourPorts := Equiv.swap (0,false) i
  have first : P (0,false) = i := Equiv.swap_apply_left _ _
  have diff : i ≠ P (0,true) := by rw [← first]; exact P.injective.ne (by decide)
  refine ⟨P.trans (Equiv.swap (P (0,true)) j),?_,?_⟩
  · rw [Equiv.trans_apply,first,Equiv.swap_apply_of_ne_of_ne diff ne.symm]
  · exact Equiv.swap_apply_left _ _

private def keep {G : Network n m} (e k : Fin G.nE) (z : Route G × ℝ) : Bool :=
  z.1.uses e == z.1.uses k

private theorem filtered_load (F : Stock G) (e k j : Fin G.nE) (nn : ∀ z ∈ F, 0 ≤ z.2) :
    load (F.filter (keep e k)) j ≤ load F j := by
  induction F with
  | nil => exact le_rfl
  | cons z F ih =>
    have tail := ih (fun t ht => nn t (.tail _ ht))
    have nonneg : 0 ≤ amount z j := by unfold amount; split <;> first | exact nn z List.mem_cons_self | exact le_rfl
    by_cases keepZ : keep e k z = true
    · simp only [List.filter_cons_of_pos keepZ]
      exact add_le_add_left tail _
    · rw [List.filter_cons_of_neg keepZ]
      change _ ≤ amount z j + load F j
      linarith

private theorem filtered_value (F : Stock G) (e k : Fin G.nE) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (cover : ∀ z ∈ F, 0 < z.2 → z.1.uses e = true → z.1.uses k = true) :
    value F ≤ value (F.filter (keep e k)) + 2 * (load F k - load F e) := by
  induction F with
  | nil => simp [value,load]
  | cons z F ih =>
    have prev := ih (fun t ht => nn t (.tail _ ht)) (fun t ht => cover t (.tail _ ht))
    have wz := nn z List.mem_cons_self
    have covers := cover z List.mem_cons_self
    have reward : dist z.1.src z.1.dst ≤ 2 := by
      cases z.1.src <;> cases z.1.dst <;> simp [dist] <;> split <;> decide
    have score : (dist z.1.src z.1.dst : ℝ) * z.2 ≤ 2 * z.2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast reward) wz
    change (dist z.1.src z.1.dst : ℝ)*z.2 + value F ≤ _ +
      2 * ((amount z k + load F k) - (amount z e + load F e))
    cases he : z.1.uses e <;> cases hk : z.1.uses k
    all_goals simp [List.filter_cons,keep,he,hk,amount] at covers ⊢
    all_goals try change _ ≤ (dist z.1.src z.1.dst : ℝ)*z.2 + value (F.filter (keep e k)) + _
    all_goals linarith

/-- Dropping the routes through j alone loses at most twice their
weight. If the load gap is below one half and all traffic through
i also uses j, the compatible remainder exceeds the split optimum. -/
theorem bypass_partner_of_gap (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (F : Stock B.G) (feas : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (i j : FourPorts) (ne : j ≠ i) (gap : load F (D.arm j) - load F (D.arm i) < 1/2) :
    ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i) = true ∧ z.1.uses (D.arm j) = false := by
  classical
  by_contra! none
  have cover (z) (mem : z ∈ F) (pos : 0 < z.2) (hi : z.1.uses (D.arm i) = true) :
      z.1.uses (D.arm j) = true := by
    cases hj : z.1.uses (D.arm j)
    · exact (none z mem pos hi hj).elim
    · rfl
  let T := F.filter (keep (D.arm i) (D.arm j))
  have valid : Feasible B.G B.c T := ⟨fun z hz => feas.1 z (List.mem_filter.mp hz).1,
    fun e => (filtered_load F _ _ e feas.1).trans (feas.2 e)⟩
  obtain ⟨σ,li,rj⟩ := align i j ne
  have bound := CenterSplit.Locked.fixed_pair_value B (D.permuted σ) dual T valid (by
    intro z hz _
    change z.1.uses (D.arm (σ (0,false))) = true ↔ z.1.uses (D.arm (σ (0,true))) = true
    rw [li,rj]
    have eq := (List.mem_filter.mp hz).2
    rw [show z.1.uses (D.arm i) = z.1.uses (D.arm j) from by simpa [keep] using eq])
  have saved : value F ≤ value T + 2 * (load F (D.arm j) - load F (D.arm i)) :=
    filtered_value F _ _ feas.1 cover
  rw [(ceiling_iff_saturated feas).mpr sat] at saved
  linarith

theorem bypass_partner_above_half (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (F : Stock B.G) (feas : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (i j : FourPorts) (ne : j ≠ i) (heavy : 1/2 < load F (D.arm i)) :
    ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i) = true ∧ z.1.uses (D.arm j) = false := by
  apply bypass_partner_of_gap B dual D F feas sat i j ne
  have cap : load F (D.arm j) ≤ 1 := by simpa [B.one] using feas.2 (D.arm j)
  linarith

/-- A full leg always has a positive route avoiding any one prescribed
other leg of the star. -/
theorem bypass_partner (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (F : Stock B.G) (feas : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (i j : FourPorts) (ne : j ≠ i) (full : load F (D.arm i) = 1) :
    ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i) = true ∧ z.1.uses (D.arm j) = false :=
  bypass_partner_above_half B dual D F feas sat i j ne (by rw [full]; norm_num)

/-- Removing any prescribed partner still leaves a positive route through
a leg loaded above one half, so two distinct partners are used. -/
theorem active_partners_above_half (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i : FourPorts) (heavy : 1/2 < load F (D.arm i)) :
    ∃ a b : FourPorts, a ≠ i ∧ b ≠ i ∧ b ≠ a ∧
      ∀ j ∈ [a,b], ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i)=true ∧ z.1.uses (D.arm j)=true := by
  have another (p : Route B.G) (used : p.uses (D.arm i) = true) : ∃ j, j ≠ i ∧ p.uses (D.arm j) = true := by
    obtain ⟨k,hk⟩ := slot_bijective.2 i
    have use : p.uses ((ports D).edge k) = true := by change p.uses (D.arm (slot k)) = true; rwa [hk]
    obtain ⟨l,ne,hit⟩ := other_used D B.one p k use
    exact ⟨slot l, fun eq => ne (slot_bijective.1 (eq.trans hk.symm)),hit⟩
  obtain ⟨z,mz,pz,iz,_⟩ := bypass_partner_above_half B dual D F feas sat i (i.1,!i.2) (by rcases i with ⟨k,w⟩; cases w <;> simp) heavy
  obtain ⟨a,ai,az⟩ := another z.1 iz
  obtain ⟨w,mw,pw,iw,notA⟩ := bypass_partner_above_half B dual D F feas sat i a ai heavy
  obtain ⟨b,bi,bw⟩ := another w.1 iw
  have ba : b ≠ a := by rintro rfl; simp_all
  refine ⟨a,b,ai,bi,ba,?_⟩
  intro j hj
  rcases (by simpa using hj : j=a ∨ j=b) with rfl|rfl
  · exact ⟨z,mz,pz,iz,az⟩
  · exact ⟨w,mw,pw,iw,bw⟩
/-- Two distinct partner edges of a price-four leg loaded above half, each witnessed
by a positive route in this same stock. -/
theorem active_zero_partners_above_half (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (i : FourPorts) (four : price f (D.arm i) = 4) (heavy : 1/2 < load F (D.arm i)) :
    ∃ a b : FourPorts, a ≠ i ∧ b ≠ i ∧ b ≠ a ∧
      (∀ j ∈ [a,b], price f (D.arm j) = 0 ∧ ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i) = true ∧ z.1.uses (D.arm j) = true) := by
  obtain ⟨a,b,ai,bi,ba,turns⟩ := active_partners_above_half B dual D F feas sat i heavy
  have zero (j : FourPorts) (ne : j ≠ i) (p : Route B.G × ℝ) (mem : p ∈ F)
      (pos : 0<p.2) (ii : p.1.uses (D.arm i) = true) (jj : p.1.uses (D.arm j) = true) :
      price f (D.arm j) = 0 := by
    by_cases high : 0 < price f (D.arm j)
    · have skip := excludes_other_positive f p.1 (D.arm.injective.ne ne.symm) ii four high (geo p mem pos)
      exact False.elim (Bool.noConfusion (jj.symm.trans skip))
    · omega
  refine ⟨a,b,ai,bi,ba,?_⟩
  intro j hj
  obtain ⟨z,mem,pos,ii,jj⟩ := turns j hj
  have ji : j ≠ i := by rcases (by simpa using hj : j=a ∨ j=b) with rfl|rfl <;> assumption
  exact ⟨zero j ji z mem pos ii jj,z,mem,pos,ii,jj⟩

theorem active_zero_partners (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (i : FourPorts) (four : price f (D.arm i) = 4) (full : load F (D.arm i) = 1) :
    ∃ a b : FourPorts, a ≠ i ∧ b ≠ i ∧ b ≠ a ∧
      (∀ j ∈ [a,b], price f (D.arm j) = 0 ∧ ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i) = true ∧ z.1.uses (D.arm j) = true) :=
  active_zero_partners_above_half B dual D f F feas sat geo i four (by rw [full]; norm_num)

end
end Multiflow.DoubleClique.Island.PriceFour
