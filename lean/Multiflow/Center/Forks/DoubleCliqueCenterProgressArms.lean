import Multiflow.Center.Configuration.DoubleCliqueCenterProgress

/-! The algorithms tested all three split pairs. If a normalized
unique-center vertex has no terminal arm, one of these tests must succeed. -/
namespace Multiflow.DoubleClique.Island.CenterProgress.Input
noncomputable section
open scoped Classical
open CenterSplit Finset
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
open private real_tight from Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryPaid
variable {n m : ℕ}

section
variable (B : Input n m) {v : Fin B.G.nV} (D : FourFork B.G B.c v)


def StarStock (ε : ℝ) (F : Stock B.G) : Prop :=
  Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ ∀ e, load F e ≤ D.starCapacity ε e

private theorem stock_at {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (dual : PinnedDuality B.G)
    (prices : ∀ f, terminalCeiling B.G B.c ≤ D.uniformPrice ε f) : ∃ F, B.StarStock D ε F := by
  have small (e) : D.starCapacity ε e ≤ B.c e := by
    cases Classical.em (e ∈ D.armSet) with
    | inl h => simp [FourFork.starCapacity,h,B.one,h0]
    | inr h => simp [FourFork.starCapacity,h]
  have pos (e) : 0 ≤ D.starCapacity ε e := by
    unfold FourFork.starCapacity
    split_ifs <;> first | positivity | linarith
  obtain ⟨F,f,nn,cap,eq⟩ := dual _ pos
  have valid : Feasible B.G B.c F := ⟨nn,fun e => (cap e).trans (small e)⟩
  exact ⟨F,valid,(ceiling_iff_saturated valid).mp
    ((value_le_ceiling valid).antisymm ((prices f).trans_eq eq.symm)),cap⟩

private theorem two_labels (f : Pinned B.G) :
    ∃ h : Pinned B.G, D.exteriorScore h = D.exteriorScore f ∧
      D.starScore h ≤ D.starScore f ∧ D.starScore h ≤ D.starScore (D.atSite f .center) := by
  rcases le_total (D.starScore f) (D.starScore (D.atSite f .center)) with le|le
  · exact ⟨f,rfl,le_rfl,le⟩
  · exact ⟨_,D.exterior_unchanged ..,le,le_rfl⟩

private theorem central_price (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i)) (ε : ℝ) :
    D.uniformPrice ε (SaturatedCenter.pin B.G) = terminalCeiling B.G B.c := by
  have zero : D.starScore (SaturatedCenter.pin B.G) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [D.length_arm,SaturatedCenter.pin_ordinary D.ordinary,SaturatedCenter.pin_ordinary (unarmed i)]
    norm_num [siteDist]
  have top := B.centerCost
  rw [D.oldPrice_eq,zero,add_zero] at top
  simp [D.uniformPrice_eq,zero,top]

theorem unarmed_quarter_prices (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i))
    (f : Pinned B.G) : terminalCeiling B.G B.c ≤ D.uniformPrice (1/4) f := by
  obtain ⟨h,ext,le,small⟩ := two_labels B D f
  have compare : D.uniformPrice (1/4) h ≤ D.uniformPrice (1/4) f := by
    rw [D.uniformPrice_eq,D.uniformPrice_eq,ext]
    linarith
  apply le_trans _ compare
  by_cases eq : h = SaturatedCenter.pin B.G
  · rw [eq,central_price B D unarmed]
  · have gap := B.price_gap h eq
    rw [D.oldPrice_eq] at gap
    rw [D.uniformPrice_eq]
    linarith [small.trans (D.center_star_le f)]

theorem unarmed_quarter_stock (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i))
    (dual : PinnedDuality B.G) : ∃ F, B.StarStock D (1/4) F :=
  stock_at B D (by norm_num) (by norm_num) dual (unarmed_quarter_prices B D unarmed)

/-- At the boundary all four port labels and one common optimal stock are
specified, and all competing labels at the vertex satisfy the same star test. -/
theorem unarmed_star_alternative (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i))
    (dual : PinnedDuality B.G) :
    (∃ F, B.StarStock D (2/7) F) ∨
      ∃ (f : Pinned B.G) (F : Stock B.G), f.val v = .center ∧ B.StarStock D (1/4) F ∧
        D.uniformPrice (1/4) f = value F ∧ pinnedCost B.c f = terminalCeiling B.G B.c + 1 ∧
        (∀ i, ∃ t, f.val (D.neighbor i) = natural t) ∧
        (∀ p, 4 ≤ D.starScore (D.atSite f p)) ∧ ∀ i, load F (D.arm i) = 3/4 := by
  classical
  by_cases possible : ∀ f, terminalCeiling B.G B.c ≤ D.uniformPrice (2/7) f
  · exact Or.inl (stock_at B D (by norm_num) (by norm_num) dual possible)
  right
  push_neg at possible
  obtain ⟨f,fail⟩ := possible
  obtain ⟨h,ext,le,small⟩ := two_labels B D f
  have fail' : D.uniformPrice (2/7) h < terminalCeiling B.G B.c := by
    rw [D.uniformPrice_eq] at fail ⊢
    linarith [ext]
  have diff : h ≠ SaturatedCenter.pin B.G := by
    intro eq
    rw [eq,central_price B D unarmed] at fail'
    exact (lt_irrefl _ fail')
  have hle := small.trans (D.center_star_le f)
  have gap := B.price_gap h diff
  rw [D.uniformPrice_eq] at fail'
  obtain ⟨k,hk⟩ := D.star_half_value h
  have big : 7 < (k : ℝ) := by linarith [D.oldPrice_eq h]
  have bigN : 7 < k := by exact_mod_cast big
  have kge : (8 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt bigN
  have four : D.starScore h = 4 := by linarith
  have centerFour : D.starScore (D.atSite f .center) = 4 := le_antisymm (D.center_star_le f) (four ▸ small)
  have eu : InnerEuler B.G B.c := by
    intro w ow
    rw [B.normal.2 w ow]
    exact ⟨2,rfl⟩
  have ceiling := B.centerCost
  obtain ⟨a,ha⟩ := pinnedCost_integer_of_euler B.c eu (SaturatedCenter.pin B.G)
  obtain ⟨b,hb⟩ := pinnedCost_integer_of_euler B.c eu h
  have upper : (b : ℝ) < a + 2 := by linarith [D.oldPrice_eq h]
  have intUpper : b < a + 2 := by exact_mod_cast upper
  have weak : b ≤ a + 1 := by omega
  have upper' : (b : ℝ) ≤ a + 1 := by exact_mod_cast weak
  have exactCost : pinnedCost B.c h = terminalCeiling B.G B.c + 1 := by linarith
  let g := D.atSite f .center
  have exterior : D.exteriorScore g = D.exteriorScore h := (D.exterior_unchanged f .center).trans ext.symm
  have gFour : D.starScore g = 4 := centerFour
  have atQuarter : D.uniformPrice (1/4) g = terminalCeiling B.G B.c := by
    rw [D.uniformPrice_eq,exterior,gFour]
    linarith [D.oldPrice_eq h]
  obtain ⟨F,hF⟩ := unarmed_quarter_stock B D unarmed dual
  have val := (ceiling_iff_saturated hF.1).mpr hF.2.1
  have tight := atQuarter.trans val.symm
  refine ⟨g,F,D.atSite_here ..,hF,tight,?_,?_,?_,?_⟩
  · rw [D.oldPrice_eq,exterior,gFour]
    linarith [D.oldPrice_eq h]
  · intro i
    change ∃ t, (if D.neighbor i = v then Site.center else f.val (D.neighbor i)) = natural t
    rw [if_neg (D.away i)]
    exact D.recover_naturals f centerFour i
  · intro p
    have lo := unarmed_quarter_prices B D unarmed (D.atSite g p)
    rw [D.uniformPrice_eq,D.exterior_unchanged] at lo
    rw [D.uniformPrice_eq,gFour] at atQuarter
    linarith
  · intro i
    have l1 : lengthOf g.val (D.arm i) = 1 := by
      obtain ⟨t,ht⟩ := D.recover_naturals f centerFour i
      change lengthOf (D.atSite f .center).val (D.arm i) = _
      rw [D.atSite_arm,ht]
      cases t <;> norm_num [natural,siteDist]
    have cap := hF.2.2 (D.arm i)
    have bound : D.starCapacity (1/4) (D.arm i) = 3/4 := by norm_num [FourFork.starCapacity,D.mem_armSet]
    rcases cap.eq_or_lt with eq | slack
    · exact eq.trans bound
    · have zero := zero_price_of_slack _ (pinned_admissible g.val g.property) F hF.1.1 _
        hF.2.2 tight.symm slack
      linarith

end

/-- The boundary case of the quarter shave forces a lossless split. -/
theorem unarmed_two_sevenths (B : Input n m)
    {w : Fin B.G.nV} (D : FourFork B.G B.c w)
    (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i))
    (dual : ∀ H : Network n m, PinnedDuality H) : ∃ F, B.StarStock D (2/7) F := by
  rcases B.unarmed_star_alternative D unarmed (dual B.G) with yes | ⟨τ,F,zcenter,stock,tight,_,_,best,full⟩
  · exact yes
  exfalso
  have starMin (s : Site n m) : 8 ≤ ∑ i, siteDist s (τ.val (D.neighbor i)) := by
    have h := best s
    simp only [FourFork.starScore,D.atSite_arm,← sum_div] at h
    exact_mod_cast (show (8:ℝ) ≤ ∑ i, (siteDist s (τ.val (D.neighbor i)) : ℝ) by linarith)
  obtain ⟨y,h,σ,paired⟩ := FourPorts.matching (fun i => τ.val (D.neighbor i)) starMin
  let P := D.permuted σ
  have eq (i : FourPorts) : τ.val (P.neighbor i) = natural (y (σ i)) := h _
  have priced (i : FourPorts) : lengthOf τ.val (P.arm i) = 1 := by
    rw [P.length_arm,zcenter,eq]
    cases y (σ i) <;> norm_num [natural,siteDist]
  have geo (z) (hz : z ∈ F) (hp : 0 < z.2) :
      pathLength (lengthOf τ.val) z.1 = (dist z.1.src z.1.dst : ℝ) :=
    real_tight _ (pinned_admissible τ.val τ.property) _ F stock.1.1 stock.2.2 tight.le hz hp
  obtain ⟨k,g,S,pos,_,_,score,loss,_⟩ := B.split_certificate P (dual P.network)
  have lower := P.tight_child_price B.one τ (fun j => by rw [eq,eq,natural_distance,paired])
    priced F stock.1 (fun i => full (σ i)) geo g
  have top := (ceiling_iff_saturated stock.1).mpr stock.2.1
  rw [top,← score] at lower
  have strict : (0:ℝ) < k := by exact_mod_cast pos
  linarith


/-- Each fork has a physical edge to a terminal. -/
theorem terminal_neighbor (B : Input n m)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ i t, D.neighbor i = B.G.terminal t := by
  classical
  by_contra! no
  obtain ⟨F,valid,sat,cap⟩ := B.unarmed_two_sevenths D no dual
  obtain ⟨a,f,X,ha,_,_,fx,ceA,_⟩ := B.split_certificate (D.permuted (Equiv.refl _)) (dual _)
  obtain ⟨b,g,Y,hb,_,_,gy,ceB,_⟩ := B.split_certificate (D.permuted uncross) (dual _)
  obtain ⟨c,h,Z,hc,_,_,hz,ceC,_⟩ := B.split_certificate (D.permuted outsidePair) (dual _)
  have ports (i) : load F (D.arm i) ≤ 5/7 := by
    simpa only [FourFork.starCapacity,D.mem_armSet,if_true,show (1:ℝ)-2/7=5/7 by norm_num] using cap (D.arm i)
  have prices := three_child_costs D B.one F valid (5/7) (by norm_num) ports f g h
  rw [(ceiling_iff_saturated valid).mpr sat] at prices
  have pa : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have pb : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have pc : (1 : ℝ) ≤ c := by exact_mod_cast hc
  linarith

section
variable (B : Input n m)
private theorem unique_star (D : FourFork B.G B.c v) (p : Site n m) (different : p ≠ .center) :
    (∑ i, siteDist .center ((SaturatedCenter.pin B.G).val (D.neighbor i))) <
      ∑ i, siteDist p ((SaturatedCenter.pin B.G).val (D.neighbor i)) := by
  let f := SaturatedCenter.pin B.G
  have hz := SaturatedCenter.pin_ordinary (G := B.G) D.ordinary
  change f.val v = .center at hz
  have diff : D.atSite f p ≠ f := by
    intro eq
    apply different
    exact (D.atSite_here f p).symm.trans ((congrArg (fun a : Pinned B.G => a.val v) eq).trans hz)
  have gap := B.price_gap _ diff
  have top : pinnedCost B.c f = terminalCeiling B.G B.c := B.centerCost
  rw [← top,D.oldPrice_eq,D.oldPrice_eq,D.exterior_unchanged] at gap
  have h : D.starScore f < D.starScore (D.atSite f p) := by linarith
  simp only [FourFork.starScore,D.atSite_arm,D.length_arm,hz,← Finset.sum_div] at h
  change (∑ i, siteDist .center (f.val (D.neighbor i))) < ∑ i, siteDist p (f.val (D.neighbor i))
  exact_mod_cast (show (∑ i, (siteDist .center (f.val (D.neighbor i)) : ℝ)) <
    ∑ i, (siteDist p (f.val (D.neighbor i)) : ℝ) by linarith)

theorem terminal_arm_pair (D : FourFork B.G B.c v)
    {s t : Terminal n m} (a : D.neighbor (0,false) = B.G.terminal s)
    (b : D.neighbor (0,true) = B.G.terminal t) : dist s t = 2 := by
  by_contra bad
  have common : ∃ p : Site n m, p ≠ .center ∧
      siteDist p (natural s) + siteDist p .center = 2 ∧
      siteDist p (natural t) + siteDist p .center = 2 := by
    cases s with
    | inl i =>
      cases t with
      | inl j =>
        by_cases eq : i = j
        · subst j
          exact ⟨.left i,by simp,by simp [natural,siteDist,leftPrice],by simp [natural,siteDist,leftPrice]⟩
        · simp [dist,eq] at bad
      | inr j => exact ⟨.midpoint i j,by simp,by simp [natural,siteDist,leftPrice],by simp [natural,siteDist,rightPrice]⟩
    | inr j =>
      cases t with
      | inr k =>
        by_cases eq : j = k
        · subst k
          exact ⟨.right j,by simp,by simp [natural,siteDist,rightPrice],by simp [natural,siteDist,rightPrice]⟩
        · simp [dist,eq] at bad
      | inl i => exact ⟨.midpoint i j,by simp,by simp [natural,siteDist,rightPrice],by simp [natural,siteDist,leftPrice]⟩
  obtain ⟨p,np,h₁,h₂⟩ := common
  let f := SaturatedCenter.pin B.G
  have h := unique_star B D p np
  have cent (u : Terminal n m) : siteDist .center (natural u) = 2 := by cases u <;> rfl
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,a,b,
    (SaturatedCenter.pin B.G).property,cent] at h
  have u := siteDist_triangle p .center (f.val (D.neighbor (1,true)))
  have w := siteDist_triangle p .center (f.val (D.neighbor (1,false)))
  dsimp only [f] at u w
  omega


end
end
end Multiflow.DoubleClique.Island.CenterProgress.Input
