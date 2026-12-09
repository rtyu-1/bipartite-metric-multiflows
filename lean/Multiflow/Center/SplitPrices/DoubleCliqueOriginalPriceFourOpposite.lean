import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourCharges

/-! Two full price-four legs at one ordinary vertex would give a
lossless physical split. This applies to physical true arms as well as
ordinary edges. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open Finset CenterSplit SplitMetric CenterSplit.Rooted
open private d_symm d_nonneg d_triangle d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private shape chain framed edge_on from Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute
open private price_arm ordinary_ends from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private align from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPartners
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def high (i : Fin 4) : Bool := i==0 || i==2
private def fee (s x : Site n m) (h : Bool) : ℝ := if h then d s x - 4 else 4 - d s x

private theorem pay (s a b x y : Site n m) (hi hj : Bool) (apart : ¬(hi=true ∧ hj=true))
    (endI : hi=true → b=s) (endJ : hj=true → a=s) (via : d a s + d s b ≤ 4) :
    d a b ≤ d a x + d y b + fee s x hi + fee s y hj := by
  cases hi <;> cases hj
  · simp only [fee,Bool.false_eq_true,if_false]
    have tx := d_triangle s a x
    have ty := d_triangle s b y
    rw [d_symm s a] at tx
    rw [d_symm b y] at ty
    linarith only [via,tx,ty,d_le a b]
  · rw [endJ rfl]
    simp only [fee,Bool.false_eq_true,if_false,if_true]
    linarith only [d_triangle s y b]
  · rw [endI rfl]
    simp only [fee,Bool.false_eq_true,if_false,if_true]
    have tri := d_triangle a x s
    rw [d_symm x s] at tri
    rw [d_symm y s]
    linarith only [tri]
  · exact (apart ⟨rfl,rfl⟩).elim

private theorem signed_route (D : FourFork G c v) (one : ∀ e,c e=1) (f g : Pinned G) (s : Terminal n m)
    (root : f.val v = natural s) (long : ∀ i, high i = true →
      3 ≤ siteDist (f.val v) (f.val ((ports D).neighbor i)))
    (p : Route G) (geo : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ)) :
    2*(dist p.src p.dst : ℝ) ≤ pathSum
      (legPrice (ports D) g (fun i => fee (natural s) (g.val ((ports D).neighbor i)) (high i))) p.steps := by
  let P := ports D
  let L := atPorts D g
  let K (i : Fin 4) := fee (natural s) (L i) (high i)
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  change _ ≤ pathSum (legPrice P g K) p.steps
  have rwReward : d (natural p.src) (natural p.dst) = 2*(dist p.src p.dst : ℝ) := by
    unfold d
    exact_mod_cast natural_distance p.src p.dst
  rw [← rwReward]
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm with out|⟨i,j,ne,⟨T⟩⟩
  · rw [legPrice_off P g K _ out]
    simpa only [g.property] using chain g p.steps p.walksTo
  · have total := framed f p geo
    rw [shape T,edge_on,edge_on,← rwReward] at total
    have a := chain f T.head T.left
    have b := chain f T.tail T.right
    rw [f.property] at a b
    have ca := d_triangle (natural p.src) (f.val (P.neighbor i)) (f.val v)
    have cb := d_triangle (f.val v) (f.val (P.neighbor j)) (natural p.dst)
    rw [d_symm (f.val (P.neighbor i)) (f.val v)] at ca
    change pathSum (edgeMetric f) T.head + d (f.val v) (f.val (P.neighbor i)) +
      d (f.val v) (f.val (P.neighbor j)) + pathSum (edgeMetric f) T.tail = _ at total
    have val (k) (hk : high k = true) : 3 ≤ d (f.val v) (f.val (P.neighbor k)) := by unfold d; exact_mod_cast long k hk
    have close {a b : Terminal n m} (h : d (natural a) (natural b) ≤ 1) : natural a=natural b := by
      have le : siteDist (natural a) (natural b) ≤ 1 := by unfold d at h; exact_mod_cast h
      apply (siteDist_eq_zero _ _).mp
      rw [natural_distance] at le ⊢
      omega
    have ua := d_nonneg (natural p.src) (f.val (P.neighbor i))
    have ub := d_nonneg (f.val (P.neighbor j)) (natural p.dst)
    have maxD := d_le (natural p.src) (natural p.dst)
    have apart : ¬(high i=true ∧ high j=true) := by
      rintro ⟨hi,hj⟩
      linarith only [val i hi,val j hj,total,a,b,maxD,ua,ub]
    have endI (hi : high i=true) : natural p.dst = natural s := by
      apply Eq.symm
      apply close
      rw [← root]
      linarith only [val i hi,total,a,b,maxD,ua,cb]
    have endJ (hj : high j=true) : natural p.src = natural s := by
      apply close
      rw [← root]
      linarith only [val j hj,total,a,b,maxD,ub,ca]
    have via : d (natural p.src) (natural s) + d (natural s) (natural p.dst) ≤ 4 := by
      rw [← root]
      linarith only [total,a,b,ca,cb,maxD]
    have turnPrice := pay (natural s) (natural p.src) (natural p.dst) (L i) (L j) (high i) (high j) apart endI endJ via
    have left := chain g T.head T.left
    have right := chain g T.tail T.right
    rw [g.property] at left right
    change d (natural p.src) (L i) ≤ _ at left
    change d (L j) (natural p.dst) ≤ _ at right
    rw [shape T,legPrice_on _ _ _ inj,legPrice_on _ _ _ inj,legPrice_off P g K _ T.leftOutside,legPrice_off P g K _ T.rightOutside]
    dsimp only [K]
    linarith only [turnPrice,left,right]

private theorem no_two_at_slots (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (s : Terminal n m) (root : f.val x = natural s)
    (long : ∀ k, high k=true → 3 ≤ price f ((ports D).edge k))
    (heavy : 3/2 < load F ((ports D).edge 0) + load F ((ports D).edge 2)) : False := by
  let P := ports D
  let σ := Equiv.refl FourPorts
  obtain ⟨p,S,_,_,pr,loss⟩ := B.every_split_unit_loss (D.permuted σ) dual
  let g := extension D σ p
  let L := atPorts D g
  have labeled (k) (h : high k=true) : 3 ≤ siteDist (f.val x) (f.val (P.neighbor k)) := by
    have paid := long k h
    change 3 ≤ price f (D.arm (slot k)) at paid
    rcases D.joined (slot k) with e|e <;> simpa [P,ports,price,e,siteDist_symm] using paid
  let K (k : Fin 4) := fee (natural s) (L k) (high k)
  have stock := charge_four_legs D g K F feas (fun z mem pos => signed_route D B.one f g s root labeled z.1 (geo z mem pos))
  have cost := shortcut_total D p
  change outsideCharge D g + d (L 0) (L 1) + d (L 2) (L 3) = _ at cost
  have cap (k : Fin 4) : load F (P.edge k) ≤ 1 := by simpa [B.one] using feas.2 (P.edge k)
  have low (k : Fin 4) := mul_le_mul_of_nonneg_left (cap k) (sub_nonneg.mpr (d_le (natural s) (L k)))
  have t01 := d_triangle (natural s) (L 1) (L 0)
  have t23 := d_triangle (natural s) (L 3) (L 2)
  rw [d_symm (L 1) (L 0)] at t01
  rw [d_symm (L 3) (L 2)] at t23
  rw [(ceiling_iff_saturated feas).mpr sat,Fin.sum_univ_four] at stock
  change 2*terminalCeiling B.G B.c ≤ outsideCharge D g +
    ((d (natural s) (L 0)-4)*load F (P.edge 0) + (4-d (natural s) (L 1))*load F (P.edge 1) +
    (d (natural s) (L 2)-4)*load F (P.edge 2) + (4-d (natural s) (L 3))*load F (P.edge 3)) at stock
  have deficit (k : Fin 4) :
      (d (natural s) (L k)-4)*load F (P.edge k) ≤
        d (natural s) (L k)-4 + 4*(1-load F (P.edge k)) := by
    nlinarith only [mul_nonneg (d_nonneg (natural s) (L k)) (sub_nonneg.mpr (cap k))]
  change 3/2 < load F (P.edge 0) + load F (P.edge 2) at heavy
  linarith only [stock,cost,low 1,low 3,deficit 0,deficit 2,t01,t23,pr,loss,heavy]

/-- At an ordinary vertex labeled by a true root, two legs of doubled
price at least three have combined geodesic load at most three halves. -/
theorem natural_long_load_le (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (s : Terminal n m) (root : f.val x=natural s)
    {i j : FourPorts} (ne : j ≠ i) (fi : 3 ≤ price f (D.arm i)) (fj : 3 ≤ price f (D.arm j)) :
    load F (D.arm i) + load F (D.arm j) ≤ 3/2 := by
  apply le_of_not_gt
  intro heavy
  obtain ⟨r,ri,rj⟩ := align i j ne
  let sw : Equiv.Perm FourPorts := Equiv.swap (1,false) (0,true)
  let σ := sw.trans r
  have a : σ (0,false) = i := by simpa [σ,sw,Equiv.swap_apply_def] using ri
  have b : σ (1,false) = j := by simpa [σ,sw,Equiv.swap_apply_def] using rj
  apply no_two_at_slots B dual (D.permuted σ) f F feas sat geo s root
  · intro k hk
    fin_cases k <;> simp [high] at hk <;> first | (change 3 ≤ price f (D.arm (σ (0,false))); rwa [a]) |
      (change 3 ≤ price f (D.arm (σ (1,false))); rwa [b])
  · change 3/2 < load F (D.arm (σ (0,false))) + load F (D.arm (σ (1,false)))
    rwa [a,b]

/-- Two price-four legs at an ordinary vertex have combined load at most
three halves in any saturated stock geodesic for the pin. -/
theorem joint_load_le (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    {i j : FourPorts} (ne : j ≠ i) (fi : price f (D.arm i) = 4) (fj : price f (D.arm j) = 4) :
    load F (D.arm i) + load F (D.arm j) ≤ 3/2 := by
  obtain ⟨s,_,root,_,_⟩ := natural_pair (show siteDist (f.val x) (f.val (D.neighbor i))=4 by rwa [← price_arm])
  exact natural_long_load_le B dual D f F feas sat geo s root ne (by omega) (by omega)

/-- At most one fully loaded physical leg has doubled price four at any
ordinary node. In particular a second price-four true arm is excluded. -/
theorem no_two_full (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    {i j : FourPorts} (ne : j ≠ i) (fi : price f (D.arm i) = 4) (fj : price f (D.arm j) = 4)
    (ui : load F (D.arm i) = 1) (uj : load F (D.arm j) = 1) : False := by
  have h := joint_load_le B dual D f F feas sat geo ne fi fj
  rw [ui,uj] at h
  norm_num at h

/-- At either endpoint of a remote full four-edge, the actual true arm
is to the opposite terminal class. All other ordinary legs are zero
and carry positive traffic turning onto that four-edge in the same stock. -/
theorem mixed_gate (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G)
    {e : Fin B.G.nE} (oe : IsOrdinaryEdge B.G e) (W : Witness B f e)
    (i : FourPorts) (four : price f (D.arm i) = 4) (remote : D.arm i ≠ e)
    (ordinary : CutParity.Ordinary B.G (D.neighbor i)) :
    ∃ (s t : Terminal n m) (h : FourPorts), f.val x = natural s ∧ D.neighbor h = B.G.terminal t ∧
      dist s t = 1 ∧ h ≠ i ∧ (∀ j, j ≠ h → CutParity.Ordinary B.G (D.neighbor j)) ∧
      ∀ j, j ≠ h → j ≠ i → price f (D.arm j) = 0 ∧
        ∃ z ∈ W.stock, 0<z.2 ∧ z.1.uses (D.arm i) = true ∧ z.1.uses (D.arm j) = true := by
  have full := W.full _ remote (by omega)
  have actual : siteDist (f.val x) (f.val (D.neighbor i)) = 4 := by rwa [price_arm] at four
  obtain ⟨s,_,root,_,_⟩ := natural_pair actual
  obtain ⟨h,t,arm,hi,unique,others⟩ := full_gate B dual D f W.stock W.feasible W.saturated W.geodesic i four full ordinary
  have noArm := B.no_own_arm_at_heavy_long dual D.ordinary ordinary _ (D.joined i) f s root (by omega)
    W.stock W.feasible W.saturated W.geodesic (by rw [full]; norm_num)
  have diff : s ≠ t := by
    rintro rfl
    exact noArm ⟨D.arm h,arm ▸ D.joined h⟩
  have truePrice : price f (D.arm h) = 2*dist s t := by rw [price_arm,root,arm,f.property,natural_distance]
  have notShaved : D.arm h ≠ e := by
    intro eq
    have endOrd := (ordinary_ends oe (eq ▸ D.joined h)).2
    exact endOrd t arm
  have notSame : dist s t ≠ 2 := by
    intro two
    have highArm : price f (D.arm h) = 4 := by omega
    have fullArm := W.full _ notShaved (by omega)
    exact no_two_full B dual D f W.stock W.feasible W.saturated W.geodesic hi four highArm full fullArm
  have mixed : dist s t = 1 := by
    cases s <;> cases t <;> simp_all [dist]
  exact ⟨s,t,h,root,arm,mixed,hi,unique,others⟩

end
end Multiflow.DoubleClique.Island.PriceFour
