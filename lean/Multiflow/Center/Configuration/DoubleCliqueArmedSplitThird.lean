import Multiflow.Center.Configuration.DoubleCliqueArmedSplitRootedRoute

/-! Summing the signed prices on a genuine threshold stock strictly
beats the exact one-unit loss of the corresponding complete split. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterSplit.Rooted
noncomputable section
open scoped Classical
open Finset SplitMetric
open private d_nonneg d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private weightedLength interchange from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem stock_bound (F : Stock G) (l : Fin G.nE → ℝ) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (rows : ∀ z ∈ F, 0 < z.2 → 2*(dist z.1.src z.1.dst : ℝ) ≤ pathSum l z.1.steps) :
    2*value F ≤ ∑ e, l e * load F e := by
  rw [← interchange]
  induction F with
  | nil => simp [weightedLength,value]
  | cons z F ih =>
    have p := nn z List.mem_cons_self
    have pay : (2 * (dist z.1.src z.1.dst : ℝ)) * z.2 ≤ pathLength l z.1 * z.2 := by
      rcases p.eq_or_lt with eq|pos
      · simp [← eq]
      · apply mul_le_mul_of_nonneg_right _ p
        simpa only [pathLength_eq_steps,pathSum,List.map_map,Function.comp_def] using rows z List.mem_cons_self pos
    change 2*((dist z.1.src z.1.dst : ℝ)*z.2 + value F) ≤ pathLength l z.1*z.2 + weightedLength l F
    rw [mul_add,←mul_assoc]
    exact add_le_add pay (ih (fun q h => nn q (.tail _ h)) (fun q h => rows q (.tail _ h)))

private theorem injective_arms (D : FourFork G c v) : Function.Injective (ports D).edge :=
  D.arm.injective.comp slot_bijective.1

private theorem summed_fees (D : FourFork G c v) (g : Pinned G) (F : Stock G)
    (feas : Feasible G c F) (one : ∀ e, c e = 1) :
    let P := ports D
    let L := atPorts D g
    ∑ e, signed P g e * load F e ≤ outsideCharge D g +
      d (L 0) (L 1) + d (L 2) (L 3) + 4*(1-load F (P.edge 1)) := by
  let P := ports D
  let L := atPorts D g
  let budget (e : Fin G.nE) := signed P g e * load F e
  let legs : Fin 4 ↪ Fin G.nE := ⟨P.edge,injective_arms D⟩
  have set_eq : univ.map legs = D.armSet := by
    ext e
    simpa [legs] using range_ports D e
  have full : (∑ e, budget e) =
      (∑ e ∈ univ \ D.armSet, budget e) + ∑ i : Fin 4, fee L i * load F (P.edge i) := by
    rw [← sum_sdiff (subset_univ D.armSet),← set_eq,sum_map]
    simp only [budget,legs,Function.Embedding.coeFn_mk,signed_arm P (injective_arms D),L,atPorts,P]
    rfl
  have ext : (∑ e ∈ univ \ D.armSet, budget e) ≤ outsideCharge D g := by
    rw [outside_eq]
    unfold FourFork.exteriorScore
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    have outside := mt (range_ports D e).mp (mem_sdiff.mp he).2
    change signed P g e * load F e ≤ 2 * (lengthOf g.val e * _)
    rw [signed,dif_neg outside]
    have p := mul_le_mul_of_nonneg_left (feas.2 e) (d_nonneg (g.val (G.edge e).1) (g.val (G.edge e).2))
    dsimp only [edgeMetric,d,lengthOf] at p ⊢
    linarith
  have cap (k : Fin 4) : load F (P.edge k) ≤ 1 := by simpa [one] using feas.2 (P.edge k)
  have u0 := mul_le_mul_of_nonneg_left (cap 0) (d_nonneg (L 0) (L 2))
  have u3 := mul_le_mul_of_nonneg_left (cap 3) (d_nonneg (L 2) (L 3))
  have nonneg : 0 ≤ 4 - d (L 0) (L 2) + d (L 0) (L 1) := by
    linarith only [d_le (L 0) (L 2),d_nonneg (L 0) (L 1)]
  have saved := mul_nonneg nonneg (sub_nonneg.mpr (cap 1))
  change (∑ e, budget e) ≤ outsideCharge D g + d (L 0) (L 1) + d (L 2) (L 3) + 4*(1-load F (P.edge 1))
  rw [full,Fin.sum_univ_four]
  change (∑ e ∈ univ \ D.armSet, budget e) +
    (d (L 0) (L 2)*load F (P.edge 0) + (d (L 0) (L 1)-d (L 0) (L 2))*load F (P.edge 1) +
    0*load F (P.edge 2) + d (L 2) (L 3)*load F (P.edge 3)) ≤ _
  nlinarith only [ext,u0,u3,saved]

/-- No real saturated stock geodesic for a rooted pin can load an
ordinary arm of doubled length at least three above one half. -/
theorem long_port_half (B : CenterCase n m centerOrigin) {x : Fin B.G.nV} (D : FourFork B.G B.c x)
    (dual : ∀ H : Network n m, PinnedDuality H) (s : Terminal n m)
    (own : D.neighbor (0,false) = B.G.terminal s) (f : Pinned B.G)
    (root : f.val x = natural s) (long : 3 ≤ siteDist (f.val x) (f.val (D.neighbor (0,true))))
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst) :
    load F (D.arm (0,true)) ≤ 1/2 := by
  let σ := Equiv.refl (Fin 2 × Bool)
  obtain ⟨p,S,_,_,eq,loss⟩ := B.every_split_unit_loss (D.permuted σ) dual
  let g := extension D σ p
  have arm : g.val ((ports D).neighbor 0) = natural s := by change g.val (D.neighbor (0,false)) = _; rw [own,g.property]
  have lower := stock_bound F (signed (ports D) g) feas.1 (fun z hz pos =>
    route_bound (ports D) (injective_arms D) (covers_ports D B.one) (fun t => (D.ordinary t).symm)
      s f g root arm long z.1 (geo z hz pos))
  have upper := summed_fees D g F feas B.one
  have labelAt (i : FourPorts) : (D.permuted σ).asRows.portLabel p i = g.val (D.neighbor i) := by
    rw [show g = (D.permuted σ).asRows.replacement p .center from rfl,
      (D.permuted σ).asRows.replacement_off _ _ _ (D.away _)]
    rfl
  have chord : ((D.permuted σ).asRows.chordCharge p : ℝ) =
      d (atPorts D g 0) (atPorts D g 1) + d (atPorts D g 2) (atPorts D g 3) := by
    simp only [ForkRows.chordCharge,Fin.sum_univ_two,Nat.cast_add,labelAt]
    rfl
  have exact := charge_eq D σ p
  rw [chord] at exact
  change outsideCharge D g + _ = _ at exact
  rw [(ceiling_iff_saturated feas).mpr sat] at lower
  change (∑ e, signed (ports D) g e * load F e) ≤ outsideCharge D g +
    d (atPorts D g 0) (atPorts D g 1) + d (atPorts D g 2) (atPorts D g 3) +
    4*(1-load F (D.arm (0,true))) at upper
  linarith only [eq,loss,exact,lower,upper]

end
end Multiflow.DoubleClique.Island.CenterSplit.Rooted

namespace Multiflow.DoubleClique.Island.CenterCase
noncomputable section
open scoped Classical
open Finset
variable {n m : ℕ}

/-- One full real saturated stock leaves at least one third of each
ordinary unit edge free at every specified one-arm star. -/
theorem one_arm_third_stock (B : CenterCase n m centerOrigin) {v : Fin B.G.nV} (D : FourFork B.G B.c v)
    (i : Fin 2 × Bool) (s : Terminal n m) (own : D.neighbor i = B.G.terminal s)
    (ordinary : ∀ j, j ≠ i → CutParity.Ordinary B.G (D.neighbor j))
    (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ e, load F e ≤ D.shavedArmCapacity (univ.erase i) (1/3) e := by
  rcases one_arm_first_wall B D i s own ordinary (dual _) with ok|possible
  · exact ok
  let wall := Classical.choice possible
  obtain ⟨j,ne,long,filled⟩ := wall.long
  have align : ∀ i j : Fin 2 × Bool, j ≠ i →
      ∃ σ : Equiv.Perm (Fin 2 × Bool), σ (0,false) = i ∧ σ (0,true) = j := by
    intro a b ne
    let P : Equiv.Perm (Fin 2 × Bool) := Equiv.swap (0,false) a
    have first : P (0,false) = a := Equiv.swap_apply_left _ _
    have diff : a ≠ P (0,true) := by
      rw [← first]
      exact P.injective.ne (by decide)
    refine ⟨P.trans (Equiv.swap (P (0,true)) b),?_,?_⟩
    · rw [Equiv.trans_apply,first,Equiv.swap_apply_of_ne_of_ne diff ne.symm]
    · exact Equiv.swap_apply_left _ _
  obtain ⟨σ,arm,port⟩ := align i j ne
  have high := CenterSplit.Rooted.long_port_half B (D.permuted σ) dual s
    (by change D.neighbor (σ (0,false)) = _; rw [arm,own]) wall.pin wall.root
    (by change 3 ≤ siteDist (wall.pin.val v) (wall.pin.val (D.neighbor (σ (0,true)))); rwa [port])
    wall.stock wall.feasible wall.saturated wall.geodesic
  change load wall.stock (D.arm (σ (0,true))) ≤ 1/2 at high
  rw [port,filled] at high
  rcases wall.exact_rate with h|h <;> rw [h] at high <;> norm_num at high

end
end Multiflow.DoubleClique.Island.CenterCase
