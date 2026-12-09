import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching

/-! Split a saturated route stock against arbitrary signed charges on the
four legs. Exterior charges are the actual metric lengths of the child
pin. Only the four explicitly displayed terms may have either sign. -/
namespace Multiflow.DoubleClique.Island.CenterSplit
noncomputable section
open scoped Classical
open Finset SplitMetric Rooted
open private d_nonneg from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private stock_bound from Multiflow.Center.Configuration.DoubleCliqueArmedSplitThird
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

def legPrice (P : Ports G) (g : Pinned G) (K : Fin 4 → ℝ) (e : Fin G.nE) :=
  if h : e ∈ Set.range P.edge then K h.choose else edgeMetric g e

theorem legPrice_on (P : Ports G) (g : Pinned G) (K : Fin 4 → ℝ) (inj : Function.Injective P.edge) (i) :
    legPrice P g K (P.edge i) = K i := by
  have hit : P.edge i ∈ Set.range P.edge := ⟨i,rfl⟩
  rw [legPrice,dif_pos hit,inj hit.choose_spec]

theorem legPrice_off (P : Ports G) (g : Pinned G) (K : Fin 4 → ℝ) (l : PhysicalSteps G) (out : Outside P l) :
    pathSum (legPrice P g K) l = pathSum (edgeMetric g) l := by
  unfold pathSum
  congr 1
  apply List.map_congr_left
  intro e h
  exact dif_neg (out e h)

theorem charge_four_legs (D : FourFork G c v) (g : Pinned G) (K : Fin 4 → ℝ)
    (F : Stock G) (feas : Feasible G c F)
    (rows : ∀ z ∈ F, 0<z.2 → 2*(dist z.1.src z.1.dst : ℝ) ≤ pathSum (legPrice (ports D) g K) z.1.steps) :
    2*value F ≤ outsideCharge D g + ∑ i, K i * load F ((ports D).edge i) := by
  let P := ports D
  let budget (e : Fin G.nE) := legPrice P g K e * load F e
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  let legs : Fin 4 ↪ Fin G.nE := ⟨P.edge,inj⟩
  have set_eq : univ.map legs = D.armSet := by ext e; simpa [legs] using range_ports D e
  have sum : (∑ e, budget e) = (∑ e ∈ univ \ D.armSet, budget e) + ∑ i, K i * load F (P.edge i) := by
    rw [← sum_sdiff (subset_univ D.armSet),← set_eq,sum_map]
    simp only [budget,legs,Function.Embedding.coeFn_mk,legPrice_on P g K inj]
  have ext : (∑ e ∈ univ \ D.armSet, budget e) ≤ outsideCharge D g := by
    rw [outside_eq]
    unfold FourFork.exteriorScore
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    have off := mt (range_ports D e).mp (mem_sdiff.mp he).2
    change legPrice P g K e * load F e ≤ _
    rw [legPrice,dif_neg off]
    have p := mul_le_mul_of_nonneg_left (feas.2 e) (d_nonneg (g.val (G.edge e).1) (g.val (G.edge e).2))
    dsimp only [edgeMetric,d,lengthOf] at p ⊢
    linarith
  have low := stock_bound F (legPrice P g K) feas.1 rows
  change 2*value F ≤ ∑ e, budget e at low
  rw [sum] at low
  exact low.trans (add_le_add_right ext _)

theorem shortcut_total (D : FourFork G c v) (p : Pinned (D.permuted (Equiv.refl _)).network) :
    let g := extension D (Equiv.refl _) p
    let L := atPorts D g
    outsideCharge D g + d (L 0) (L 1) + d (L 2) (L 3) = 2*pinnedCost (D.permuted (Equiv.refl _)).capacity p := by
  let σ := Equiv.refl (Fin 2 × Bool)
  let g := extension D σ p
  have labelAt (i : FourPorts) : (D.permuted σ).asRows.portLabel p i = g.val (D.neighbor i) := by
    rw [show g = (D.permuted σ).asRows.replacement p .center from rfl,(D.permuted σ).asRows.replacement_off _ _ _ (D.away _)]
    rfl
  have chord : ((D.permuted σ).asRows.chordCharge p : ℝ) =
      d (atPorts D g 0) (atPorts D g 1) + d (atPorts D g 2) (atPorts D g 3) := by
    simp only [ForkRows.chordCharge,Fin.sum_univ_two,Nat.cast_add,labelAt]
    rfl
  have cost := charge_eq D σ p
  rw [chord] at cost
  simpa only [add_assoc] using cost

end
end Multiflow.DoubleClique.Island.CenterSplit
