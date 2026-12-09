import Multiflow.Center.Configuration.DoubleCliqueCenterSplitCut
import Multiflow.Center.Configuration.DoubleCliqueCenterSplitPrice
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyDebits
import Multiflow.Model.TerminalMetrics.DoubleCliqueStarPrices
import Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric

/-! Express the six shortcut prices of the three actual children in the
same port numbering as the four-port inequality. -/
namespace Multiflow.DoubleClique.Island.CenterSplit
noncomputable section
open scoped Classical
open Finset
open private label from Multiflow.Existence.Splitting.DoubleCliqueLoopReduction
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
  (D : FourFork G c v)

def slot : Fin 4 → FourPorts := ![(0,false),(0,true),(1,false),(1,true)]
theorem slot_bijective : Function.Bijective slot := by decide +kernel

def ports : Ports G where
  center := v
  edge i := D.arm (slot i)
  neighbor i := D.neighbor (slot i)
  joins i := D.joined (slot i)

theorem range_ports (e : Fin G.nE) : e ∈ Set.range (ports D).edge ↔ e ∈ D.armSet := by
  constructor
  · rintro ⟨i,rfl⟩
    exact D.mem_armSet _
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    obtain ⟨i,rfl⟩ := slot_bijective.2 j
    exact ⟨i,rfl⟩

theorem covers_ports (one : ∀ e, c e = 1) (e w) (join : G.Joins e (ports D).center w) :
    e ∈ Set.range (ports D).edge := by
  apply (range_ports D e).mpr
  have inc : (G.edge e).1 = v ∨ (G.edge e).2 = v := by
    rcases join with h|h <;> simp [h,ports]
  obtain ⟨i,rfl⟩ := D.cover e (by rw [one]; decide) inc
  exact D.mem_armSet _

def uncross : Equiv.Perm FourPorts := Equiv.swap (0,true) (1,false)
def outsidePair : Equiv.Perm FourPorts := Equiv.swap (0,true) (1,true)

theorem permuted_arms (σ : Equiv.Perm FourPorts) : (D.permuted σ).armSet = D.armSet := by
  ext e
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact D.mem_armSet (σ i)
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨σ.symm i,mem_univ _,by change D.arm (σ (σ.symm i)) = _; simp⟩

def outsideCharge (f : Pinned G) : ℝ :=
  ∑ e, (c e : ℝ) * (if e ∈ Set.range (ports D).edge then 0 else
    SplitMetric.d (f.val (G.edge e).1) (f.val (G.edge e).2))

theorem outside_eq (f : Pinned G) :
    outsideCharge D f = 2 * D.exteriorScore f := by
  unfold outsideCharge FourFork.exteriorScore
  rw [Finset.mul_sum]
  rw [← sum_sdiff (f := fun e => (c e : ℝ) * (if e ∈ Set.range (ports D).edge then (0 : ℝ)
    else SplitMetric.d (f.val (G.edge e).1) (f.val (G.edge e).2))) (subset_univ D.armSet)]
  have zero : (∑ e ∈ D.armSet, (c e : ℝ) * (if e ∈ Set.range (ports D).edge then 0
      else SplitMetric.d (f.val (G.edge e).1) (f.val (G.edge e).2))) = 0 :=
    sum_eq_zero fun e h => by simp [(range_ports D e).mpr h]
  rw [zero,add_zero]
  apply sum_congr rfl
  intro e he
  rw [if_neg (fun h => (mem_sdiff.mp he).2 ((range_ports D e).mp h))]
  unfold SplitMetric.d lengthOf
  ring

def extension (σ : Equiv.Perm FourPorts) (g : Pinned (D.permuted σ).network) : Pinned G :=
  (D.permuted σ).asRows.replacement g .center

theorem charge_eq (σ : Equiv.Perm FourPorts) (g : Pinned (D.permuted σ).network) :
    outsideCharge D (extension D σ g) + ((D.permuted σ).asRows.chordCharge g : ℝ) =
      2 * pinnedCost (D.permuted σ).capacity g := by
  let P := D.permuted σ
  let f := extension D σ g
  have labelAt (i) : f.val (P.neighbor i) = P.asRows.portLabel g i := by
    rw [show f = P.asRows.replacement g .center from rfl,P.asRows.replacement_off g .center _ (P.away i)]
    rfl
  have star : 2 * P.starScore f = (P.asRows.starCharge g .center : ℝ) := by
    unfold FourFork.starScore ForkRows.starCharge
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [P.length_arm,labelAt,show f.val v = .center from P.asRows.replacement_at ..]
    ring
  have ex : P.exteriorScore f = D.exteriorScore f := by
    change (∑ e ∈ univ \ (D.permuted σ).armSet, _) = _
    rw [permuted_arms]
    rfl
  have full := P.asRows.price_replacement g .center
  change 2 * pinnedCost c f + _ = 2 * pinnedCost P.capacity g + _ at full
  change outsideCharge D f + _ = _
  rw [outside_eq]
  linarith [P.oldPrice_eq f]

def atPorts (f : Pinned G) : SplitMetric.Labels n m := fun i => f.val ((ports D).neighbor i)

theorem limit_eq (g : Pinned (D.permuted (Equiv.refl _)).network)
    (h : Pinned (D.permuted uncross).network) (k : Pinned (D.permuted outsidePair).network) :
    SplitMetric.limit (atPorts D (extension D _ g)) (atPorts D (extension D _ h)) (atPorts D (extension D _ k)) =
      8 + ((D.permuted (Equiv.refl _)).asRows.chordCharge g : ℝ) +
        ((D.permuted uncross).asRows.chordCharge h : ℝ) +
        ((D.permuted outsidePair).asRows.chordCharge k : ℝ) := by
  have charge (σ : Equiv.Perm FourPorts) (f : Pinned (D.permuted σ).network) (i : FourPorts) :
      (D.permuted σ).asRows.portLabel f i = (extension D σ f).val (D.neighbor (σ i)) := by
    rw [extension,(D.permuted σ).asRows.replacement_off _ _ _ (D.away (σ i))]
    rfl
  simp only [SplitMetric.limit,ForkRows.chordCharge,Fin.sum_univ_two,Nat.cast_add,charge,SplitMetric.d]
  dsimp [atPorts,ports,slot,uncross,outsidePair,Equiv.swap_apply_def]
  simp only [siteDist_symm,add_assoc]

end
end Multiflow.DoubleClique.Island.CenterSplit
