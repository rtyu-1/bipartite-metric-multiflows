import Multiflow.Center.Configuration.DoubleCliqueArmedSplitConnection
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyArms

/-! When a single ordinary port attaches each exterior component, the
unchanged exterior baseline and the terminal-terminal shortcut prices
give exact unit loss for every pairing. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterSplit
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def marked (D : FourFork G c v) (i : FourPorts) : Bool :=
  decide (∃ t, D.neighbor i = G.terminal t)

private def terminalCount (p : FourPorts → Bool) : ℕ :=
  ∑ i, if p i then 1 else 0

private def pairedCount (p : FourPorts → Bool) (σ : Equiv.Perm FourPorts) : ℕ :=
  ∑ i : Fin 2, if p (σ (i,false)) && p (σ (i,true)) then 1 else 0

private theorem marked_test (p : FourPorts → Bool) (a b d : ℕ) (apos : 0<a) (bpos : 0<b) (dpos : 0<d)
    (ar : a+2*pairedCount p (Equiv.refl _) ≤ terminalCount p)
    (br : b+2*pairedCount p uncross ≤ terminalCount p)
    (dr : d+2*pairedCount p outsidePair ≤ terminalCount p) : a=1 ∧ b=1 ∧ d=1 := by
  have table : ∀ q : FourPorts → Bool,
      let A := terminalCount q - 2*pairedCount q (Equiv.refl _)
      let C := terminalCount q - 2*pairedCount q uncross
      let E := terminalCount q - 2*pairedCount q outsidePair
      0<A → 0<C → 0<E → A≤1 ∧ C≤1 ∧ E≤1 := by decide +kernel
  obtain ⟨x,y,z⟩ := table p (by omega) (by omega) (by omega)
  omega

private theorem canonical_star (D : FourFork G c v) :
    D.starScore (SaturatedCenter.pin G) = (terminalCount (marked D) : ℝ) := by
  unfold FourFork.starScore terminalCount
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [D.length_arm,SaturatedCenter.pin_ordinary D.ordinary]
  by_cases root : ∃ t, D.neighbor i = G.terminal t
  · obtain ⟨t,ht⟩ := root
    have yes : marked D i = true := by simp [marked,show ∃ s, D.neighbor i = G.terminal s from ⟨t,ht⟩]
    rw [ht,(SaturatedCenter.pin G).property,yes]
    cases t <;> norm_num [siteDist,natural]
  · have no : ∀ t, D.neighbor i ≠ G.terminal t := fun t h => root ⟨t,h⟩
    rw [SaturatedCenter.pin_ordinary no]
    simp [marked,root,siteDist]

private theorem marked_chords (B : CenterCase n m centerOrigin) {x : Fin B.G.nV} (D : FourFork B.G B.c x)
    (dual : ∀ H : Network n m, PinnedDuality H) (σ : Equiv.Perm FourPorts)
    (f : Pinned (D.permuted σ).network) :
    4*pairedCount (marked D) σ ≤ (D.permuted σ).asRows.chordCharge f := by
  unfold pairedCount ForkRows.chordCharge
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases l : ∃ s, D.neighbor (σ (k,false)) = B.G.terminal s
  · by_cases r : ∃ t, D.neighbor (σ (k,true)) = B.G.terminal t
    · simp only [marked,decide_eq_true l,decide_eq_true r,Bool.and_self,if_true,mul_one]
      obtain ⟨s,hs⟩ := l
      obtain ⟨t,ht⟩ := r
      have different : (k,false) ≠ (k,true) := by simp
      have price := B.distinct_same_color_arms dual D.ordinary _ _
        (D.arm.injective.ne (σ.injective.ne different)) s t
        (hs ▸ D.joined (σ (k,false))) (ht ▸ D.joined (σ (k,true)))
      have labelAt (i : FourPorts) : (D.permuted σ).asRows.portLabel f i = (extension D σ f).val (D.neighbor (σ i)) := by
        rw [extension,(D.permuted σ).asRows.replacement_off _ _ _ (D.away _)]
        rfl
      rw [labelAt,labelAt,hs,ht,(extension D σ f).property,(extension D σ f).property,natural_distance,price]
    · simp [marked,r]
  · simp [marked,l]

private theorem arm_budget (B : CenterCase n m centerOrigin) {x : Fin B.G.nV} (D : FourFork B.G B.c x)
    (dual : ∀ H : Network n m, PinnedDuality H)
    (baseline : ∀ f : Pinned B.G, D.exteriorScore (SaturatedCenter.pin B.G) ≤ D.exteriorScore f)
    (σ : Equiv.Perm FourPorts) (f : Pinned (D.permuted σ).network) (k : ℕ)
    (loss : pinnedCost (D.permuted σ).capacity f + (k:ℝ) = terminalCeiling B.G B.c) :
    k+2*pairedCount (marked D) σ ≤ terminalCount (marked D) := by
  obtain ⟨S,feas,sat⟩ := B.saturated
  have top := (SaturatedCenter.pin_minimum S feas sat).2
  rw [D.oldPrice_eq,canonical_star] at top
  have lower : (4:ℝ)*pairedCount (marked D) σ ≤ (D.permuted σ).asRows.chordCharge f := by
    exact_mod_cast marked_chords B D dual σ f
  have paid := charge_eq D σ f
  rw [outside_eq] at paid
  exact_mod_cast (show (k:ℝ)+2*pairedCount (marked D) σ ≤ terminalCount (marked D) by
    linarith only [lower,paid,baseline (extension D σ f),top,loss])

theorem unit_losses_of_exterior_baseline (B : CenterCase n m centerOrigin) {x : Fin B.G.nV}
    (D : FourFork B.G B.c x) (dual : ∀ H : Network n m, PinnedDuality H)
    (baseline : ∀ f : Pinned B.G, D.exteriorScore (SaturatedCenter.pin B.G) ≤ D.exteriorScore f) :
    ∃ (f : Pinned (D.permuted (Equiv.refl _)).network) (g : Pinned (D.permuted uncross).network)
      (h : Pinned (D.permuted outsidePair).network),
      f ∈ minimizers _ (D.permuted (Equiv.refl _)).capacity ∧ g ∈ minimizers _ (D.permuted uncross).capacity ∧
      h ∈ minimizers _ (D.permuted outsidePair).capacity ∧
      pinnedCost (D.permuted (Equiv.refl _)).capacity f + 1 = terminalCeiling B.G B.c ∧
      pinnedCost (D.permuted uncross).capacity g + 1 = terminalCeiling B.G B.c ∧
      pinnedCost (D.permuted outsidePair).capacity h + 1 = terminalCeiling B.G B.c := by
  obtain ⟨a,f,X,ha,_,mf,fx,ca,_⟩ := B.split_certificate (D.permuted (Equiv.refl _)) (dual _)
  obtain ⟨b,g,Y,hb,_,mg,gy,cb,_⟩ := B.split_certificate (D.permuted uncross) (dual _)
  obtain ⟨d,h,Z,hd,_,mh,hz,cd,_⟩ := B.split_certificate (D.permuted outsidePair) (dual _)
  rw [fx] at ca
  rw [gy] at cb
  rw [hz] at cd
  obtain ⟨rfl,rfl,rfl⟩ := marked_test _ _ _ _ ha hb hd
    (arm_budget B D dual baseline _ _ _ ca) (arm_budget B D dual baseline _ _ _ cb) (arm_budget B D dual baseline _ _ _ cd)
  exact ⟨f,g,h,mf,mg,mh,by simpa using ca,by simpa using cb,by simpa using cd⟩

end
end Multiflow.DoubleClique.Island.CenterSplit