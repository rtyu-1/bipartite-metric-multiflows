import Multiflow.Center.Configuration.DoubleCliqueArmedSplitUnit

/-! The three split witnesses use one exterior price function on the same
physical graph. Its argument records the site at each of the four port
endpoints; a true terminal port is already pinned to its natural site. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
noncomputable section
open scoped Classical
open CutParity CenterSplit
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
  (D : FourFork G c v)

def labels (f : Pinned G) : FourPorts → Site n m := fun i => f.val (D.neighbor i)

abbrev Profile := Set.range (labels D)

def profile (f : Pinned G) : Profile D := ⟨labels D f,⟨f,rfl⟩⟩

private theorem realized (U : Profile D) :
    ∃ f : Pinned G, labels D f = U.val ∧ ∀ g : Pinned G,
      labels D g = U.val → D.exteriorScore f ≤ D.exteriorScore g := by
  classical
  letI : Fintype (Pinned G) := Fintype.ofFinite _
  let A := Finset.univ.filter (fun f => labels D f = U.val)
  obtain ⟨p,hp⟩ := U.property
  obtain ⟨f,mem,low⟩ := A.exists_min_image D.exteriorScore ⟨p,by simpa [A] using hp⟩
  exact ⟨f,(Finset.mem_filter.mp mem).2,fun g hg => low g (by simpa [A] using hg)⟩

def minimizingPin (U : Profile D) : Pinned G := Classical.choose (realized D U)

theorem minimizing_labels (U : Profile D) : labels D (minimizingPin D U) = U.val :=
  (Classical.choose_spec (realized D U)).1

def cost (U : Profile D) : ℝ :=
  2 * D.exteriorScore (minimizingPin D U) - 2 * terminalCeiling G c

theorem cost_le (f : Pinned G) :
    cost D (profile D f) ≤ 2 * D.exteriorScore f - 2 * terminalCeiling G c := by
  have h := (Classical.choose_spec (realized D (profile D f))).2 f rfl
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left h (by norm_num)) _

def chords (σ : Equiv.Perm FourPorts) (U : FourPorts → Site n m) : ℕ :=
  ∑ k : Fin 2, siteDist (U (σ (k,false))) (U (σ (k,true)))

def star (U : FourPorts → Site n m) (z : Site n m) : ℕ := ∑ i, siteDist z (U i)

private def restrictPin (P : FourFork G c v) (f : Pinned G) : Pinned P.network :=
  ⟨fun j => f.val (((Fintype.equivFin (ForkRows.Survivor v)).symm j).val),fun t => by
    change f.val (((Fintype.equivFin (ForkRows.Survivor v)).symm ((Fintype.equivFin (ForkRows.Survivor v)) ⟨G.terminal t,(P.ordinary t).symm⟩)).val) = _
    rw [Equiv.symm_apply_apply]
    exact f.property t⟩

private theorem recover (σ : Equiv.Perm FourPorts) (f : Pinned G) :
    extension D σ (restrictPin (D.permuted σ) f) = D.atSite f .center := by
  apply Subtype.ext
  funext u
  by_cases h : u = v
  · subst u
    exact ((D.permuted σ).asRows.replacement_at ..).trans (D.atSite_here ..).symm
  · rw [extension,(D.permuted σ).asRows.replacement_off _ _ _ h]
    simp [restrictPin,FourFork.atSite,h]

private theorem extension_chords (σ : Equiv.Perm FourPorts) (g : Pinned (D.permuted σ).network) :
    chords σ (labels D (extension D σ g)) = (D.permuted σ).asRows.chordCharge g := by
  apply Finset.sum_congr rfl
  intro k _
  have atPort (i : FourPorts) : labels D (extension D σ g) (σ i) = (D.permuted σ).asRows.portLabel g i := by
    unfold labels extension
    rw [(D.permuted σ).asRows.replacement_off _ _ _ (D.away _)]
    rfl
  rw [atPort,atPort]

theorem split_price (σ : Equiv.Perm FourPorts) (f : Pinned G) :
    2 * D.exteriorScore f + chords σ (labels D f) =
      2 * pinnedCost (D.permuted σ).capacity (restrictPin (D.permuted σ) f) := by
  let g := restrictPin (D.permuted σ) f
  have h := charge_eq D σ g
  rw [outside_eq,← extension_chords D σ g,recover,D.exterior_unchanged] at h
  have eq : labels D (D.atSite f .center) = labels D f := by
    funext i
    simp [labels,FourFork.atSite,D.away]
  rw [eq] at h
  exact h

theorem extension_price (U : Profile D) (z : Site n m) :
    cost D U + (star U.val z : ℝ) =
    2 * (pinnedCost c (D.atSite (minimizingPin D U) z) - terminalCeiling G c) := by
  let f := minimizingPin D U
  have eq (i) : f.val (D.neighbor i) = U.val i := congrFun (minimizing_labels D U) i
  have s : (star U.val z : ℝ) = 2 * D.starScore (D.atSite f z) := by
    unfold star FourFork.starScore
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [D.atSite_arm,eq]; ring
  rw [D.oldPrice_eq,D.exterior_unchanged,s]
  change 2 * D.exteriorScore f - _ + _ = _
  ring

variable {B : CenterCase n m centerOrigin} {w : Fin B.G.nV} (P : FourFork B.G B.c w)

theorem star_lower (U : Profile P) (z : Site n m) :
    (if P.atSite (minimizingPin P U) z = SaturatedCenter.pin B.G then (0:ℝ) else 2) ≤
    cost P U + star U.val z := by
  rw [extension_price]
  by_cases h : P.atSite (minimizingPin P U) z = SaturatedCenter.pin B.G
  · obtain ⟨F,valid,sat⟩ := B.saturated
    simp [h,(SaturatedCenter.pin_minimum F valid sat).2]
  · rw [if_neg h]
    linarith [B.price_gap _ h]

/-- For every pairing of the actual four arms, every realizable profile
obeys the split lower bound, and an actual minimizing child pin realizes
equality. All permutations use the very same exterior minimum. -/
theorem sharp_split (dual : ∀ H : Network n m, PinnedDuality H) (σ : Equiv.Perm FourPorts) :
    (∀ U : Profile P, (-2:ℝ) ≤ cost P U + chords σ U.val) ∧
    ∃ g : Pinned (P.permuted σ).network, g ∈ minimizers _ (P.permuted σ).capacity ∧
      let U := profile P (extension P σ g)
      cost P U + chords σ U.val = -2 := by
  let R := P.permuted σ
  obtain ⟨g,S,_,mg,tight,gap⟩ := B.every_split_unit_loss R dual
  have low (U : Profile P) : (-2:ℝ) ≤ cost P U + chords σ U.val := by
    let f := minimizingPin P U
    have sp := split_price P σ f
    have lab : labels P f = U.val := minimizing_labels P U
    rw [lab] at sp
    have h := (mem_minimizers _ _).mp mg (restrictPin R f)
    change 2 * P.exteriorScore f - _ + _ ≥ _
    linarith
  refine ⟨low,g,mg,le_antisymm ?_ (low _)⟩
  have top := charge_eq P σ g
  rw [outside_eq,← extension_chords] at top
  have h := cost_le P (extension P σ g)
  change cost P (profile P (extension P σ g)) + (chords σ (labels P (extension P σ g)) : ℝ) ≤ -2
  linarith

end
end Multiflow.DoubleClique.Island.ExteriorPrice
