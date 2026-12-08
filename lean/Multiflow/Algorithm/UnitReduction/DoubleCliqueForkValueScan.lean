import Multiflow.Optimization.Pricing.DoubleCliqueEdgePriceQuery
import Multiflow.Existence.Splitting.DoubleCliqueThreeSplitPrices
import Multiflow.Existence.Splitting.DoubleCliqueSaturatedForks

/-! The first split test in the unit double-clique recursion. Three ordinary
optimal-value comparisons classify all pairings of the four physical edge
IDs. At equal values, expand the recursive grid stock into the parent. -/
namespace Multiflow.DoubleClique.Island.ForkValueScan
open EdgePriceQuery

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

def permutation (i : Fin 3) : Equiv.Perm FourPorts :=
  ![Equiv.refl _, CenterSplit.uncross, CenterSplit.outsidePair] i

/-- The parent value can be shared across the scans at all ordinary vertices. -/
def choose (base : ℕ) (query : Fin 3 → ℕ) : Option (Fin 3) :=
  if query 0 = base then some 0 else if query 1 = base then some 1 else
    if query 2 = base then some 2 else none

theorem choose_sound {base : ℕ} {query : Fin 3 → ℕ} {i} (h : choose base query = some i) :
    query i = base := by
  unfold choose at h
  split at h <;> rename_i h₀
  · simpa [← Option.some.inj h] using h₀
  split at h <;> rename_i h₁
  · simpa [← Option.some.inj h] using h₁
  split at h <;> rename_i h₂
  · simpa [← Option.some.inj h] using h₂
  · contradiction

theorem choose_none (base : ℕ) (query : Fin 3 → ℕ) :
    choose base query = none ↔ ∀ i, query i ≠ base := by
  by_cases h₀ : query 0 = base <;> by_cases h₁ : query 1 = base <;>
    by_cases h₂ : query 2 = base <;> simp [choose, Fin.forall_fin_succ, h₀, h₁, h₂]

variable (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ)
variable (exactW : ∀ H, ExactValue H (W H))
variable (D : FourFork G c v)

noncomputable def child (i : Fin 3) := D.permuted (permutation i)

noncomputable def scan : Option (Fin 3) :=
  choose (W G c) fun i => W (child D i).network (child D i).capacity

include exactW in
private theorem optimal_value {H : Network n m} {d : Fin H.nE → ℕ}
    (dual : PinnedDuality H) {J : Stock H} (opt : Optimal H d J) :
    (W H d : ℝ) = 2 * value J := by
  obtain ⟨f,hf,eq⟩ := exactW H d
  rw [eq, bill_cast, tight_at_minimizer d dual opt hf]

include exactW in
/-- Expand the child stock along the named parent walks; deleting cycles and
splitting at intermediate terminals preserves the grid. The successful
value test forces the expanded stock to have exactly the child value. -/
theorem lift_stock (dual : ∀ H : Network n m, PinnedDuality H) {k : ℕ} (hk : 0 < k)
    {i : Fin 3} (chosen : scan W D = some i) (J : Stock (child D i).network)
    (opt : Optimal (child D i).network (child D i).capacity J) (grid : OnGrid k J) :
    ∃ F : Stock G, Optimal G c F ∧ OnGrid k F ∧ value F = value J := by
  let P := child D i
  obtain ⟨f,hf,original⟩ := exactW G c
  have q : W P.network P.capacity = W G c := choose_sound chosen
  have valueEq := optimal_value W exactW (dual P.network) opt
  have equal : value J = pinnedCost c f := by
    rw [q, original, bill_cast] at valueEq
    linarith
  obtain ⟨F,valid,gain,fg⟩ := P.expansion.project_grid_stock hk c P.capacity
    P.asRows.capacity_account J opt.1 grid
  have upper := weakDuality (pinned_admissible f.val f.property) valid
  change value F ≤ pinnedCost c f at upper
  have tight := gain.antisymm (upper.trans_eq equal.symm)
  exact ⟨F, optimal_of_dual (pinned_admissible f.val f.property) valid (tight.symm.trans equal),
    fg, tight.symm⟩

include exactW in
theorem recursive_step (dual : ∀ H : Network n m, PinnedDuality H) {k : ℕ} (hk : 0 < k)
    {i : Fin 3} (chosen : scan W D = some i) :
    (child D i).network.nV < G.nV ∧
      (GridOpt (child D i).network (child D i).capacity k → GridOpt G c k) := by
  refine ⟨(child D i).fewer_vertices, ?_⟩
  rintro ⟨J,opt,grid⟩
  obtain ⟨F,hf,fg,_⟩ := lift_stock W exactW D dual hk chosen J opt grid
  exact ⟨F,hf,fg⟩

private noncomputable def restrictPin (f : Pinned G) : Pinned D.network :=
  ⟨fun u => f.val (D.expansion.vertex u), fun t => (congrArg f.val (D.expansion.terminal t)).trans (f.property t)⟩

private theorem cost_restrict (f : Pinned G) :
    pinnedCost D.capacity (restrictPin D f) ≤ pinnedCost c f := by
  let g := restrictPin D f
  let a := f.val v
  have restore : D.asRows.replacement g a = f := by
    apply Subtype.ext
    funext x
    by_cases eq : x = v
    · subst x
      exact D.asRows.replacement_at g a
    · rw [D.asRows.replacement_off g a x eq]
      simp [g,restrictPin,FourFork.expansion,ForkRows.expansion]
  have chord : D.asRows.chordCharge g ≤ D.asRows.starCharge g a := by
    unfold ForkRows.chordCharge ForkRows.starCharge
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro j _
    rw [Fintype.sum_bool]
    have tri := siteDist_triangle (D.asRows.portLabel g (j,false)) a (D.asRows.portLabel g (j,true))
    rw [siteDist_symm (D.asRows.portLabel g (j,false)) a] at tri
    omega
  have account := D.asRows.price_replacement g a
  rw [restore] at account
  change pinnedCost D.capacity g ≤ pinnedCost c f
  change 2 * pinnedCost c f + _ = 2 * pinnedCost D.capacity g + _ at account
  linarith [show (D.asRows.chordCharge g : ℝ) ≤ (D.asRows.starCharge g a : ℝ) by exact_mod_cast chord]

include exactW in
/-- A split cannot increase the optimum, even on the level of pinned values alone. -/
theorem split_value_le : W D.network D.capacity ≤ W G c := by
  obtain ⟨f,_,parent⟩ := exactW G c
  obtain ⟨g,childMin,childVal⟩ := exactW D.network D.capacity
  have le := ((mem_minimizers _ _).mp childMin (restrictPin D f)).trans (cost_restrict D f)
  have cast : (W D.network D.capacity : ℝ) ≤ (W G c : ℝ) := by
    rw [childVal,parent,bill_cast,bill_cast]
    linarith
  exact_mod_cast cast

private def SamePair (a b u w : FourPorts) : Prop := (a=u ∧ b=w) ∨ (a=w ∧ b=u)
private instance (a b u w : FourPorts) : Decidable (SamePair a b u w) := by
  unfold SamePair; infer_instance

private def sameRows (a b x y : FourPorts) (i : Fin 3) : Prop :=
  let p := permutation i
  let p₀ := SamePair a b (p (0,false)) (p (0,true))
  let p₁ := SamePair a b (p (1,false)) (p (1,true))
  (p₀ ∧ SamePair x y (p (1,false)) (p (1,true))) ∨
    (p₁ ∧ SamePair x y (p (0,false)) (p (0,true)))

private instance (a b x y : FourPorts) (i : Fin 3) : Decidable (sameRows a b x y i) := by
  unfold sameRows; infer_instance

private theorem matching_classes : ∀ a b x y : FourPorts,
    a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y → ∃ i : Fin 3, sameRows a b x y i := by
  decide +kernel

include exactW in
/-- Relabeling the ports within a pair or interchanging the two pairs does
not change the minimum value. Every reordered split is represented by a
candidate, for all capacities away from the four arms. -/
theorem covers_reordering (σ : Equiv.Perm FourPorts) :
    ∃ i, W (D.permuted σ).network (D.permuted σ).capacity =
      W (child D i).network (child D i).capacity := by
  obtain ⟨i, cover⟩ := matching_classes (σ (0,false)) (σ (0,true)) (σ (1,false)) (σ (1,true))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  let P := D.permuted σ
  let Q := child D i
  have same (g : Pinned P.network) : pinnedCost P.capacity g = pinnedCost Q.capacity g := by
    let val (s : FourPorts) := D.asRows.portLabel g s
    let d (x y : FourPorts) := siteDist (val x) (val y)
    have pair {a b x y : FourPorts} (h : SamePair a b x y) : d a b = d x y := by
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact siteDist_symm _ _
    have chords : P.asRows.chordCharge g = Q.asRows.chordCharge g := by
      simp only [ForkRows.chordCharge, Fin.sum_univ_two]
      change d (σ (0,false)) (σ (0,true)) + d (σ (1,false)) (σ (1,true)) =
        d (permutation i (0,false)) (permutation i (0,true)) +
        d (permutation i (1,false)) (permutation i (1,true))
      rcases cover with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
      · rw [pair h₀,pair h₁]
      · rw [pair h₁,pair h₀,Nat.add_comm]
    have a := CenterSplit.charge_eq D σ g
    have b := CenterSplit.charge_eq D (permutation i) g
    change CenterSplit.outsideCharge D (CenterSplit.extension D σ g) + (P.asRows.chordCharge g : ℝ) =
      2 * pinnedCost P.capacity g at a
    change CenterSplit.outsideCharge D (CenterSplit.extension D σ g) + (Q.asRows.chordCharge g : ℝ) =
      2 * pinnedCost Q.capacity g at b
    rw [chords] at a
    linarith
  obtain ⟨g,gm,gv⟩ := exactW P.network P.capacity
  obtain ⟨h,hm,hv⟩ := exactW Q.network Q.capacity
  have minP := (mem_minimizers _ _).mp gm h
  have minQ := (mem_minimizers _ _).mp hm g
  have equal : pinnedCost P.capacity g = pinnedCost Q.capacity h := by
    rw [same h] at minP
    rw [← same g] at minQ
    exact minP.antisymm minQ
  refine ⟨i, ?_⟩
  have cast : (W P.network P.capacity : ℝ) = (W Q.network Q.capacity : ℝ) := by
    rw [gv,hv,bill_cast,bill_cast,equal]
  exact_mod_cast cast

include exactW in
/-- Failed scan means *strict* loss for every ordering of the four physical
ports, including parallel incident edges distinguished by their IDs. -/
theorem scan_none_iff : scan W D = none ↔
    ∀ σ : Equiv.Perm FourPorts, W (D.permuted σ).network (D.permuted σ).capacity < W G c := by
  rw [scan,choose_none]
  constructor
  · intro miss σ
    obtain ⟨i,eq⟩ := covers_reordering W exactW D σ
    rw [eq]
    exact lt_of_le_of_ne (split_value_le W exactW (child D i)) (miss i)
  · intro strict i
    exact (strict (permutation i)).ne

end Multiflow.DoubleClique.Island.ForkValueScan
