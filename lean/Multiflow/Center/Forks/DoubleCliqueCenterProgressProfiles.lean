import Multiflow.Center.Forks.DoubleCliqueCenterProgressLoss
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorRows

/-! A positive physical one-arm fork supplies a single integer exterior
price. Each of the three failed split tests produces a sharp row for this
same price, with its minimizing pin still attached to the physical child. -/
namespace Karzanov.DoubleClique.Island.CenterProgress
noncomputable section
open scoped Classical
open CutParity CenterSplit ExteriorPrice
open private restrictPin extension_chords from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPrice
variable {n m : ℕ} {B : Input n m} {v : Fin B.G.nV}

section
variable (P : FourFork B.G B.c v)

theorem star_lower (U : Profile P) (z : Site n m) :
    (if P.atSite (minimizingPin P U) z = SaturatedCenter.pin B.G then (0:ℝ) else 2) ≤
    ExteriorPrice.cost P U + star U.val z := by
  rw [extension_price]
  by_cases h : P.atSite (minimizingPin P U) z = SaturatedCenter.pin B.G
  · simp [h,B.centerCost]
  · rw [if_neg h]
    linarith [B.price_gap _ h]

/-- For every pairing of the actual four arms, every realizable profile
obeys the split lower bound, and an actual minimizing child pin realizes
equality. All permutations use the very same exterior minimum. -/
theorem sharp_split (dual : ∀ H : Network n m, PinnedDuality H) (conn : NoSleeves.Connected B.c)
    (miss : BridgeSearch.scan B.G = none) (σ : Equiv.Perm FourPorts) :
    (∀ U : Profile P, (-2:ℝ) ≤ ExteriorPrice.cost P U + chords σ U.val) ∧
    ∃ g : Pinned (P.permuted σ).network, g ∈ minimizers _ (P.permuted σ).capacity ∧
      let U := profile P (extension P σ g)
      ExteriorPrice.cost P U + chords σ U.val = -2 := by
  let R := P.permuted σ
  obtain ⟨g,S,_,mg,tight,gap⟩ := B.every_split_unit_loss R dual conn miss
  have low (U : Profile P) : (-2:ℝ) ≤ ExteriorPrice.cost P U + chords σ U.val := by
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
  change ExteriorPrice.cost P (profile P (extension P σ g)) + (chords σ (labels P (extension P σ g)) : ℝ) ≤ -2
  linarith

end

variable {D : FourFork B.G B.c v} {s : Terminal n m}

/-- A fork with one physical terminal arm and three distinct ordinary
neighbors, as read directly from the input. -/
structure SingleArm (D : FourFork B.G B.c v) (s : Terminal n m) : Prop where
  root : D.neighbor (0,false) = B.G.terminal s
  ordinary : ∀ i, i ≠ (0,false) → Ordinary B.G (D.neighbor i)
  injective : Function.Injective D.neighbor

namespace SingleArm
variable (S : SingleArm D s)

def profileOf (U : Row n m) : Profile D :=
  ⟨fill s U,profile_of_labels D S.injective _ (by
    intro i t hit
    by_cases h : i = (0,false)
    · subst i
      rw [S.root] at hit
      rw [← B.G.terminal_injective hit]
      rfl
    · exact (S.ordinary i h t hit).elim)⟩

theorem recover (U : Profile D) : S.profileOf (readRow U.val) = U := by
  apply Subtype.ext
  funext i
  obtain ⟨f,h⟩ := U.property
  have own := congrFun h (0,false)
  change f.val (D.neighbor (0,false)) = U.val (0,false) at own
  rw [S.root,f.property] at own
  rcases i with ⟨k,b⟩
  fin_cases k <;> cases b <;> first | exact own | rfl

private theorem euler : InnerEuler B.G B.c := fun x h => by rw [B.normal.2 x h]; decide

noncomputable def price (U : Row n m) : ℤ :=
  2 * (parity D (S.profileOf U) euler).choose + (midpointCount (fill s U) : ℤ)

theorem cast_price (U : Row n m) : (S.price U : ℝ) = ExteriorPrice.cost D (S.profileOf U) := by
  have h := (parity D (S.profileOf U) euler).choose_spec
  simpa [price,profileOf] using h.symm



theorem price_parity (U : Row n m) : S.price U % 2 = ExteriorPrice.SingleArm.rowParity U % 2 := by
  have h : midpointCount (fill s U) = midIndicator (U 0) + midIndicator (U 1) + midIndicator (U 2) := by
    cases s <;> simp [midpointCount,fill,natural,midIndicator,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] <;> omega
  unfold price ExteriorPrice.SingleArm.rowParity
  rw [h]
  push_cast
  omega

private theorem read_sharp (P : Profile D) (σ : Equiv.Perm FourPorts)
    (eq : ExteriorPrice.cost D P + (chords σ P.val : ℝ) = -2) :
    S.price (readRow P.val) = -2 - (chords σ (fill s (readRow P.val)) : ℤ) := by
  have rec := S.recover P
  have hprice := (S.cast_price (readRow P.val)).trans (congrArg (ExteriorPrice.cost D) rec)
  have hlabels : fill s (readRow P.val) = P.val := congrArg Subtype.val rec
  rw [hlabels]
  exact_mod_cast (show (S.price (readRow P.val) : ℝ) = -2 - (chords σ P.val : ℝ) by linarith)

/-- Every seed is the extension of a minimizing pin of that actual split child. -/
theorem sharp_rows (dual : ∀ H : Network n m, PinnedDuality H) (conn : NoSleeves.Connected B.c)
    (miss : BridgeSearch.scan B.G = none) :
    ∃ (W : Fin 3 → Row n m) (g : ∀ i : Fin 3, Pinned (D.permuted (pairing i)).network),
      ∀ i, g i ∈ minimizers _ (D.permuted (pairing i)).capacity ∧
        S.profileOf (W i) = profile D (extension D (pairing i) (g i)) ∧
        S.price (W i) = -2 - (chords (pairing i) (fill s (W i)) : ℤ) := by
  classical
  have sh i := (sharp_split D dual conn miss (pairing i)).2
  choose g opt eq using sh
  let P (i : Fin 3) := profile D (extension D (pairing i) (g i))
  exact ⟨fun i => readRow (P i).val,g,fun i => ⟨opt i,S.recover (P i),S.read_sharp (P i) (pairing i) (eq i)⟩⟩



private theorem paired (op : Site n m → Site n m → Site n m) (id : ∀ z, op z z = z) (U V : Row n m) :
    S.profileOf (ExteriorPrice.SingleArm.pairRows op U V) = combineProfile D op id (S.profileOf U) (S.profileOf V) := by
  apply Subtype.ext; funext i
  rw [combination_at]; rcases i with ⟨k,b⟩; fin_cases k <;> cases b <;> first | exact (id _).symm | rfl

theorem uncross (U V : Row n m) :
    2 * S.price (ExteriorPrice.SingleArm.pairRows SitePrice.meet U V) + S.price (ExteriorPrice.SingleArm.pairRows SitePrice.join U V) +
      S.price (ExteriorPrice.SingleArm.pairRows SitePrice.join V U) ≤ 2 * (S.price U + S.price V) := by
  have h := submodular D (S.profileOf U) (S.profileOf V)
  rw [← S.paired,← S.paired,← S.paired] at h
  simp only [← S.cast_price] at h
  exact_mod_cast h

end SingleArm
end
end Karzanov.DoubleClique.Island.CenterProgress
