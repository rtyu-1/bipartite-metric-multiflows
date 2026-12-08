import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNormalForm
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorMidpointNominations
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNaturalReplacement
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorOppositeTriple

/-! Choose three minimizing split pins whose nominations are all natural or
all midpoints. Every replacement is made against the same exterior price
function, so the three chosen rows can be tested together. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm
open private barrier_chord from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
variable {n m : ℕ}

/-- Natural nominations include a different root on the arm's side, and
no opposite root is repeated. For three midpoint nominations the common
coordinate is on the arm's side; the other coordinates are distinct. -/
def HomogeneousNominations (s : Terminal n m) (x : Fin 3 → Site n m) : Prop :=
  (∃ t : Fin 3 → Terminal n m, (∀ i, x i = natural (t i)) ∧ (∀ i, t i ≠ s) ∧
    (∃ i, dist s (t i) = 2) ∧ ∀ i j, i ≠ j → dist s (t i) = 1 → t i ≠ t j) ∨
  (∃ (a : Fin 3 → Fin n) (b : Fin 3 → Fin m),
    (∀ i, x i = .midpoint (a i) (b i) ∧ siteDist (x i) (natural s) = 3) ∧
    ∀ i j, i ≠ j → match s with
      | .inl _ => a i = a j ∧ b i ≠ b j
      | .inr _ => b i = b j ∧ a i ≠ a j)

private theorem midpoint_far (s : Terminal n m) (a : Fin n) (b : Fin m)
    (away : 2 ≤ siteDist (.midpoint a b) (natural s)) :
    siteDist (.midpoint a b) (natural s) = 3 := by
  cases s <;> simp only [natural,siteDist,leftPrice,rightPrice] at away ⊢ <;>
    split at away <;> simp_all

private theorem table_for_barriers {s : Terminal n m} {W F} (T : Table s W F)
    (x : Fin 3 → Site n m) (price : ∀ i, F (barrier s (x i) i) = -2) :
    Table s (fun i => barrier s (x i) i) F := by
  refine ⟨T.center,T.parity,T.star,T.split,?_,T.uncross⟩
  intro i
  simpa only [barrier_chord,Nat.cast_zero,sub_zero] using price i

variable {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

private theorem select_natural (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (law : ThreeOwner B) {W : Fin 3 → Row n m} (T : Table s W S.price) (x : Fin 3 → Site n m)
    (names : ∀ i, W i = barrier s (x i) i) (j : Fin 3) (c : Terminal n m) (named : x j = natural c) :
    ∀ i : Fin 3, ∃ t : Terminal n m, S.price (barrierRow s t i) = -2 := by
  have value (i) (y : Site n m) (hit : x i = y) : S.price (barrier s y i) = -2 := by
    rw [← hit,← names i]
    exact (T.seed_normal_iff i).mpr ⟨x i,names i⟩
  have remote (i : Fin 3) : x i ≠ .center :=
    (S.canonical_nominations dual law T i (i+1) (by fin_cases i <;> decide) _ _ (names i) (names _)).1
  intro i
  cases h : x i with
  | center => exact (remote i h).elim
  | left a => exact ⟨.inl a,value i _ h⟩
  | right b => exact ⟨.inr b,value i _ h⟩
  | midpoint a b =>
    have ij : i ≠ j := by
      rintro rfl
      rw [h] at named
      cases c <;> contradiction
    have wi := (names i).trans (congrArg (fun y => barrier s y i) h)
    have wj := (names j).trans (congrArg (fun y => barrier s y j) named)
    have fs := midpoint_far s a b (T.barrier_distance i _ wi)
    have compatible := (S.canonical_nominations dual law T i j ij _ _ wi wj).2
      ((siteDist_symm _ _).trans fs)
    rw [natural_distance] at compatible
    have geo : dist s c = 2 ∧ siteDist (.midpoint a b) (natural c) = 3 := by
      rcases compatible with ⟨d,far⟩|⟨d,_⟩ <;> omega
    obtain ⟨t,_,price⟩ := T.replace_midpoint i j ij a b geo.1 fs geo.2 (value i _ h) (value j _ named)
    exact ⟨t,price⟩

private theorem select_barriers (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (law : ThreeOwner B) {W : Fin 3 → Row n m} (T : Table s W S.price) (x : Fin 3 → Site n m)
    (names : ∀ i, W i = barrier s (x i) i) :
    ∃ y : Fin 3 → Site n m, Table s (fun i => barrier s (y i) i) S.price ∧ HomogeneousNominations s y := by
  classical
  by_cases someRoot : ∃ (j : Fin 3) (c : Terminal n m), x j = natural c
  · obtain ⟨j,c,h⟩ := someRoot
    choose t price using select_natural S dual law T x names j c h
    let y := fun i => natural (t i)
    have T' := table_for_barriers T y price
    exact ⟨y,T',Or.inl ⟨t,fun _ => rfl,T'.natural_pattern t (fun _ => rfl)⟩⟩
  · have mids (i : Fin 3) : ∃ a b, x i = .midpoint a b := by
      cases h : x i with
      | center => exact ((S.canonical_nominations dual law T i (i+1) (by fin_cases i <;> decide)
          _ _ (names i) (names _)).1 h).elim
      | left a => exact (someRoot ⟨i,.inl a,h⟩).elim
      | right b => exact (someRoot ⟨i,.inr b,h⟩).elim
      | midpoint a b => exact ⟨a,b,rfl⟩
    choose a b hm using mids
    have wi (i) := (names i).trans (congrArg (fun y => barrier s y i) (hm i))
    have price (i) : S.price (barrier s (x i) i) = -2 := by
      rw [← names i]
      exact (T.seed_normal_iff i).mpr ⟨x i,names i⟩
    refine ⟨x,table_for_barriers T x price,Or.inr ⟨a,b,fun i => ⟨hm i,?_⟩,?_⟩⟩
    · rw [hm i]
      exact midpoint_far s _ _ (T.barrier_distance i _ (wi i))
    · intro i j ij
      have h := S.canonical_midpoint_pair dual law T i j ij _ _ _ _ (wi i) (wi j)
      cases s <;> exact h

/-- Each row in the homogeneous triple is attained by a minimizing pinned
potential on its physical split child. -/
theorem SingleArm.homogeneous_split_minimizers (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ (x : Fin 3 → Site n m) (g : ∀ i : Fin 3, Pinned (D.permuted (pairing i)).network),
      HomogeneousNominations s x ∧ Table s (fun i => barrier s (x i) i) S.price ∧
      ∀ i, g i ∈ minimizers _ (D.permuted (pairing i)).capacity ∧
        S.profileOf (barrier s (x i) i) = profile D (CenterSplit.extension D (pairing i) (g i)) ∧
        S.price (barrier s (x i) i) = -2 := by
  obtain ⟨W,_,_,T,_⟩ := S.finite_table dual
  choose x hx using fun i => (S.sharp_normal_form hn hm dual T i).2
  obtain ⟨y,T',family⟩ := select_barriers S dual (PriceThree.exterior_three_owner B dual) T x hx
  choose g hg bind using fun i => S.realize_sharp dual i (barrier s (y i) i) (T'.seed i)
  refine ⟨y,g,family,T',fun i => ⟨hg i,bind i,?_⟩⟩
  exact (T'.seed_normal_iff i).mpr ⟨y i,rfl⟩

end Multiflow.DoubleClique.Island.ExteriorPrice
