import Multiflow.Existence.Reassembly.DoubleCliqueSewing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-! Count edge occurrences after sewing a finite family of matched units.
For each individual unit, exactly one incidence must lead into its
root-facing continuation: either one side of a middle join or one preceding
unit. These are counts of physical pieces, so distinct units at one gate
may continue to different places. -/
namespace Multiflow.DoubleClique.Sewing

variable {n m : ℕ} {G : Network n m} {I J : Type}
variable (S : MatchedBanks G I)

def MatchedBanks.fragmentPrice (l : Fin G.nE → ℕ) (i : I) : ℕ :=
  match S.step i with
  | .terminal p _ => p.price l
  | .sleeve _ p _ _ _ => p.price l

def Middle.price {L a b} (j : Middle S L a b) (l : Fin G.nE → ℕ) : ℕ :=
  match j with
  | .seam p _ => p.price l
  | .neutral _ p q _ _ _ _ => p.price l + q.price l

private theorem root_price_step (l : Fin G.nE → ℕ) (i : I) :
    (S.rootWalk i).price l = S.fragmentPrice l i +
      (S.next i).elim 0 (fun j => (S.rootWalk j).price l) := by
  rw [MatchedBanks.rootWalk]
  cases hs : S.step i <;>
    simp [MatchedBanks.fragmentPrice, MatchedBanks.next, hs]

theorem sew_price {L a b} (join : Middle S L a b) (l : Fin G.nE → ℕ) :
    (sew S join).val.price l =
      (S.rootWalk a).price l + (S.rootWalk b).price l + join.price S l := by
  cases join <;>
    simp [sew, MatchedBanks.toRoot, Middle.price, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Number of distinct physical units whose matched continuation is t. -/
def hits {A B : Type} [Fintype A] [DecidableEq B] (f : A → Option B) (t : B) : ℕ :=
  ∑ a, if f a = some t then 1 else 0

private theorem weighted_hits {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → Option B) (w : B → ℕ) :
    (∑ i, (f i).elim 0 w) = ∑ t, hits f t * w t := by
  classical
  calc
    _ = ∑ i, ∑ t, (if f i = some t then 1 else 0) * w t := by
      apply Finset.sum_congr rfl
      intro a _
      cases h : f a with
      | none => simp
      | some b => simp [ite_mul, eq_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [hits, Finset.sum_mul]

/-- Each local unit is entered once, either from a central join or from
one matched sleeve. Left and right occurrences are counted separately. -/
def UnitPartition [Fintype I] [Fintype J] [DecidableEq I] (left right : J → I) : Prop :=
  ∀ i, hits (fun j => some (left j)) i + hits (fun j => some (right j)) i +
    hits S.next i = 1

/-- Incoming physical ports consist of each left and right side of a
middle join, together with the outgoing sleeve (if any) of each unit. -/
def inletTarget (left right : J → I) : (J ⊕ J) ⊕ I → Option I
  | .inl (.inl j) => some (left j)
  | .inl (.inr j) => some (right j)
  | .inr i => S.next i

abbrev ActiveInlet (left right : J → I) :=
  {a : (J ⊕ J) ⊕ I // (inletTarget S left right a).isSome}

/-- Matching the individual incoming ports bijectively to the local units
discharges the partition condition used in global edge accounting. -/
theorem unitPartition_of_bijection [Fintype I] [Fintype J] [DecidableEq I]
    (left right : J → I) (matchPort : ActiveInlet S left right ≃ I)
    (physical : ∀ a, inletTarget S left right a.val = some (matchPort a)) :
    UnitPartition S left right := by
  classical
  intro i
  let target := inletTarget S left right
  let a := matchPort.symm i
  have ha : target a.val = some i := by simpa [target, a] using physical (matchPort.symm i)
  have unique (b : (J ⊕ J) ⊕ I) (hb : target b = some i) : b = a.val := by
    let inlet : ActiveInlet S left right := ⟨b, by change (target b).isSome; simp [hb]⟩
    have eq : matchPort inlet = i :=
      Option.some.inj (((physical inlet).symm).trans hb)
    exact congrArg Subtype.val (matchPort.injective (eq.trans (matchPort.apply_symm_apply i).symm))
  have fiber : Finset.univ.filter (fun b => target b = some i) = {a.val} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨unique b, fun h => h ▸ ha⟩
  calc
    _ = hits target i := by simp only [hits, target, Fintype.sum_sum_type, inletTarget]
    _ = (Finset.univ.filter (fun b => target b = some i)).card := by
      exact (Finset.card_filter _ _).symm
    _ = 1 := by rw [fiber, Finset.card_singleton]

/-- Physical walk length at arbitrary nonnegative integral edge prices
is additive over the original local units and central joins. Choosing
the indicator of an edge counts every traversal, including repeats. -/
theorem sewn_family_price [Fintype I] [Fintype J] [DecidableEq I]
    (left right : J → I) (L : J → ℕ) (join : ∀ j, Middle S (L j) (left j) (right j))
    (partition : UnitPartition S left right) (l : Fin G.nE → ℕ) :
    (∑ j, (sew S (join j)).val.price l) =
      (∑ i, S.fragmentPrice l i) + ∑ j, (join j).price S l := by
  let w (i : I) := (S.rootWalk i).price l
  have leftHits := weighted_hits (fun j => some (left j)) w
  have rightHits := weighted_hits (fun j => some (right j)) w
  have nextHits := weighted_hits S.next w
  have incidences :
      (∑ j, w (left j)) + (∑ j, w (right j)) + (∑ i, (S.next i).elim 0 w) =
      ∑ i, w i := by
    change (∑ j, (some (left j)).elim 0 w) + (∑ j, (some (right j)).elim 0 w) + _ = _
    rw [leftHits, rightHits, nextHits, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Nat.add_mul, ← Nat.add_mul, partition t, Nat.one_mul]
  have step : (∑ i, w i) = (∑ i, S.fragmentPrice l i) + ∑ i, (S.next i).elim 0 w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => root_price_step S l i)
  simp_rw [sew_price]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  change (∑ j, w (left j)) + (∑ j, w (right j)) + _ = _
  omega

end Multiflow.DoubleClique.Sewing
