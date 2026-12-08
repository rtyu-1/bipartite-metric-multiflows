import Multiflow.Complexity.Pricing.DoubleCliqueAnchorQuery
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitEdgeDecision

/-! From scalar optimum values on physical graphs to the next step on one
ordinary unit edge. All labels and tag roots are computed by the step. -/
namespace Multiflow.DoubleClique.Island.PositiveEdgeStep

open EdgePriceQuery

variable {n m : ℕ} {G : Network n m}

/-- Used when a midpoint's owner has to be replaced by any other root. -/
private def alternate {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

private theorem alternate_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : alternate hk i ≠ i := by
  intro h
  have eq := congrArg Fin.val h
  unfold alternate at eq
  split at eq <;> simp_all

private def opposite {k : ℕ} (hk : 2 ≤ k) (here there : Fin k) : Fin k :=
  if there = here then alternate hk here else there

private theorem opposite_ne {k : ℕ} (hk : 2 ≤ k) (here there : Fin k) : opposite hk here there ≠ here := by
  by_cases e : there = here <;> simp [opposite,e,alternate_ne]

/-- The tag at a physical gate is the opposite bank's owner whenever that
owner can be used. At a midpoint the tag must differ from its own owner. -/
def gateTags (hn : 2 ≤ n) (hm : 2 ≤ m) : Site n m → Site n m → Fin n × Fin m
  | .midpoint a b, .midpoint d k => (opposite hn a d, opposite hm b k)
  | .midpoint a b, _ => (alternate hn a, alternate hm b)
  | _, .midpoint d k => (d,k)
  | _, _ => (⟨0,by omega⟩,⟨0,by omega⟩)

def tags (hn : 2 ≤ n) (hm : 2 ≤ m) (u v : Site n m) (right : Bool) : Fin n × Fin m :=
  if right then gateTags hn hm v u else gateTags hn hm u v

theorem tags_fit (hn : 2 ≤ n) (hm : 2 ≤ m) {u v : Site n m}
    (hu : CoreSite u) (hv : CoreSite v) (ne : u ≠ v) :
    TagRewards.BankShape (fun side => (tags hn hm u v side).1)
      (fun side => (tags hn hm u v side).2) u v := by
  cases hu with
  | center =>
    cases hv with
    | center => exact (ne rfl).elim
    | midpoint a b =>
      exact .centerLeft a b rfl rfl (alternate_ne hn a) (alternate_ne hm b)
  | midpoint a b =>
    cases hv with
    | center => exact .centerRight a b rfl rfl (alternate_ne hn a) (alternate_ne hm b)
    | midpoint d k =>
      refine .twoMidpoints a d b k ?_ (opposite_ne hn a d) (opposite_ne hn d a)
        (opposite_ne hm b k) (opposite_ne hm k b)
      rintro ⟨rfl,rfl⟩
      exact ne rfl

inductive Step (n m : ℕ) where
  | unpriced
  | pure (red : Bool → Fin n) (blue : Bool → Fin m) (corner : Bool)
  | half

abbrev ValueOracle (n m : ℕ) := (H : Network n m) → (Fin H.nE → ℕ) → ℕ

private def usingLabels (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (u v : Site n m) (base : ℕ) (W : ValueOracle n m) : Step n m :=
  if siteDist u v = 0 then .unpriced else
    let names := tags hn hm u v
    let red := fun b => (names b).1
    let blue := fun b => (names b).2
    let H := tagNetwork e red blue
    match UnitEdgeDecision.choose (UnitEdgeDecision.test (G := G) u v base (W H) c e) with
    | some r => .pure red blue r
    | none => .half

/-- Use the parent value cached by the scan. Decode the label witness for
the perturbed capacities, then query only admissible pure colors. -/
def run (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (base : ℕ) (W : ValueOracle n m) : Step n m :=
  let f := (AnchorQuery.witness G (probe c e) (W _)).2
  usingLabels hn hm c e (f (G.edge e).1) (f (G.edge e).2) base W

def Correct (c : Fin G.nE → ℕ) (e : Fin G.nE) : Step n m → Prop
  | .unpriced => cutLength c e = 0
  | .pure red blue r =>
    0 < cutLength c e ∧ InnerEuler (tagNetwork e red blue) (cornerCapacity c e r) ∧
    ordinaryMass (tagNetwork e red blue) (cornerCapacity c e r) + 1 = ordinaryMass G c ∧
    ∀ k, 0 < k → GridOpt (tagNetwork e red blue) (cornerCapacity c e r) k → GridOpt G c k
  | .half =>
    0 < cutLength c e ∧ ∀ F : Stock G, Optimal G c F →
      tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 ∧
      tagColorLoad F e (fun p => terminalBlue p.src) true = 1/2

private theorem usingLabels_correct (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ)
    (e : Fin G.nE) (unit : c e = 1) (ord : IsOrdinaryEdge G e) (eu : InnerEuler G c)
    (f : Pinned G) (hf : f ∈ minimizers G c)
    (maximal : ∀ g ∈ minimizers G c, edgeLength g e ≤ edgeLength f e)
    (core : CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H))
    (dual : ∀ H : Network n m, PinnedDuality H) :
    Correct c e (usingLabels hn hm c e (f.val (G.edge e).1) (f.val (G.edge e).2) (bill c f) W) := by
  let u := f.val (G.edge e).1
  let v := f.val (G.edge e).2
  by_cases z : siteDist u v = 0
  · simp only [usingLabels,show siteDist (f.val (G.edge e).1) (f.val (G.edge e).2) = 0 from z,if_true,Correct]
    apply (cutLength_zero_iff c e).2
    intro g hg
    exact (siteDist_eq_zero _ _).mp (Nat.eq_zero_of_le_zero ((maximal g hg).trans_eq z))
  · have support : 0 < cutLength c e := Nat.pos_of_ne_zero (fun zero =>
      z ((siteDist_eq_zero _ _).2 ((cutLength_zero_iff c e).1 zero f hf)))
    have active : 0 < lengthOf (G := G) f.val e := by
      have len : 0 < (siteDist u v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
      change 0 < (siteDist u v : ℝ) / 2
      linarith
    let red := fun b => (tags hn hm u v b).1
    let blue := fun b => (tags hn hm u v b).2
    let H := tagNetwork e red blue
    let pass := UnitEdgeDecision.test (G := G) u v (bill c f) (W H) c e
    have result := UnitEdgeDecision.choose_correct c e unit ord eu red blue f hf active
      (tags_fit hn hm core.1 core.2 (fun same => z ((siteDist_eq_zero _ _).2 same)))
      (W H) (exactW H) (dual _) (dual H)
    unfold usingLabels
    rw [if_neg z]
    change Correct c e (match UnitEdgeDecision.choose pass with
      | some r => Step.pure red blue r | none => Step.half)
    cases h : UnitEdgeDecision.choose pass with
    | none =>
      change UnitEdgeDecision.choose (UnitEdgeDecision.test (G := G) (f.val (G.edge e).1)
          (f.val (G.edge e).2) (bill c f) (W H) c e) = none at h
      exact ⟨support,by simpa only [h] using result⟩
    | some r =>
      change UnitEdgeDecision.choose (UnitEdgeDecision.test (G := G) (f.val (G.edge e).1)
          (f.val (G.edge e).2) (bill c f) (W H) c e) = some r at h
      exact ⟨support,by simpa only [h] using result⟩

/-- On the normalized core the scalar oracle alone decides the edge step.
The result certifies either zero price, one physical smaller subproblem
with the same grid on restoration, or rigidity of every parent optimum. -/
theorem run_correct (hn : 2 ≤ n) (hm : 2 ≤ m) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (unit : c e = 1) (ord : IsOrdinaryEdge G e) (eu : InnerEuler G c)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H))
    (dual : ∀ H : Network n m, PinnedDuality H) :
    Correct c e (run hn hm c e (W G c) W) := by
  obtain ⟨f,probeMin,label⟩ := AnchorQuery.witness_correct (G := G) (probe c e) (W _) (exactW _)
  obtain ⟨g,old,base⟩ := exactW G c
  obtain ⟨hf,largest⟩ := probe_minimizer c e (by omega) old probeMin
  have eq := ((minimum_iff c g).mp old f).antisymm ((minimum_iff c f).mp hf g)
  unfold run
  rw [label,base,eq]
  exact usingLabels_correct hn hm c e unit ord eu f hf largest (core f hf) W exactW dual

end Multiflow.DoubleClique.Island.PositiveEdgeStep
