import Multiflow.Existence.InternalEdges.DoubleCliqueCutSearch
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRestrictionObstruction
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryOccurrence
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! Local component data on a *successful frozen sweep*. None of the
statements assumes that the parent lacks a grid solution or is minimal. -/
namespace Multiflow.DoubleClique.Island.Frozen

open CutParity CutParity.Restriction CutParity.Recovery PortGeometry
variable {n m : ℕ}

/-- A cleaned instance with the concrete list returned by the sweep. -/
structure Instance (n m : ℕ) where
  G : Network n m
  c : Fin G.nE → ℕ
  one : ∀ e, c e = 1
  core : ∀ f ∈ minimizers G c, ∀ v, Ordinary G v → CoreSite (f.val v)
  cut : List (Fin G.nE)
  frozen : PositiveSweep.Correct c (.frozen cut)

/-- A common optimal stock leaves all globally zero-price edges slack and
uses equal red and blue shares at every sleeve on the indicated cut. -/
structure BalancedCut (n m : ℕ) where
  G : Network n m
  c : Fin G.nE → ℕ
  one : ∀ e, c e = 1
  core : ∀ f ∈ minimizers G c, ∀ v, Ordinary G v → CoreSite (f.val v)
  cut : List (Fin G.nE)
  edges : ∀ e, e ∈ cut ↔ IsOrdinaryEdge G e ∧ 0 < c e ∧ 0 < cutLength c e
  witness : ∃ F, Optimal G c F ∧ PositiveSweep.HalfOn F cut ∧
    ∀ e, 0 < c e → cutLength c e = 0 → load F e < (c e : ℝ)

/-- Keep the common stock and the exact boundary computed by a frozen sweep. -/
def Instance.balanced (B : Instance n m) : BalancedCut n m :=
  ⟨B.G,B.c,B.one,B.core,B.cut,B.frozen.1,B.frozen.2.2⟩

namespace BalancedCut

variable (B : BalancedCut n m) (dual : PinnedDuality B.G)

theorem marked_iff (e : Fin B.G.nE) : pricedSleeve B.c e = true ↔ e ∈ B.cut := by
  classical
  rw [(B.edges e)]
  simp only [pricedSleeve,decide_eq_true_eq,B.one,Nat.zero_lt_one,and_true,true_and]
  exact and_comm

include dual

/-- One witness works at all gates and for both colors of every cut edge.
The witness certifies geometry; it is never returned as the grid solution. -/
theorem portWitness {base} (arm : Arm B.G (zeroComponent B.G B.c base)) : arm.OriginalWitness := by
  obtain ⟨F,opt,half,_⟩ := B.witness
  have boundary : Restriction.boundary (zeroComponent B.G B.c base) arm.edge = true := by
    rcases arm.joins with h|h <;> simp [Restriction.boundary,h,arm.gate.property,arm.exterior]
  have full := saturated_boundary B.c dual base (fun _ hu f hf => B.core f hf _
    (zeroComponent_ordinary B.G B.c hu)) F opt arm.edge boundary
  apply physical_port_witness B.c dual opt base arm.joins arm.gate.property arm.exterior
    (fun v hv f hf => B.core f hf v hv) (by rw [full,B.one]; norm_num)
  intro mark
  obtain ⟨red,blue⟩ := half arm.edge ((B.marked_iff arm.edge).1 mark)
  cases arm.bit <;> norm_num [red,blue]

/-- Restriction of the common optimal stock to a neutral or midpoint-pooled
component attains its constant price and leaves every genuine internal
edge slack in the doubled local formulation. -/
theorem strictLocal (x : Fin B.G.nV) (ord : Ordinary B.G x) :
    (∀ fallback, (∀ f ∈ minimizers B.G B.c, f.val x = .center) →
      StrictLocalOptimum B.c x ord (centerLabel B.c (zeroComponent B.G B.c x) fallback) .center) ∧
    (∀ f ∈ minimizers B.G B.c, ∀ a d, f.val x = .midpoint a d →
      StrictLocalOptimum B.c x ord (pooledLabel B.c (zeroComponent B.G B.c x) a d)
        (pooledSite B.c x a d)) := by
  classical
  obtain ⟨F,opt,half,slack⟩ := B.witness
  let U := zeroComponent B.G B.c x
  have ordinary (t) : B.G.terminal t ∉ U := fun h => zeroComponent_ordinary B.G B.c h t rfl
  have core := fun v hv f hf => B.core f hf v hv
  have props (e) (hs : pricedSleeve B.c e = true) :
      0 < cutLength B.c e ∧ IsOrdinaryEdge B.G e := by
    simpa [pricedSleeve,IsOrdinaryEdge,Ordinary] using hs
  have balanced (e) (hs : pricedSleeve B.c e = true) (b : Bool) :
      2 * tagColorLoad F e (fun r => !terminalBlue r.src) b ≤ (B.c e : ℝ) := by
    obtain ⟨red,blue⟩ := half e ((B.marked_iff e).1 hs)
    rw [tagColorLoad_not,B.one]
    cases b <;> norm_num [red,blue]
  have build {p q : ℕ} (label : Fin B.G.nE → Bool → Terminal p q) (s : Site p q)
      (pay : ∀ d z, z ∈ F → 0 < z.2 → ∀ v ∈ routesVisits U ordinary z.1,
        let w := assignment (pricedSleeve B.c) (fun r => !terminalBlue r.src) d z.1
        Pays s (label v.enter (w v.enter)) (label v.leave (w v.leave))) :
      StrictLocalOptimum B.c x ord label s :=
    zeroComponent_stock B.c dual x ord label s (pricedSleeve B.c) (fun r => !terminalBlue r.src)
      F opt (fun u hu => core u (zeroComponent_ordinary B.G B.c hu))
      (fun e => by rw [B.one]; decide) slack (fun e hs => (props e hs).1) balanced ordinary pay
  constructor
  · intro fallback center
    apply build
    intro d z hz pos v hv
    exact center_visit_pays B.c dual x ordinary core center fallback opt hz pos v hv d
  · intro f hf a d mid
    apply build
    intro i z hz pos v hv
    exact pooled_visit_pays B.c dual x ordinary core f hf mid opt hz pos v hv i

end BalancedCut

variable (B : Instance n m) (dual : PinnedDuality B.G)
include dual

omit dual in
theorem component (v : Fin B.G.nV) : CutSearch.component B.G B.cut v = zeroComponent B.G B.c v :=
  CutSearch.component_eq B.G B.c (fun e => by rw [B.one]; decide) B.cut B.frozen v

omit dual in
theorem marked_iff (e : Fin B.G.nE) : pricedSleeve B.c e = true ↔ e ∈ B.cut := B.balanced.marked_iff e

omit dual in
theorem shares {F : Stock B.G} (opt : Optimal B.G B.c F) (e) (mark : pricedSleeve B.c e = true) :
    tagColorLoad F e (fun r => terminalBlue r.src) false = 1/2 ∧
      tagColorLoad F e (fun r => terminalBlue r.src) true = 1/2 :=
  B.frozen.2.1 F opt e ((marked_iff B e).1 mark)

theorem portWitness {base} (arm : Arm B.G (zeroComponent B.G B.c base)) : arm.OriginalWitness :=
  B.balanced.portWitness dual arm

theorem strictLocal (x : Fin B.G.nV) (ord : Ordinary B.G x) :
    (∀ fallback, (∀ f ∈ minimizers B.G B.c, f.val x = .center) →
      StrictLocalOptimum B.c x ord (centerLabel B.c (zeroComponent B.G B.c x) fallback) .center) ∧
    (∀ f ∈ minimizers B.G B.c, ∀ a d, f.val x = .midpoint a d →
      StrictLocalOptimum B.c x ord (pooledLabel B.c (zeroComponent B.G B.c x) a d)
        (pooledSite B.c x a d)) :=
  B.balanced.strictLocal dual x ord

end Multiflow.DoubleClique.Island.Frozen
