import Multiflow.Model.Duality.GammaSufficiency
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-! Recover a minimizing Γ labeling from values of the ordinary free-multiflow LP. -/
namespace Multiflow.AlgorithmPrice
open Gamma

def cost (G : Instance) (c : Fin G.nE → ℚ) (f : Fin G.nV → Label) : ℚ :=
  ∑ e, c e * (dist (f (G.edge e).1) (f (G.edge e).2) : ℚ)

/-- The oracle supplies only the optimal value of the 15-class free packing LP. -/
structure FreeLP where
  value : (G : Instance) → (Fin G.nE → ℚ) → ℚ
  maximum : ∀ (G : Instance) (c : Fin G.nE → ℚ), (∀ e, 0 ≤ c e) →
    (∃ F : FreeStock G, FreeValid (fun e => (c e : ℝ)) F ∧ objective F = (value G c : ℝ)) ∧
    (∀ F : FreeStock G, FreeValid (fun e => (c e : ℝ)) F → objective F ≤ (value G c : ℝ))

theorem cost_cast (G : Instance) (c : Fin G.nE → ℚ) (f : Fin G.nV → Label) :
    (cost G c f : ℝ) = realMapCost (fun e => (c e : ℝ)) f := by
  simp [cost,realMapCost,edgePrice]

theorem FreeLP.lower (L : FreeLP) {G : Instance} {c : Fin G.nE → ℚ} (nn : ∀ e, 0 ≤ c e)
    {f : Fin G.nV → Label} (pin : NaturalPins G f) : L.value G c ≤ cost G c f := by
  obtain ⟨F,ok,price⟩ := (L.maximum G c nn).1
  have weak := free_weak_duality ok pin
  rw [price,← cost_cast] at weak
  exact_mod_cast weak

theorem FreeLP.attained (L : FreeLP) (gamma : CriterionSufficient) {G : Instance} {c : Fin G.nE → ℚ}
    (nn : ∀ e, 0 ≤ c e) : ∃ f, NaturalPins G f ∧ cost G c f = L.value G c := by
  obtain ⟨F,f,feas,pin,tight⟩ := minmax_of_criterion gamma G (fun e => (c e : ℝ)) (fun e => by dsimp only; exact_mod_cast nn e)
  refine ⟨f,pin,le_antisymm ?_ (L.lower nn pin)⟩
  have high := (L.maximum G c nn).2 F feas
  rw [tight,← cost_cast] at high
  exact_mod_cast high

def arm (i : Fin 6) : Label := ⟨i.val+1,by omega⟩
def terminal (G : Instance) (i : Fin 6) := G.terminal (decide (3 ≤ i.val)) ⟨i.val%3,Nat.mod_lt _ (by decide)⟩

theorem natural_at {G : Instance} {f : Fin G.nV → Label} (h : NaturalPins G f) (i : Fin 6) :
    f (terminal G i) = arm i := by
  unfold terminal
  rw [h]
  have table : ∀ j : Fin 6, naturalLabel (decide (3≤j.val)) ⟨j.val%3,Nat.mod_lt _ (by decide)⟩ = arm j := by decide
  exact table i

inductive Site where | center | root (i : Fin 6)
  deriving DecidableEq

def Site.label (o : Label) : Site → Label | .center => o | .root i => arm i

/-- A center or natural label requires one pin edge. A midpoint requires all three. -/
def leg : Option Label → Fin 3 → Option Site
  | none,_ => none
  | some l,j =>
    if l.val = 0 then if j=0 then some .center else none
    else if hl : l.val < 7 then if j=0 then some (.root ⟨l.val-1,by omega⟩) else none
    else if j=0 then some .center
      else if j=1 then some (.root ⟨(l.val-7)/3,by omega⟩)
      else some (.root ⟨3+(l.val-7)%3,by omega⟩)

def legCost (pin : Option Label) (z o : Label) (j : Fin 3) : Nat :=
  ((leg pin j).map (fun a => dist z (a.label o))).getD 0

def penalty (pin : Option Label) (z o : Label) : Nat := ∑ j, legCost pin z o j

def baseline : Option Label → Nat
  | none => 0
  | some l => if l.val < 7 then 0 else 3

def anchorCost (z : Label) : Nat := ∑ i : Fin 6, dist z (arm i)

theorem anchor_table : ∀ z : Label, 12 ≤ anchorCost z ∧ (anchorCost z=12 ↔ z=0) := by decide +kernel

theorem pin_table : ∀ (l : Option Label) (z : Label), baseline l ≤ penalty l z 0 ∧
    (penalty l z 0 = baseline l ↔ ∀ q, l = some q → z=q) := by
  intro l z
  cases l with
  | none => have t : ∀ y : Label, baseline none ≤ penalty none y 0 ∧ penalty none y 0=baseline none := by decide +kernel
            simp [(t z).1,(t z).2]
  | some x =>
    have t : ∀ a b : Label, baseline (some a) ≤ penalty (some a) b 0 ∧
      (penalty (some a) b 0=baseline (some a) ↔ b=a) := by decide +kernel
    simpa using t x z

theorem baseline_le : ∀ l, baseline l ≤ 3 := by decide +kernel

theorem max_dist : ∀ a b : Label, dist a b ≤ 4 := by decide +kernel

end Multiflow.AlgorithmPrice
