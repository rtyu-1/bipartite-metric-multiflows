import Multiflow.Algorithm.UnitReduction.DoubleCliqueFourValentSwitch
import Multiflow.Existence.Splitting.DoubleCliqueFourValentTransport

/-! Pad the degree-zero and degree-two sites by physical loops. A loop contributes two
incidences and may disappear entirely when a route is projected through the wiring. -/
namespace Multiflow.DoubleClique.FourValent
open Multiflow.DegreeFour (Reach)
variable {n m : ℕ}

namespace Pad
abbrev Edge (H : Network n m) := Fin H.nE ⊕ (Fin H.nV × Bool)
/-- Original edge IDs form the initial interval. The two possible padding
loops at each vertex occupy the remaining IDs. -/
def num (H : Network n m) : Edge H ≃ Fin (Fintype.card (Edge H)) :=
  (Equiv.sumCongr (Equiv.refl (Fin H.nE))
    ((Equiv.prodCongr (Equiv.refl (Fin H.nV)) finTwoEquiv.symm).trans finProdFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by simp [Edge])))

@[simp] theorem old_id (H : Network n m) (e : Fin H.nE) :
    (num H (.inl e)).val = e.val := rfl

def graph (H : Network n m) : Network n m where
  nV := H.nV
  nE := Fintype.card (Edge H)
  edge f := match (num H).symm f with
    | .inl e => H.edge e
    | .inr (v,_) => (v,v)
  terminal := H.terminal
  terminal_injective := H.terminal_injective

def loopCap (H : Network n m) (v : Fin H.nV) (b : Bool) : ℕ :=
  if ordinary H v = true ∧ (degree H (fun _ => 1) v = 0 ∨
      (degree H (fun _ => 1) v = 2 ∧ b = false)) then 1 else 0

def cap (H : Network n m) (f : Fin (graph H).nE) : ℕ :=
  match (num H).symm f with
  | .inl _ => 1
  | .inr (v,b) => loopCap H v b

def wiring (H : Network n m) : Wiring H (graph H) (fun _ => 1) (cap H) where
  anchor e b := endpoint (G := H) e b
  owner f := ((num H).symm f).elim some (fun _ => none)
  external e := num H (.inl e)
  down v := v
  pin _ := rfl
  external_cap _ := by simp [cap]
  owner_cap f e h := by
    obtain ⟨a,rfl⟩ := (num H).surjective f
    cases a <;> simp_all [cap]
  across e := by
    have r := Reach.edge (edge := (graph H).edge)
      (allowed := fun f => ((num H).symm f).elim some (fun _ => none) = some e)
      (num H (.inl e)) (by simp)
    simpa [graph,endpoint] using r
  contact _ _ _ _ h := h ▸ Reach.refl _
  start _ _ _ h := h ▸ Reach.refl _
  collapsed f := by
    obtain ⟨a,rfl⟩ := (num H).surjective f
    rcases a with e | ⟨v,b⟩
    · right
      exact ⟨e,rfl,Or.inl (by simp [graph])⟩
    · left
      simp [graph]

theorem degree_eq (H : Network n m) (v : Fin H.nV) :
    degree (graph H) (cap H) v = degree H (fun _ => 1) v +
      (loopCap H v true + loopCap H v true + (loopCap H v false + loopCap H v false)) := by
  let fee (f : Fin (graph H).nE) :=
    (if ((graph H).edge f).1 = v then cap H f else 0) +
    (if ((graph H).edge f).2 = v then cap H f else 0)
  change (∑ f, fee f) = _
  calc
    _ = ∑ a : Edge H, fee (num H a) := ((num H).sum_comp fee).symm
    _ = _ := ?_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply congrArg₂ (· + ·)
  · simp [fee,degree,graph,cap]
  · rw [Finset.sum_eq_single v]
    · rw [Fintype.sum_bool]
      simp [fee,graph,cap]
    · intro u _ ne
      simp [fee,graph,cap,ne]
    · simp

theorem normal (H : Network n m)
    (small : ∀ v, (∀ t, v ≠ H.terminal t) → degree H (fun _ => 1) v = 0 ∨
      degree H (fun _ => 1) v = 2 ∨ degree H (fun _ => 1) v = 4) :
    Island.UnitFour (graph H) (cap H) := by
  constructor
  · intro f
    obtain ⟨a,rfl⟩ := (num H).surjective f
    rcases a with _|⟨v,b⟩
    · simp [cap]
    · simp only [cap,Equiv.symm_apply_apply,loopCap]
      split <;> decide
  · intro v ho
    rw [degree_eq]
    have ordinary_v : ordinary H v = true := decide_eq_true ho
    rcases small v ho with h|h|h <;> simp [loopCap,h,ordinary_v]

theorem terminal_degree (H : Network n m) (t : Terminal n m) :
    degree (graph H) (cap H) ((graph H).terminal t) = degree H (fun _ => 1) (H.terminal t) := by
  change degree (graph H) (cap H) (H.terminal t) = _
  rw [degree_eq]
  simp [loopCap,terminal_not_ordinary]

end Pad

/-- A unit-capacity graph with even ordinary degrees admits an exact four-valent
replacement on the same terminal labels. Any integral grid optimum descends. -/
theorem normalize (G : Network n m) (he : InnerEuler G (fun _ => 1)) :
    ∃ (H : Network n m) (d : Fin H.nE → ℕ), Island.UnitFour H d ∧
      ∀ k, GridOpt H d k → GridOpt G (fun _ => 1) k := by
  let S := graph G he
  refine ⟨Pad.graph S,Pad.cap S,Pad.normal S (ordinary_degree_cases G he),?_⟩
  intro k h
  exact (wiring G he).gridOpt ((Pad.wiring S).gridOpt h)

end Multiflow.DoubleClique.FourValent

