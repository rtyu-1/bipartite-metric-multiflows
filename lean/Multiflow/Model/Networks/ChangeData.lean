import Multiflow.Model.Networks.Network

/-! Transport actual path stocks when only the integer capacities and quotas change. -/
namespace Multiflow

def Instance.withData (G : Instance) (c : Fin G.nE → Nat) (d : Commodity → Nat) : Instance :=
  { G with capacity := c, demand := d }

variable {G : Instance} {c : Fin G.nE → Nat} {d : Commodity → Nat}

theorem sameWalk {u v : Fin G.nV} {s : List (Fin G.nE × Fin G.nV)} :
    (G.withData c d).WalksTo u s v ↔ G.WalksTo u s v := by
  induction s generalizing u with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨e,w⟩ := step
    exact and_congr Iff.rfl ih

def Route.withData (p : Route G) (c : Fin G.nE → Nat) (d : Commodity → Nat) :
    Route (G.withData c d) :=
  ⟨p.commodity, p.steps, sameWalk.mpr p.walksTo, p.simple⟩

def Route.forgetData (p : Route (G.withData c d)) : Route G :=
  ⟨p.commodity, p.steps, sameWalk.mp p.walksTo, p.simple⟩

/-- Sum of any filtered stock after a path and weight transformation. -/
theorem Stock.weightWhere_map {H : Instance} {W U : Type}
    [Zero W] [Add W] [Zero U] [Add U]
    (F : Stock G W) (route : Route G → Route H) (weight : W → U)
    (zero : weight 0 = 0) (add : ∀ a b, weight (a + b) = weight a + weight b)
    (keep : Route H → Bool) :
    Stock.weightWhere (F.map fun pw => (route pw.1, weight pw.2)) keep =
      weight (Stock.weightWhere F fun p => keep (route p)) := by
  induction F with
  | nil => exact zero.symm
  | cons entry tail ih =>
    rcases entry with ⟨p,w⟩
    simp only [List.map_cons, Stock.weightWhere, ih, add]
    by_cases h : keep (route p) = true <;> simp [h, zero]

private theorem sum_mod_two {α : Type} (xs : List α) (f g : α → Nat)
    (hf : ∀ x, f x % 2 = g x % 2) :
    (xs.map f).sum % 2 = (xs.map g).sum % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, Nat.add_mod (g x), hf x, ih]

/-- Pointwise preservation of capacity and quota parities preserves joint Euler. -/
theorem Instance.jointEuler_withData_iff (hC : ∀ e, c e % 2 = G.capacity e % 2)
    (hD : ∀ k, d k % 2 = G.demand k % 2) :
    (G.withData c d).JointEuler ↔ G.JointEuler := by
  have sup (v : Fin G.nV) :
      (G.withData c d).supplyDegree v % 2 = G.supplyDegree v % 2 := by
    apply sum_mod_two
    intro e
    change ((if (G.edge e).1 = v then c e else 0) +
      (if (G.edge e).2 = v then c e else 0)) % 2 = _
    by_cases h₁ : (G.edge e).1 = v <;> by_cases h₂ : (G.edge e).2 = v <;>
      simp [h₁, h₂, Nat.add_mod, hC]
  have dem (v : Fin G.nV) :
      (G.withData c d).demandDegree v % 2 = G.demandDegree v % 2 := by
    apply sum_mod_two
    intro k
    change ((if G.source k = v then d k else 0) +
      (if G.target k = v then d k else 0)) % 2 = _
    by_cases h₁ : G.source k = v <;> by_cases h₂ : G.target k = v <;>
      simp [h₁, h₂, Nat.add_mod, hD]
  unfold Instance.JointEuler
  constructor <;> intro h v <;>
    have := h v <;> have := sup v <;> have := dem v <;> omega

end Multiflow
