import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitEnvelope
import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitSlots

/-! Finite verification of two port tolls on every normalized triple of ordered links. -/
namespace Multiflow.DoubleClique.Island.NaturalFork

/-- At the two slots of pairing k, a normalized midpoint name is bounded by
the corresponding slot index. -/
private inductive Short (x y : ℕ) where
  | rootFirst
  | centerFirst
  | mid (a : Fin x) (b : Fin y)

private def Short.pattern {x y : ℕ} : Short x y → UnitPattern
  | .rootFirst => .rootFirst
  | .centerFirst => .centerFirst
  | .mid a b => .midpoints (a.val : Fin 8) (b.val : Fin 8)

private theorem short_cover (w : Fin 3 → UnitPattern) (bounded : SlotBounded (fun k => (w k).site))
    (k : Fin 3) : ∃ t : Short (2*k.val+1) (2*k.val+2), t.pattern = w k := by
  cases e : w k with
  | rootFirst => exact ⟨.rootFirst,rfl⟩
  | centerFirst => exact ⟨.centerFirst,rfl⟩
  | midpoints a b =>
    have ha := bounded k 0 0 a (by change (w k).site 0 = _; rw [e]; rfl)
    have hb := bounded k 1 0 b (by change (w k).site 1 = _; rw [e]; rfl)
    change a.val ≤ 2*k.val+0 at ha
    change b.val ≤ 2*k.val+1 at hb
    refine ⟨.mid ⟨a.val, by omega⟩ ⟨b.val, by omega⟩, ?_⟩
    simp [Short.pattern]

private instance {a b : ℕ} {P : Short a b → Prop} [DecidablePred P] : Decidable (∀ t, P t) :=
  decidable_of_iff (P .rootFirst ∧ P .centerFirst ∧ ∀ x y, P (.mid x y)) (by
    constructor
    · rintro ⟨l,r,m⟩ t; cases t <;> first | exact l | exact r | apply m
    · exact fun h => ⟨h _,h _,fun _ _ => h _⟩)

private instance (w : UnitPattern) : Decidable w.valid := by
  cases w <;> unfold UnitPattern.valid <;> infer_instance
private instance (q : Fin 3 → Fin 2 → Site 3 8) : Decidable (SlotNormalized q) := by
  unfold SlotNormalized
  infer_instance
private instance (w : Fin 3 → UnitPattern) (P Q : Fin 4) : Decidable (UnitEnvelope w P Q) := by
  unfold UnitEnvelope
  infer_instance

private def covered (x : Short 1 2) (y : Short 3 4) (z : Short 5 6) : Prop :=
  let w := ![x.pattern, y.pattern, z.pattern]
  (∀ k, (w k).valid) → SlotNormalized (fun k => (w k).site) → ∃ P Q, UnitEnvelope w P Q

private instance (x : Short 1 2) (y : Short 3 4) (z : Short 5 6) : Decidable (covered x y z) := by
  unfold covered
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem inspect : ∀ x y z, covered x y z := by
  intro x y
  cases x <;> cases y
  all_goals repeat' first | rename_i a; fin_cases a
  all_goals decide +kernel

theorem unitPattern_cover (w : Fin 3 → UnitPattern) (valid : ∀ k, (w k).valid)
    (bounded : SlotBounded (fun k => (w k).site)) (norm : SlotNormalized (fun k => (w k).site)) :
    ∃ P Q, UnitEnvelope w P Q := by
  obtain ⟨x,hx⟩ := short_cover w bounded 0
  obtain ⟨y,hy⟩ := short_cover w bounded 1
  obtain ⟨z,hz⟩ := short_cover w bounded 2
  have eq : w = ![x.pattern, y.pattern, z.pattern] := by
    funext k
    fin_cases k <;> first | exact hx.symm | exact hy.symm | exact hz.symm
  subst w
  exact inspect x y z valid norm

end Multiflow.DoubleClique.Island.NaturalFork
