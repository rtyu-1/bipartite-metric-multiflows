import Multiflow.Model.TerminalMetrics.DoubleCliquePadding
import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

/-! Pull physical path certificates back through terminal padding or exchange.
Only terminal tags change: the walk can be read using the original edge numbers. -/

namespace Multiflow.DoubleClique.Padding

variable {n m p q : ℕ} {G : Network n m} (D : Padding G p q)

private def oldTag (t : Terminal p q) : Option {s : Terminal n m // D.tag s = t} :=
  let tags := (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr
  tags.findSome? (fun s => if h : D.tag s = t then some ⟨s,h⟩ else none)

private theorem oldTag_image (s : Terminal n m) : D.oldTag (D.tag s) = some ⟨s,rfl⟩ := by
  cases h : D.oldTag (D.tag s) with
  | none =>
    have mem : s ∈ ((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr) := by
      cases s <;> simp [List.finRange]
    have missing := List.findSome?_eq_none_iff.mp h s mem
    simp at missing
  | some t => exact congrArg some (Subtype.ext (D.tag.injective t.property))

private def readRoute (r : Route D.network) : Option (Route G) := do
  let s ← D.oldTag r.src
  let t ← D.oldTag r.dst
  let row : RawPaths.Record := ⟨(G.terminal s.val).val, (G.terminal t.val).val, 1,
    r.steps.map (fun a => a.1.val)⟩
  let ps ← RawPaths.parse G [row]
  let first ← ps.head?
  return first.1

private theorem readRoute_image (r : Route G) : D.readRoute (D.route r) = some r := by
  simp only [readRoute, route, oldTag_image, bind, Option.bind, List.map_map, step,
    Function.comp_def]
  change ((RawPaths.parse G [RawPaths.render (r,1)]).bind _) = _
  rw [RawPaths.parse_singleton_render r 1 (by decide)]
  rfl

/-- Recover the original terminal labels and physical walk of a padded route. -/
def unroute (r : Route D.network) : Route G :=
  (D.readRoute r).get (by obtain ⟨s,rfl⟩ := D.route_surjective r; rw [D.readRoute_image]; rfl)

@[simp] theorem unroute_route (r : Route G) : D.unroute (D.route r) = r := by
  simp [unroute, D.readRoute_image]

@[simp] theorem route_unroute (r : Route D.network) : D.route (D.unroute r) = r := by
  obtain ⟨s,rfl⟩ := D.route_surjective r
  rw [unroute_route]

end Multiflow.DoubleClique.Padding
