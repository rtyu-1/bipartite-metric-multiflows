import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets

/-! Exchange the tails of two physical paths at one common vertex. Every
traversal of an identified edge is billed to the original copy that supplied
it, even if one of the recombined walks meets itself. -/
namespace Multiflow.DoubleClique.CornerPackets

open Sewing
variable {n m : ℕ} {G : Network n m}

private theorem walk_steps {u v : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV))
    (hw : G.WalksTo u xs v) : ∃ W : Walk G u v, W.steps = xs := by
  induction xs generalizing u with
  | nil =>
    change u = v at hw
    subst v
    exact ⟨.nil _, rfl⟩
  | cons h xs ih =>
    obtain ⟨W, eq⟩ := ih hw.2
    exact ⟨.cons h.1 hw.1 W, by simp [Walk.steps, eq]⟩

private theorem split_steps {u v x : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV))
    (hw : G.WalksTo u xs v) (hx : x ∈ xs.map Prod.snd) :
    ∃ L : Walk G u x, ∃ R : Walk G x v, L.steps ++ R.steps = xs := by
  induction xs generalizing u with
  | nil => simp at hx
  | cons h xs ih =>
    obtain ⟨e,w⟩ := h
    rcases List.mem_cons.mp hx with eq | mem
    · subst x
      obtain ⟨R, eq⟩ := walk_steps xs hw.2
      exact ⟨.cons e hw.1 (.nil w), R, by simp [Walk.steps, eq]⟩
    · obtain ⟨L, R, eq⟩ := ih hw.2 mem
      exact ⟨.cons e hw.1 L, R, by simp [Walk.steps, eq]⟩

private def toll (e j : Fin G.nE) : ℕ := if j = e then 1 else 0

private theorem split_hit (p : Route G) {x : Fin G.nV}
    (L : Walk G (G.terminal p.src) x) (R : Walk G x (G.terminal p.dst))
    (eq : L.steps ++ R.steps = p.steps) (e : Fin G.nE) :
    L.price (toll (G := G) e) + R.price (toll (G := G) e) = hit p e := by
  rw [← count_route, ← eq, List.map_append, List.count_append]
  exact congrArg₂ Nat.add (price_indicator L e) (price_indicator R e)

private theorem packet_pair {a b c d : Terminal n m}
    (U : Walk G (G.terminal a) (G.terminal b)) (V : Walk G (G.terminal c) (G.terminal d))
    (gain : dist a b + dist c d = 4) :
    ∃ R : List (Route G), 4 ≤ (R.map score).sum ∧ ∀ e,
      bill R e ≤ U.price (toll (G := G) e) + V.price (toll (G := G) e) := by
  obtain ⟨X, bx, sx⟩ := packet_of_walk U (fun e => U.price (toll (G := G) e)) (fun _ => le_rfl)
  obtain ⟨Y, bys, sy⟩ := packet_of_walk V (fun e => V.price (toll (G := G) e)) (fun _ => le_rfl)
  refine ⟨X ++ Y, ?_, ?_⟩
  · rw [List.map_append, List.sum_append, ← gain]
    exact Nat.add_le_add sx sy
  · intro e
    simpa [bill, List.count_append] using Nat.add_le_add (bx e) (bys e)

/-- Either cross matching of the four endpoints can be realized if its two
new pairs are strong. Walk repair removes cycles and splits at interior
terminals while retaining the original edge-ID budget. -/
theorem switch_at_common_vertex (p q : Route G) (x : Fin G.nV)
    (px : x ∈ p.steps.map Prod.snd) (qx : x ∈ q.steps.map Prod.snd)
    (pairs : (dist p.src q.src + dist p.dst q.dst = 4) ∨
      (dist p.src q.dst + dist p.dst q.src = 4)) :
    ∃ R : List (Route G), 4 ≤ (R.map score).sum ∧
      ∀ e, bill R e ≤ hit p e + hit q e := by
  obtain ⟨P, S, hp⟩ := split_steps p.steps p.walksTo px
  obtain ⟨Q, T, hq⟩ := split_steps q.steps q.walksTo qx
  rcases pairs with first | second
  · obtain ⟨R, sr, br⟩ := packet_pair (P.append Q.reverse) (S.reverse.append T) first
    refine ⟨R, sr, fun e => ?_⟩
    have b := br e
    simp only [Walk.price_append, Walk.price_reverse] at b
    have a := split_hit p P S hp e
    have c := split_hit q Q T hq e
    omega
  · obtain ⟨R, sr, br⟩ := packet_pair (P.append T) (S.reverse.append Q.reverse) second
    refine ⟨R, sr, fun e => ?_⟩
    have b := br e
    simp only [Walk.price_append, Walk.price_reverse] at b
    have a := split_hit p P S hp e
    have c := split_hit q Q T hq e
    omega

end Multiflow.DoubleClique.CornerPackets
