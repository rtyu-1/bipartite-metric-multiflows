import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

/-! Enumerate simple paths by following physical edge IDs. A visited vertex
cannot be revisited and each traversal spends one unit of vertex fuel. -/
namespace Multiflow.DoubleClique.SimpleRouteEnumeration
open RawPaths
open private nextVertex nextVertex_walk from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
variable {n m : ℕ} (G : Network n m)

private def walks : ℕ → Fin G.nV → List (Fin G.nV) → List (Fin G.nV × List ℕ)
  | 0, u, _ => [(u, [])]
  | fuel+1, u, seen => (u, []) :: (List.finRange G.nE).flatMap fun e =>
      match nextVertex G u e with
      | none => []
      | some w => if w.val ∈ seen then [] else
          let next := if ∀ t, w.val ≠ G.terminal t then walks fuel w.val (w.val :: seen)
            else [(w.val, [])]
          next.map fun z => (z.1, e.val :: z.2)

private theorem walks_mem {u v : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV))
    (seen : List (Fin G.nV)) (fuel : ℕ) (len : xs.length ≤ fuel)
    (path : G.WalksTo u xs v) (simple : (xs.map Prod.snd).Nodup)
    (fresh : ∀ w ∈ xs.map Prod.snd, w ∉ seen)
    (inner : ∀ w ∈ (xs.map Prod.snd).dropLast, ∀ t, w ≠ G.terminal t) :
    (v, xs.map (fun s => s.1.val)) ∈ walks G fuel u seen := by
  induction xs generalizing u seen fuel with
  | nil =>
    change u = v at path
    subst v
    cases fuel <;> simp [walks]
  | cons s xs ih =>
    rcases s with ⟨e,w⟩
    cases fuel with
    | zero => simp at len
    | succ f =>
      obtain ⟨join,tail⟩ := path
      have uniq := List.nodup_cons.mp simple
      have hw := fresh w (by simp)
      have rest := ih (w :: seen) f (by simpa using len) tail uniq.2 (by
        intro z hz
        have ne : z ≠ w := by rintro rfl; exact uniq.1 hz
        simp [ne, fresh z (by simp [hz])]) (by
        intro z hz t
        apply inner z _ t
        cases xs with
        | nil => simp at hz
        | cons a as => exact List.mem_cons_of_mem w hz)
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨e, List.mem_finRange e, ?_⟩
      rw [nextVertex_walk G u w e join]
      simp only [if_neg hw]
      apply List.mem_map.mpr
      refine ⟨(v, xs.map (fun s => s.1.val)), ?_, rfl⟩
      split
      · exact rest
      · rename_i term
        cases xs with
        | nil =>
          change w = v at tail
          simp [tail]
        | cons a as => exact (term (inner w (by simp))).elim

private def starts : List (Fin G.nV) :=
  (List.ofFn fun i => G.terminal (.inl i)) ++ (List.ofFn fun j => G.terminal (.inr j))

private theorem start_mem (t : Terminal n m) : G.terminal t ∈ starts G := by
  cases t with
  | inl i => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  | inr j => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

private def records : List RawPaths.Record :=
  (starts G).flatMap fun s =>
    (walks G G.nV s [s]).map fun z => ⟨s.val, z.1.val, 1, z.2⟩

private theorem render_mem (p : Route G) : render (p,1) ∈ records G := by
  have sz := p.simple.length_le_card
  simp only [List.length_cons,List.length_map,Fintype.card_fin] at sz
  have h := List.nodup_cons.mp p.simple
  have mem := walks_mem G p.steps [G.terminal p.src] G.nV (by omega) p.walksTo h.2 (by
    intro z hz
    simp only [List.mem_singleton]
    rintro rfl
    exact h.1 hz) p.interior
  exact List.mem_flatMap.mpr ⟨G.terminal p.src, start_mem G p.src,
    List.mem_map.mpr ⟨_,mem,rfl⟩⟩

/-- Only true terminal-to-terminal paths surviving the original parser enter the pool. -/
def routes : List (Route G) :=
  (records G).filterMap fun r => ((RawPaths.read G r).map fun p => p.val.1)

theorem mem_routes (p : Route G) : p ∈ routes G := by
  have one := RawPaths.parse_singleton_render p 1 (by decide)
  apply List.mem_filterMap.mpr
  refine ⟨render (p,1),render_mem G p,?_⟩
  cases h : RawPaths.read G (render (p,1)) with
  | none => simp [RawPaths.parse,h] at one
  | some q =>
    have same : q.val = (p,1) := by simpa [RawPaths.parse,h] using one
    simp [same]

/-- A list of at most `b` entries per parent makes the whole layer finite. -/
theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (b : ℕ)
    (each : ∀ x ∈ xs, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := each x List.mem_cons_self
    have tail := ih (fun y hy => each y (List.mem_cons_of_mem x hy))
    simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      using Nat.add_le_add head tail

private theorem walks_length (fuel : ℕ) (u : Fin G.nV) (seen : List (Fin G.nV)) :
    (walks G fuel u seen).length ≤ (G.nE+1)^fuel := by
  induction fuel generalizing u seen with
  | zero => simp [walks]
  | succ f ih =>
    rw [walks, List.length_cons, pow_succ]
    let t := (G.nE+1)^f
    have pos : 1 ≤ t := pow_pos (Nat.succ_pos _) _
    apply Nat.le_trans (Nat.add_le_add_right (flatMap_length_le _ _ t ?_) 1)
    · simp only [List.length_finRange]
      change G.nE*t+1 ≤ t*(G.nE+1)
      nlinarith only [pos]
    · intro e _
      cases h : nextVertex G u e with
      | none => simp
      | some w =>
        simp only
        split
        · exact Nat.zero_le _
        · split
          · simpa only [List.length_map] using ih w.val (w.val :: seen)
          · simpa using pos

/-- Number of actual candidate orientations, including separate parallel IDs. -/
theorem routes_length : (routes G).length ≤ (n+m)*(G.nE+1)^G.nV := by
  have keep : (routes G).length ≤ (records G).length := List.length_filterMap_le _ _
  apply keep.trans
  calc
    _ ≤ (starts G).length * (G.nE+1)^G.nV := by
      apply flatMap_length_le
      intro s _
      simpa only [List.length_map] using walks_length G G.nV s [s]
    _ = _ := by simp [starts]

end Multiflow.DoubleClique.SimpleRouteEnumeration
