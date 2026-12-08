import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagEnds
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagCut
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTaggedPartners
import Multiflow.Existence.Reassembly.DoubleCliqueSewing

/-! Strip the auxiliary gate arms from terminal routes and restore one
traversal of the cut physical sleeve. All original edge IDs are retained. -/
namespace Multiflow.DoubleClique.Island

open Sewing
variable {n m : ℕ} {G : Network n m} {e : Fin G.nE}
variable {red : Bool → Fin n} {blue : Bool → Fin m}

/-- Erasing the edge-ID embedding reproduces the entire physical walk;
the endpoints of every step and the order of parallel edges are retained. -/
theorem project_untagged_walk {u v}
    (xs : PhysicalSteps (tagNetwork e red blue)) (walk : (tagNetwork e red blue).WalksTo u xs v)
    (old : ∀ j : Fin 4, j.natAdd G.nE ∉ xs.map Prod.fst) :
    ∃ w : Walk G u v, oldSteps w.steps = xs := by
  induction xs generalizing u with
  | nil =>
    change u = v at walk
    subst v
    exact ⟨.nil _, rfl⟩
  | cons z xs ih =>
    obtain ⟨f,t⟩ := z
    have original : ∃ j : Fin G.nE, j.castAdd 4 = f := by
      refine Fin.addCases (motive := fun k => k = f → ∃ j : Fin G.nE, j.castAdd 4 = f)
        (fun j h => ⟨j,h⟩) (fun j h => False.elim (old j (h ▸ List.mem_cons_self))) f rfl
    obtain ⟨j,rfl⟩ := original
    obtain ⟨w, hw⟩ := ih walk.2 (fun j hj => old j (List.mem_cons_of_mem _ hj))
    have adj : G.Joins j u t := by
      simpa [Network.Joins, tagNetwork, Fin.addCases_left] using walk.1
    exact ⟨.cons j adj w, congrArg ((j.castAdd 4,t) :: ·) hw⟩

/-- The price of original edge occurrences only; every new tag has price zero. -/
def originalTagPrice (G : Network n m) (l : Fin G.nE → ℕ)
    (xs : List (Fin (G.nE + 4) × Fin G.nV)) : ℕ :=
  (xs.map fun z => Fin.addCases l (fun _ : Fin 4 => 0) z.1).sum

/-- The old-edge indicator reads the multiplicity of exactly the embedded
identifier, independently of any parallel or tagged edges on the walk. -/
theorem originalTagPrice_indicator (j : Fin G.nE) (xs : List (Fin (G.nE + 4) × Fin G.nV)) :
    originalTagPrice G (fun f => if f = j then 1 else 0) xs =
      (xs.map Prod.fst).count (j.castAdd 4) := by
  have same (f : Fin (G.nE + 4)) :
      Fin.addCases (fun i => if i = j then 1 else 0) (fun _ : Fin 4 => 0) f =
        (if f = j.castAdd 4 then 1 else 0 : ℕ) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) f
    · simp [Fin.addCases_left]
    · have off : i.natAdd G.nE ≠ j.castAdd 4 := by
        intro h
        have k := congrArg Fin.val h
        change G.nE + i.val = j.val at k
        omega
      simp [Fin.addCases_right, off]
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change Fin.addCases (fun f => if f = j then 1 else 0) (fun _ : Fin 4 => 0) z.1 +
      originalTagPrice G _ xs = (z.1 :: xs.map Prod.fst).count _
    rw [same z.1, ih]
    by_cases h : z.1 = j.castAdd 4
    · simp [h, List.count_cons, Nat.add_comm]
    · simp [h, Ne.symm h, List.count_cons]

private theorem originalTagPrice_embed {u v} (w : Walk G u v) (l : Fin G.nE → ℕ) :
    originalTagPrice G l (oldSteps w.steps) = w.price l := by
  induction w with
  | nil => rfl
  | cons j _ w ih =>
    simpa [originalTagPrice, Walk.steps, Walk.price, oldSteps, Fin.addCases_left] using
      congrArg (l j + ·) ih

theorem recover_untagged_route (p : Route (tagNetwork e red blue))
    (old : ∀ j : Fin 4, j.natAdd G.nE ∉ p.steps.map Prod.fst) :
    ∃ w : Walk G (G.terminal p.src) (G.terminal p.dst),
      ∀ l, w.price l = originalTagPrice G l p.steps := by
  obtain ⟨w, same⟩ := project_untagged_walk p.steps p.walksTo old
  exact ⟨w, fun l => same ▸ (originalTagPrice_embed w l).symm⟩

def TagEnds {H : Network n m} (p : Route H) (t other : Terminal n m) : Prop :=
  (p.src = other ∧ p.dst = t) ∨ (p.src = t ∧ p.dst = other)

theorem TagEnds.unique {H : Network n m} {p : Route H} {t a b}
    (ha : TagEnds p t a) (hb : TagEnds p t b) : a = b := by
  rcases ha with ⟨s,d⟩ | ⟨s,d⟩ <;> rcases hb with ⟨s',d'⟩ | ⟨s',d'⟩
  · exact s.symm.trans s'
  · exact s.symm.trans (s'.trans (d.symm.trans d'))
  · exact d.symm.trans (d'.trans (s.symm.trans s'))
  · exact d.symm.trans d'

/-- When only the indicated arm occurs, deleting it leaves an original
walk from the other true terminal to the gate. Every original edge price
is preserved, in particular the indicator of any individual physical ID. -/
theorem strip_tag (p : Route (tagNetwork e red blue)) (i : Fin 4) (gate : Fin G.nV)
    (t : Terminal n m) (arm : tagPair e red blue i = (gate, G.terminal t))
    (used : p.uses (i.natAdd G.nE) = true)
    (only : ∀ j : Fin 4, p.uses (j.natAdd G.nE) = true → j = i) :
    ∃ other : Terminal n m, TagEnds p t other ∧
      ∃ w : Walk G (G.terminal other) gate, ∀ l, w.price l = originalTagPrice G l p.steps := by
  have nodup := edges_nodup p.steps p.walksTo p.simple
  rcases tag_at_end p i gate t arm used with ⟨xs, path, walk, target⟩ | ⟨xs, path, walk, source⟩
  · have old (j : Fin 4) (hj : j.natAdd G.nE ∈ xs.map Prod.fst) : False := by
      have mem : p.uses (j.natAdd G.nE) = true := by
        apply List.contains_iff_mem.mpr
        rw [path, List.map_append]
        exact List.mem_append_left _ hj
      obtain rfl := only j mem
      rw [path, List.map_append] at nodup
      exact (List.nodup_append.mp nodup).2.2 hj List.mem_cons_self
    obtain ⟨w, emb⟩ := project_untagged_walk xs walk old
    refine ⟨p.src, Or.inl ⟨rfl,target⟩, w, fun l => ?_⟩
    rw [path, ← emb, ← originalTagPrice_embed w l]
    simp [originalTagPrice, Fin.addCases_right]
  · have old (j : Fin 4) (hj : j.natAdd G.nE ∈ xs.map Prod.fst) : False := by
      have mem : p.uses (j.natAdd G.nE) = true := by
        apply List.contains_iff_mem.mpr
        rw [path]
        exact List.mem_cons_of_mem _ hj
      obtain rfl := only j mem
      rw [path, List.map_cons] at nodup
      exact (List.nodup_cons.mp nodup).1 hj
    obtain ⟨w, emb⟩ := project_untagged_walk xs walk old
    refine ⟨p.dst, Or.inr ⟨source,rfl⟩, w.reverse, fun l => ?_⟩
    rw [Walk.price_reverse, path, ← emb, ← originalTagPrice_embed w l]
    simp [originalTagPrice, Fin.addCases_right]

theorem cornerTag_pair (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (side isBlue : Bool) : tagPair e red blue (tagIndex side isBlue) =
      (gateVertex (G := G) e side, G.terminal (tagRoot red blue side isBlue)) := by
  cases side <;> cases isBlue <;> rfl

/-- Strip one path at each gate and insert the original sleeve once.
The reward endpoints stay identified with the opposite true endpoints of
the two given paths; the price identity counts every old traversal exactly. -/
theorem recover_corner_pair (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (isBlue : Bool) (p : Bool → Route (tagNetwork e red blue))
    (used : ∀ b, (p b).uses ((tagIndex b isBlue).natAdd G.nE) = true)
    (only : ∀ b (j : Fin 4), (p b).uses (j.natAdd G.nE) = true → j = tagIndex b isBlue) :
    ∃ other : Bool → Terminal n m, (∀ b, TagEnds (p b) (tagRoot red blue b isBlue) (other b)) ∧
      ∃ w : Walk G (G.terminal (other false)) (G.terminal (other true)), ∀ l,
        w.price l = originalTagPrice G l (p false).steps + l e + originalTagPrice G l (p true).steps := by
  choose other ends w prices using fun b => strip_tag (p b) (tagIndex b isBlue) (gateVertex e b)
    (tagRoot red blue b isBlue) (cornerTag_pair e red blue b isBlue) (used b) (only b)
  let crossing : Walk G (gateVertex (G := G) e false) (G.terminal (other true)) :=
    .cons e (Or.inl rfl) (w true).reverse
  refine ⟨other, ends, (w false).append crossing, fun l => ?_⟩
  simp only [Walk.price_append, crossing, Walk.price, Walk.price_reverse, prices, Nat.add_assoc]

/-- When the two active corner tags together cost more than any one
terminal reward, dual tightness excludes all other tags on these positive
paths. This discharges the combinatorial uniqueness premise of restoration. -/
theorem recover_tight_corner_pair (c : Fin G.nE → ℕ) (e : Fin G.nE) (red : Bool → Fin n)
    (blue : Bool → Fin m) (r : Bool) (f : Pinned (tagNetwork e red blue))
    {F : Stock (tagNetwork e red blue)} (valid : Feasible _ (cornerCapacity c e r) F)
    (equal : value F = pinnedCost (cornerCapacity c e r) f)
    (expensive : 2 < lengthOf (G := tagNetwork e red blue) f.val ((leftActive r).natAdd G.nE) +
      lengthOf (G := tagNetwork e red blue) f.val ((rightActive r).natAdd G.nE))
    (p : Bool → Route (tagNetwork e red blue)) (mass : Bool → ℝ)
    (mem : ∀ b, (p b, mass b) ∈ F) (pos : ∀ b, 0 < mass b)
    (used : ∀ b, (p b).uses ((tagIndex b (!r)).natAdd G.nE) = true) :
    ∃ other : Bool → Terminal n m, (∀ b, TagEnds (p b) (tagRoot red blue b (!r)) (other b)) ∧
      ∃ w : Walk G (G.terminal (other false)) (G.terminal (other true)), ∀ l,
        w.price l = originalTagPrice G l (p false).steps + l e + originalTagPrice G l (p true).steps := by
  apply recover_corner_pair e red blue (!r) p used
  intro b j hj
  exact corner_tag_unique c e red blue r f valid equal expensive (mem b) (pos b) hj (used b)

/-- At a midpoint gate, the original terminal recovered from a tight
nonowner-tagged path is precisely the geometric owner of its active color. -/
theorem restored_midpoint_owner (p : Route (tagNetwork e red blue)) (g isBlue : Bool)
    (a : Fin n) (b : Fin m) (f : Pinned (tagNetwork e red blue))
    (mid : f.val (gateVertex (G := G) e g) = .midpoint a b)
    (nr : red g ≠ a) (nb : blue g ≠ b)
    {c : Fin (G.nE + 4) → ℕ} {F : Stock (tagNetwork e red blue)}
    (valid : Feasible _ c F) (equal : value F = pinnedCost c f) {mass : ℝ}
    (mem : (p, mass) ∈ F) (pos : 0 < mass) (used : p.uses ((tagIndex g isBlue).natAdd G.nE) = true)
    {other} (ends : TagEnds p (tagRoot red blue g isBlue) other) :
    other = (if isBlue then Sum.inr b else Sum.inl a) := by
  apply ends.unique
  cases isBlue
  · exact (red_nonowner_partner (joins_tag e red blue g false) f mid nr valid equal mem pos used).symm
  · exact (blue_nonowner_partner (joins_tag e red blue g true) f mid nb valid equal mem pos used).symm

/-- At a center gate the recovered terminal has distance two from the tag,
which also identifies its color and excludes coincidence with the tag. -/
theorem restored_center_distance (p : Route (tagNetwork e red blue)) (g isBlue : Bool)
    (f : Pinned (tagNetwork e red blue)) (center : f.val (gateVertex (G := G) e g) = .center)
    {c : Fin (G.nE + 4) → ℕ} {F : Stock (tagNetwork e red blue)}
    (valid : Feasible _ c F) (equal : value F = pinnedCost c f) {mass : ℝ}
    (mem : (p, mass) ∈ F) (pos : 0 < mass) (used : p.uses ((tagIndex g isBlue).natAdd G.nE) = true)
    {other} (ends : TagEnds p (tagRoot red blue g isBlue) other) :
    dist (tagRoot red blue g isBlue) other = 2 := by
  obtain ⟨v, orient, score⟩ :=
    center_tag_partner (joins_tag e red blue g isBlue) f center valid equal mem pos used
  rw [ends.unique orient.symm]
  exact score

end Multiflow.DoubleClique.Island
