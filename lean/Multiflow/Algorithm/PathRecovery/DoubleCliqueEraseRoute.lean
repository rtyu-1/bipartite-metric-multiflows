import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

/-! Loop erasure for physical reconstruction.  A fork expansion may revisit an
ordinary vertex.  Scan the steps from the destination: when a vertex already
occurs in the retained suffix, drop the closed excursion up to that occurrence. -/
namespace Multiflow.DoubleClique.Sewing

variable {n m : ℕ} {G : Network n m}

private abbrev SimpleSubwalk (u v : Fin G.nV) (xs : List (Fin G.nE × Fin G.nV)) :=
  {ys : List (Fin G.nE × Fin G.nV) //
    G.WalksTo u ys v ∧ (u :: ys.map Prod.snd).Nodup ∧ ys.Sublist xs}

private def cutSuffix {u v z : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV))
    (walk : G.WalksTo u xs v) (nd : (u :: xs.map Prod.snd).Nodup)
    (mem : z ∈ u :: xs.map Prod.snd) : SimpleSubwalk z v xs :=
  if eq : z = u then ⟨xs, eq ▸ walk, eq ▸ nd, List.Sublist.refl _⟩
  else match xs with
  | [] => False.elim (eq (by simpa using mem))
  | x :: tail =>
    let s := cutSuffix tail walk.2 (List.nodup_cons.mp nd).2 ((List.mem_cons.mp mem).resolve_left eq)
    ⟨s.val, s.property.1, s.property.2.1, s.property.2.2.cons x⟩

private def eraseSteps {u v : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV))
    (walk : G.WalksTo u xs v) : SimpleSubwalk u v xs :=
  match xs with
  | [] => ⟨[], walk, by simp, .slnil⟩
  | x :: tail =>
    let s := eraseSteps tail walk.2
    if mem : u ∈ x.2 :: s.val.map Prod.snd then
      let t := cutSuffix s.val s.property.1 s.property.2.1 mem
      ⟨t.val, t.property.1, t.property.2.1, (t.property.2.2.trans s.property.2.2).cons x⟩
    else
      ⟨x :: s.val, ⟨walk.1, s.property.1⟩, List.nodup_cons.mpr ⟨mem, s.property.2.1⟩,
        s.property.2.2.cons₂ x⟩

open private dropLast_sublist from Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

/-- Return the actual simple route, preserving terminal labels and physical
step order. All discarded steps belong to closed excursions. -/
def eraseRoute {s t : Terminal n m} (ne : s ≠ t) (xs : List (Fin G.nE × Fin G.nV))
    (hw : G.WalksTo (G.terminal s) xs (G.terminal t))
    (proper : ∀ v ∈ (xs.map Prod.snd).dropLast, ∀ a, v ≠ G.terminal a) :
    {r : Route G // r.src = s ∧ r.dst = t ∧ r.steps.Sublist xs} :=
  let r := eraseSteps xs hw
  ⟨⟨s, t, ne, r.val, r.property.1, r.property.2.1,
    fun v hv => proper v ((dropLast_sublist (r.property.2.2.map Prod.snd)).subset hv)⟩,
    rfl, rfl, r.property.2.2⟩

end Multiflow.DoubleClique.Sewing
