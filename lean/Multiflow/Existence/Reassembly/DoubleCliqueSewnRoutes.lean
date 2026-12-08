import Multiflow.Model.Duality.DoubleCliquePrice

/-! Erasing loops from a concatenation of physical path fragments. The
surviving steps form a sublist on the original edge identifiers. -/
namespace Multiflow.DoubleClique.Sewing

variable {n m : ℕ} {G : Network n m}

private theorem suffix_at {u v z : Fin G.nV}
    (xs : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo u xs v)
    (nd : (u :: xs.map Prod.snd).Nodup) (mem : z ∈ u :: xs.map Prod.snd) :
    ∃ ys, G.WalksTo z ys v ∧ (z :: ys.map Prod.snd).Nodup ∧ ys.Sublist xs := by
  induction xs generalizing u with
  | nil =>
    obtain rfl : z = u := by simpa using mem
    exact ⟨[],walk,nd,.slnil⟩
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨_,walk,nd,List.Sublist.refl _⟩
    · obtain ⟨ys,h,hs,sub⟩ := ih walk.2 (List.nodup_cons.mp nd).2 hm
      exact ⟨ys,h,hs,sub.cons x⟩

theorem erase_walk {u v : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV))
    (walk : G.WalksTo u xs v) :
    ∃ ys, G.WalksTo u ys v ∧ (u :: ys.map Prod.snd).Nodup ∧ ys.Sublist xs := by
  induction xs generalizing u with
  | nil => exact ⟨[],walk,by simp,.slnil⟩
  | cons x xs ih =>
    obtain ⟨ys,h,hs,sub⟩ := ih walk.2
    by_cases mem : u ∈ x.2 :: ys.map Prod.snd
    · obtain ⟨zs,hz,nd,zsub⟩ := suffix_at ys h hs mem
      exact ⟨zs,hz,nd,(zsub.trans sub).cons x⟩
    · exact ⟨x :: ys,⟨walk.1,h⟩,List.nodup_cons.mpr ⟨mem,hs⟩,sub.cons₂ x⟩

private theorem dropLast_sublist {α : Type*} {xs ys : List α} (sub : xs.Sublist ys) :
    xs.dropLast.Sublist ys.dropLast := by
  induction sub with
  | slnil => exact .slnil
  | @cons xs ys a _ ih =>
    cases ys with
    | nil => exact ih
    | cons b ys => exact ih.cons a
  | @cons₂ xs ys a h ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons b xs =>
      cases ys with
      | nil => cases h
      | cons c ys => exact ih.cons₂ a

/-- For distinct root labels, a walk with ordinary internal vertices gives
a proper simple route joining the same roots and using a sublist of the
physical steps. The construction permits arbitrarily many zero-price loops. -/
theorem route_of_walk {s t : Terminal n m} (ne : s ≠ t)
    (xs : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo (G.terminal s) xs (G.terminal t))
    (proper : ∀ v ∈ (xs.map Prod.snd).dropLast, ∀ a, v ≠ G.terminal a) :
    ∃ r : Route G, r.src = s ∧ r.dst = t ∧ r.steps.Sublist xs := by
  obtain ⟨ys,walk,nd,sub⟩ := erase_walk xs hw
  exact ⟨⟨s,t,ne,ys,walk,nd,fun v hv => proper v ((dropLast_sublist (sub.map Prod.snd)).subset hv)⟩,
    rfl,rfl,sub⟩

private theorem split_at_interior {E V : Type} (xs : List (E × V)) {v : V}
    (mem : v ∈ (xs.map Prod.snd).dropLast) :
    ∃ l e r, xs = l ++ (e,v)::r ∧ r ≠ [] := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil => simp at mem
    | cons y ys =>
      change v ∈ x.2 :: ((y::ys).map Prod.snd).dropLast at mem
      rcases List.mem_cons.mp mem with rfl | ht
      · exact ⟨[],x.1,y::ys,rfl,List.cons_ne_nil _ _⟩
      · obtain ⟨l,e,r,eq,nr⟩ := ih ht
        exact ⟨x::l,e,r,congrArg (x :: ·) eq,nr⟩

private theorem cut_walk (l : List (Fin G.nE × Fin G.nV)) {e v r u w}
    (walk : G.WalksTo u (l ++ (e,v)::r) w) :
    G.WalksTo u (l ++ [(e,v)]) v ∧ G.WalksTo v r w := by
  induction l generalizing u with
  | nil => exact ⟨⟨walk.1,rfl⟩,walk.2⟩
  | cons x xs ih =>
    obtain ⟨part,tail⟩ := ih walk.2
    exact ⟨⟨walk.1,part⟩,tail⟩

private theorem triangle (s u t : Terminal n m) :
    dist s t ≤ dist s u + dist u t := by
  cases s <;> cases u <;> cases t <;> simp only [dist] <;>
    split_ifs <;> simp_all

/-- An arbitrary physical terminal walk (possibly repeating vertices or
passing through other terminals) yields a list of proper routes. Their
concatenated physical steps are a sublist of the input and their total
reward can only increase when splitting at internal terminals. Thus this
normalization applies to integral copies, including zero-price detours. -/
theorem routes_of_walk (s t : Terminal n m) (xs : List (Fin G.nE × Fin G.nV))
    (hw : G.WalksTo (G.terminal s) xs (G.terminal t)) :
    ∃ R : List (Route G), (R.flatMap Route.steps).Sublist xs ∧
      dist s t ≤ (R.map fun p => dist p.src p.dst).sum := by
  classical
  by_cases eq : s = t
  · subst t
    refine ⟨[],List.nil_sublist _,?_⟩
    cases s <;> simp [dist]
  by_cases proper : ∀ v ∈ (xs.map Prod.snd).dropLast, ∀ a, v ≠ G.terminal a
  · obtain ⟨p,src,dst,sub⟩ := route_of_walk eq xs hw proper
    exact ⟨[p],by simpa using sub,by simp [src,dst]⟩
  push_neg at proper
  obtain ⟨v,hv,a,rfl⟩ := proper
  obtain ⟨l,e,r,split,nr⟩ := split_at_interior xs hv
  have size : xs.length = l.length + (r.length + 1) := by simp [split]
  rw [split] at hw
  obtain ⟨walkL,walkR⟩ := cut_walk l hw
  have positive : 0 < r.length := List.length_pos_of_ne_nil nr
  obtain ⟨A,subA,valA⟩ := routes_of_walk s a (l ++ [(e,G.terminal a)]) walkL
  obtain ⟨B,subB,valB⟩ := routes_of_walk a t r walkR
  refine ⟨A ++ B,?_,?_⟩
  · rw [split]
    simpa [List.flatMap_append,List.append_assoc] using subA.append subB
  · simpa using (triangle s a t).trans (Nat.add_le_add valA valB)
termination_by xs.length
decreasing_by all_goals (simp; omega)

end Multiflow.DoubleClique.Sewing
