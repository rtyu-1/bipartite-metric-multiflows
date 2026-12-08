import Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes

/-! Partner labels on a tight path using a physical tag arm. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

private theorem inner_or_dst (xs : PhysicalSteps G) {u v w : Fin G.nV}
    (walk : G.WalksTo u xs v) (mem : w ∈ xs.map Prod.snd) :
    w ∈ (xs.map Prod.snd).dropLast ∨ w = v := by
  induction xs generalizing u with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : w = x.2 := by simpa using mem
      exact Or.inr (h.trans walk.2)
    | cons z zs =>
      rcases List.mem_cons.mp mem with h | tail
      · exact Or.inl (List.mem_cons.mpr (Or.inl h))
      · exact (ih walk.2 tail).imp_left (List.mem_cons_of_mem _)

theorem end_of_used_arm (p : Route G) {e v} {s : Terminal n m}
    (arm : G.Joins e v (G.terminal s)) (uses : p.uses e = true) : s = p.src ∨ s = p.dst := by
  have seen := endpoints_visited _ p.walksTo (List.contains_iff_mem.mp uses)
  have visit : G.terminal s ∈ G.terminal p.src :: p.steps.map Prod.snd := by
    rcases arm with h | h
    · simpa only [h] using seen.2
    · simpa only [h] using seen.1
  rcases List.mem_cons.mp visit with h | h
  · exact Or.inl (G.terminal_injective h)
  · rcases inner_or_dst _ p.walksTo h with inner | endp
    · exact (p.interior _ inner s rfl).elim
    · exact Or.inr (G.terminal_injective endp)

private theorem gate_on_tight_path {e v w} (edge : G.Joins e v w)
    (f : Pinned G) {c : Fin G.nE → ℕ} {F : Stock G}
    (feas : Feasible G c F) (equal : value F = pinnedCost c f)
    {p : Route G} {a : ℝ} (mem : (p,a) ∈ F) (pos : 0 < a) (used : p.uses e = true) :
    siteDist (natural p.src) (f.val v) + siteDist (f.val v) (natural p.dst) =
      siteDist (natural p.src) (natural p.dst) := by
  obtain ⟨pre,post,i,j,cut,left,joins,right⟩ :=
    factor_used_edge _ p.walksTo (List.contains_iff_mem.mp used)
  have split : p.steps = pre ++ [(e,j)] ++ post := by simpa using cut
  have h := (geodesic_piece_of_positive_route f.val f.property feas equal mem pos
    pre [(e,j)] post split left (show G.WalksTo i [(e,j)] j from ⟨joins,rfl⟩) right).2
  have fi := siteDist_triangle (natural p.src) (f.val i) (f.val j)
  have fj := siteDist_triangle (f.val i) (f.val j) (natural p.dst)
  have endi := siteDist_triangle (natural p.src) (f.val i) (natural p.dst)
  have endj := siteDist_triangle (natural p.src) (f.val j) (natural p.dst)
  have vv : v = i ∨ v = j := by
    rcases edge with hx | hx <;> rcases joins with hy | hy <;>
      simp [hx,Prod.ext_iff] at hy <;> aesop
  rcases vv with rfl | rfl <;> omega

private theorem partner_of_arm {e v} {tag : Terminal n m}
    (arm : G.Joins e v (G.terminal tag)) (f : Pinned G)
    {c : Fin G.nE → ℕ} {F : Stock G} (feas : Feasible G c F) (equal : value F = pinnedCost c f)
    {p : Route G} {a : ℝ} (mem : (p,a) ∈ F) (pos : 0 < a) (used : p.uses e = true) :
    ∃ t, ((p.src = tag ∧ p.dst = t) ∨ (p.src = t ∧ p.dst = tag)) ∧
      siteDist (natural tag) (f.val v) + siteDist (f.val v) (natural t) =
        siteDist (natural tag) (natural t) := by
  have eq := gate_on_tight_path arm f feas equal mem pos used
  rcases end_of_used_arm p arm used with rfl | rfl
  · exact ⟨p.dst,Or.inl ⟨rfl,rfl⟩,eq⟩
  · refine ⟨p.src,Or.inr ⟨rfl,rfl⟩,?_⟩
    rw [siteDist_symm (natural p.dst),siteDist_symm (f.val v) (natural p.src),
      siteDist_symm (natural p.dst),Nat.add_comm]
    exact eq

/-- In doubled units the nonowner tag costs three. The only tight
completion goes to the midpoint's owner of that color. -/
theorem red_nonowner_partner {e v} {tag a : Fin n} {b : Fin m}
    (arm : G.Joins e v (G.terminal (.inl tag))) (f : Pinned G)
    (mid : f.val v = .midpoint a b) (ne : tag ≠ a)
    {c : Fin G.nE → ℕ} {F : Stock G} (feas : Feasible G c F) (equal : value F = pinnedCost c f)
    {p : Route G} {w : ℝ} (mem : (p,w) ∈ F) (pos : 0 < w) (used : p.uses e = true) :
    (p.src = .inl tag ∧ p.dst = .inl a) ∨ (p.src = .inl a ∧ p.dst = .inl tag) := by
  obtain ⟨t,ends,h⟩ := partner_of_arm arm f feas equal mem pos used
  have ht : t = .inl a := by
    cases t with
    | inl j =>
      simp only [mid,natural,siteDist,leftPrice,if_neg ne] at h
      by_contra! hn
      simp_all [leftPrice]
      split_ifs at h
      omega
    | inr j =>
      simp only [mid,natural,siteDist,leftPrice,rightPrice,if_neg ne] at h
      split_ifs at h <;> omega
  simpa [ht] using ends

theorem blue_nonowner_partner {e v} {a : Fin n} {tag b : Fin m}
    (arm : G.Joins e v (G.terminal (.inr tag))) (f : Pinned G)
    (mid : f.val v = .midpoint a b) (ne : tag ≠ b)
    {c : Fin G.nE → ℕ} {F : Stock G} (feas : Feasible G c F) (equal : value F = pinnedCost c f)
    {p : Route G} {w : ℝ} (mem : (p,w) ∈ F) (pos : 0 < w) (used : p.uses e = true) :
    (p.src = .inr tag ∧ p.dst = .inr b) ∨ (p.src = .inr b ∧ p.dst = .inr tag) := by
  obtain ⟨t,ends,h⟩ := partner_of_arm arm f feas equal mem pos used
  have ht : t = .inr b := by
    cases t with
    | inr j =>
      simp only [mid,natural,siteDist,rightPrice,if_neg ne] at h
      by_contra! hn
      simp_all [rightPrice]
      split_ifs at h
      omega
    | inl j =>
      simp only [mid,natural,siteDist,rightPrice,leftPrice,if_neg ne] at h
      split_ifs at h <;> omega
  simpa [ht] using ends

/-- A tag with a center gate always goes to a different terminal in its
own part, as the two halves through the center cost four doubled units. -/
theorem center_tag_partner {e v} {tag : Terminal n m} (arm : G.Joins e v (G.terminal tag))
    (f : Pinned G) (center : f.val v = .center)
    {c : Fin G.nE → ℕ} {F : Stock G} (feas : Feasible G c F) (equal : value F = pinnedCost c f)
    {p : Route G} {w : ℝ} (mem : (p,w) ∈ F) (pos : 0 < w) (used : p.uses e = true) :
    ∃ t, ((p.src = tag ∧ p.dst = t) ∨ (p.src = t ∧ p.dst = tag)) ∧ dist tag t = 2 := by
  obtain ⟨t,ends,h⟩ := partner_of_arm arm f feas equal mem pos used
  refine ⟨t,ends,?_⟩
  rw [center,natural_distance] at h
  have l : siteDist (natural tag) .center = 2 := by cases tag <;> rfl
  have r : siteDist .center (natural t) = 2 := by cases t <;> rfl
  omega

end Multiflow.DoubleClique.Island
