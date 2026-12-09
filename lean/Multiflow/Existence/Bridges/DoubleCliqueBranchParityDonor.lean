import Multiflow.Existence.Bridges.DoubleCliqueBranchParityTwo

/-! Strict terminal degree balance supplies a two-arm site whose two
labels both differ from a repeated singleton root on its own side. -/
namespace Multiflow.DoubleClique.Island
open CutParity TerminalArmEdge
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m}

def armFiber (G : Network n m) (v : Fin G.nV) : Finset (Index G) :=
  Finset.univ.filter (fun a => base a = v)

@[simp] theorem mem_armFiber {v : Fin G.nV} {a : Index G} :
    a ∈ armFiber G v ↔ base a = v := by simp [armFiber]

theorem armFiber_card {v : Fin G.nV} (ov : Ordinary G v) : (armFiber G v).card = (armsAt G v).card := by
  apply Finset.card_bij (fun a _ => a.val)
  · intro a h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,root a,mem_armFiber.mp h ▸ joins a⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e h
    obtain ⟨t,j⟩ := (Finset.mem_filter.mp h).2
    let a : Index G := ⟨e,v,t,ov,j⟩
    exact ⟨a,mem_armFiber.mpr (base_eq a ov j),rfl⟩

theorem UniqueCenterFailure.fiber_size (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (t : Terminal n m) {v} (ov : Ordinary B.G v) :
    (armFiber B.G v).card + (ordinaryEdgesAt B.G v).card = 4 := by
  obtain ⟨D⟩ := B.at_vertex dual t v ov
  rw [armFiber_card ov]
  exact arm_ordinary_sum D B.one

private theorem root_degree (B : UniqueCenterFailure n m) (t : Terminal n m) :
    degree B.G B.c (B.G.terminal t) = ∑ a : Index B.G, (if root a = t then 1 else 0 : ℕ) := by
  classical
  let marked := Finset.univ.filter (fun e => (B.G.edge e).1 = B.G.terminal t ∨ (B.G.edge e).2 = B.G.terminal t)
  have direct (e : Fin B.G.nE) (s q : Terminal n m) (join : B.G.Joins e (B.G.terminal s) (B.G.terminal q)) : False := by
    have h := B.noDirect e s q join
    rw [B.one] at h
    contradiction
  have total : degree B.G B.c (B.G.terminal t) = marked.card := by
    rw [degree,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    have block : ¬ ((B.G.edge e).1 = B.G.terminal t ∧ (B.G.edge e).2 = B.G.terminal t) :=
      fun h => direct e t t (.inl (Prod.ext h.1 h.2))
    by_cases l : (B.G.edge e).1 = B.G.terminal t <;>
      by_cases r : (B.G.edge e).2 = B.G.terminal t <;> simp_all [B.one]
  rw [total,← Finset.card_filter]
  symm
  apply Finset.card_bij (fun a _ => a.val)
  · intro a ha
    have eq := (Finset.mem_filter.mp ha).2
    rcases joins a with j | j
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr (eq ▸ congrArg Prod.snd j)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl (eq ▸ congrArg Prod.fst j)⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e h
    have mk {v} (join : B.G.Joins e v (B.G.terminal t)) : ∃ a : Index B.G, ∃ _ : a ∈ Finset.univ.filter (fun z => root z = t), a.val = e := by
      have ov : Ordinary B.G v := fun s hs => direct e s t (hs ▸ join)
      let a : Index B.G := ⟨e,v,t,ov,join⟩
      exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(unique_site (ordinary a) ov (joins a) join).2⟩,rfl⟩
    rcases (Finset.mem_filter.mp h).2 with l | r
    · exact mk (.inr (Prod.ext l rfl))
    · exact mk (.inl (Prod.ext rfl r))

private theorem strong_count (B : UniqueCenterFailure n m) (t : Terminal n m) :
    Fintype.card {a : Index B.G // root a = t} < Fintype.card {a : Index B.G // dist t (root a) = 2} := by
  classical
  simp only [Fintype.card_subtype,Finset.card_filter]
  cases t with
  | inl s =>
    have h := B.strictRed s
    simp_rw [root_degree] at h
    rw [Finset.sum_comm] at h
    have row (a : Index B.G) : (∑ i : Fin n, (if root a = Sum.inl i then 1 else 0 : ℕ)) =
        (if root a = .inl s then 1 else 0) + (if dist (.inl s) (root a) = 2 then 1 else 0) := by
      cases eq : root a with
      | inl i => by_cases hi : i = s <;> simp [dist,hi,Ne.symm,eq_comm] at *
      | inr i => simp [dist]
    simp_rw [row] at h
    rw [Finset.sum_add_distrib] at h
    omega
  | inr s =>
    have h := B.strictBlue s
    simp_rw [root_degree] at h
    rw [Finset.sum_comm] at h
    have row (a : Index B.G) : (∑ i : Fin m, (if root a = Sum.inr i then 1 else 0 : ℕ)) =
        (if root a = .inr s then 1 else 0) + (if dist (.inr s) (root a) = 2 then 1 else 0) := by
      cases eq : root a with
      | inr i => by_cases hi : i = s <;> simp [dist,hi,Ne.symm,eq_comm] at *
      | inl i => simp [dist]
    simp_rw [row] at h
    rw [Finset.sum_add_distrib] at h
    omega

theorem UniqueCenterFailure.branch_fiber (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (a : Index B.G) (h : base a ∈ branching B.G) :
    armFiber B.G (base a) = {a} := by
  have size := B.fiber_size dual (root a) (ordinary a)
  have deg := (Finset.mem_filter.mp h).2
  have one : (armFiber B.G (base a)).card = 1 := by omega
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp one
  have aq : a ∈ armFiber B.G (base a) := mem_armFiber.mpr rfl
  rw [hq,Finset.mem_singleton] at aq
  exact aq ▸ hq

private theorem far_trans {s t q : Terminal n m} (a : dist s t = 2) (b : dist t q = 2) (ne : q ≠ s) : dist s q = 2 := by
  cases s <;> cases t <;> cases q <;> simp only [dist] at * <;> split_ifs at * <;> simp_all

/-- At least one ordinary vertex has two different arms whose roots are
both at distance two from the common singleton root. -/
theorem UniqueCenterFailure.two_branch_weak_donor (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (a b : Index B.G)
    (only : branching B.G = {base a,base b}) (weak : dist (root a) (root b) ≠ 2) :
    ∃ d f : Index B.G, d ≠ f ∧ base d = base f ∧ dist (root a) (root d) = 2 ∧ dist (root a) (root f) = 2 := by
  classical
  let P := {x : Index B.G // dist (root a) (root x) = 2}
  let Q := {x : Index B.G // root x = root a}
  have strict := strong_count B (root a)
  by_contra absent
  have multiple (x : P) : ∃ y : Index B.G, y ≠ x.val ∧ base y = base x.val := by
    by_contra! none
    have single : armFiber B.G (base x.val) = {x.val} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_armFiber.mpr rfl, fun j hj => by
        by_contra ne
        exact none j ne (mem_armFiber.mp hj)⟩
    have size := B.fiber_size dual (root a) (ordinary x.val)
    rw [single,Finset.card_singleton] at size
    have bran : base x.val ∈ branching B.G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have branchroot (j : Index B.G) (atJ : base x.val = base j) : x.val = j := by
      have mem : j ∈ armFiber B.G (base x.val) := mem_armFiber.mpr atJ.symm
      rw [single,Finset.mem_singleton] at mem
      exact mem.symm
    rw [only,Finset.mem_insert,Finset.mem_singleton] at bran
    have far := x.property
    rcases bran with h|h
    · rw [branchroot a h] at far
      cases eq : root a <;> simp [eq,dist] at far
    · rw [branchroot b h] at far
      exact weak far
  choose mate ne loc using multiple
  have labels (x : P) : root (mate x) = root a := by
    have h := B.distinct_same_color_arms dual (ordinary x.val) _ _
      (fun eq => ne x (Subtype.ext eq.symm)) _ _ (joins x.val) (loc x ▸ joins (mate x))
    by_contra neq
    have strong := x.property
    have far := far_trans strong h neq
    exact absent ⟨x.val,mate x,(ne x).symm,(loc x).symm,x.property,far⟩
  let embed (x : P) : Q := ⟨mate x,labels x⟩
  have inj : Function.Injective embed := by
    intro x y h
    by_contra neq
    have d : x.val ≠ y.val := fun eq => neq (Subtype.ext eq)
    have eq : mate x = mate y := congrArg Subtype.val h
    exact absent ⟨x.val,y.val,d,(loc x).symm.trans ((congrArg base eq).trans (loc y)),x.property,y.property⟩
  exact (Nat.not_le.mpr strict) (Fintype.card_le_of_injective embed inj)

theorem UniqueCenterFailure.two_branch_donor (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (a b : Index B.G)
    (only : branching B.G = {base a,base b}) (same : root b = root a) :
    ∃ d f : Index B.G, d ≠ f ∧ base d = base f ∧ dist (root a) (root d) = 2 ∧ dist (root a) (root f) = 2 := by
  apply B.two_branch_weak_donor dual a b only
  rw [same]
  cases root a <;> simp [dist]

end
end Multiflow.DoubleClique.Island
