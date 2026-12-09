import Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledRoutes
import Multiflow.Center.TerminalArms.DoubleCliqueDominantArms

/-! Integral rounding at a saturated neutral island by pooling one color.
All statements use the original edge identifiers of its supply network. -/
namespace Multiflow.DoubleClique.Pooling

variable {n m p q : ℕ} {G : Network n m}

theorem project_stock (tag : Terminal n m → Terminal p q) (F : Stock G)
    (nonneg : ∀ x ∈ F, 0 ≤ x.2)
    (good : ∀ x ∈ F, 0 < x.2 → tag x.1.src ≠ tag x.1.dst ∧
      dist (tag x.1.src) (tag x.1.dst) = dist x.1.src x.1.dst) :
    ∃ H : Stock (network G tag), (∀ x ∈ H, 0 ≤ x.2) ∧
      (∀ e, load H e ≤ load F e) ∧ value H = value F := by
  induction F with
  | nil => exact ⟨[],by simp,fun _ => le_rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨H,hn,hc,hv⟩ := ih (fun a ha => nonneg a (List.mem_cons_of_mem _ ha))
      (fun a ha => good a (List.mem_cons_of_mem _ ha))
    have nn := nonneg x List.mem_cons_self
    rcases nn.eq_or_lt with hz | hp
    · refine ⟨H,hn,fun e => ?_,?_⟩
      · simpa [load,← hz] using hc e
      · simpa [value,← hz] using hv
    · obtain ⟨ne,score⟩ := good x List.mem_cons_self hp
      obtain ⟨s,hs,ht,edges⟩ := project_route G tag x.1 ne
      refine ⟨(s,x.2)::H, List.forall_mem_cons.mpr ⟨nn,hn⟩,fun e => ?_,?_⟩
      · have charge : (if s.uses e then x.2 else 0) ≤ (if x.1.uses e then x.2 else 0) := by
          by_cases he : s.uses e = true
          · simp [he,edges e he]
          · by_cases h : x.1.uses e = true <;> simp [he,h,nn]
        exact add_le_add charge (hc e)
      · change (dist s.src s.dst : ℝ) * x.2 + value H = _ + value xs
        rw [hs,ht,score,hv]

theorem lift_stock (tag : Terminal n m → Terminal p q)
    (metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t)
    (H : Stock (network G tag)) :
    ∃ F : Stock G, (∀ x ∈ H, 0 ≤ x.2) → (∀ x ∈ F, 0 ≤ x.2) ∧
      (∀ e, load F e = load H e) ∧ value F = value H ∧
      ∀ k, OnGrid k H → OnGrid k F := by
  induction H with
  | nil => exact ⟨[],fun _ => ⟨by simp,fun _ => rfl,rfl,fun _ h => fun _ hx => by simp at hx⟩⟩
  | cons x xs ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨r,hs,ht,edges⟩ := lift_route G tag x.1
    refine ⟨(r,x.2)::F,fun nn => ?_⟩
    obtain ⟨hn,hc,hv,hgrid⟩ := hF (fun a ha => nn a (List.mem_cons_of_mem _ ha))
    have score : dist x.1.src x.1.dst = dist r.src r.dst := by
      rw [← hs,← ht]
      apply metric
      simpa [hs,ht] using x.1.distinct
    refine ⟨List.forall_mem_cons.mpr ⟨nn x List.mem_cons_self,hn⟩,fun e => ?_,?_,?_⟩
    · change (if r.uses e then x.2 else 0) + load F e =
        (if x.1.uses e then x.2 else 0) + load xs e
      rw [edges,hc]
    · change (dist r.src r.dst : ℝ) * x.2 + value F =
        (dist x.1.src x.1.dst : ℝ) * x.2 + value xs
      rw [score,hv]
    · intro k grid a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · exact grid x List.mem_cons_self
      · exact hgrid k (fun b hb => grid b (List.mem_cons_of_mem _ hb)) a tail

/-- Pooling transports a grid optimum when distinct pooled endpoints
retain their distance and one original optimum separates all its
positive paths. Saturation of the terminal ceiling is unnecessary. -/
theorem gridOpt_of_separated_optimum {k : ℕ} (tag : Terminal n m → Terminal p q)
    (metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t)
    {c : Fin G.nE → ℕ} (F : Stock G) (opt : Optimal G c F)
    (sep : ∀ x ∈ F, 0 < x.2 → tag x.1.src ≠ tag x.1.dst)
    (pooled : GridOpt (network G tag) c k) : GridOpt G c k := by
  obtain ⟨P,nn,bud,score⟩ := project_stock tag F opt.1.1
    (fun x hx pos => ⟨sep x hx pos,metric _ _ (sep x hx pos)⟩)
  obtain ⟨U,⟨uv,best⟩,ug⟩ := pooled
  obtain ⟨V,hV⟩ := lift_stock tag metric U
  obtain ⟨vn,vl,vv,vg⟩ := hV uv.1
  refine ⟨V,⟨⟨vn,fun e => (vl e).le.trans (uv.2 e)⟩,?_⟩,vg k ug⟩
  intro H hv
  rw [vv]
  apply (opt.2 H hv).trans
  rw [← score]
  exact best P ⟨nn,fun e => (bud e).trans (opt.1.2 e)⟩

/-- Identify every other red label with label 1; the dominant root becomes
label 0. All blue labels retain their identities. -/
def ownerTag (a : Fin n) : Terminal n m → Terminal 2 m
  | .inl i => .inl (if i = a then 0 else 1)
  | .inr j => .inr j

theorem owner_metric (a : Fin n) (s t : Terminal n m)
    (ne : ownerTag a s ≠ ownerTag a t) : dist (ownerTag a s) (ownerTag a t) = dist s t := by
  cases s with
  | inr i => cases t <;> rfl
  | inl i =>
    cases t with
    | inr j => rfl
    | inl j =>
      have ij : i ≠ j := by rintro rfl; exact ne rfl
      by_cases hi : i = a <;> by_cases hj : j = a <;>
        simp_all [ownerTag,dist]

/-- If saturation has a real witness and its red paths all use the dominant
root, integral solvability of the two-root metric yields saturation by an
integer stock on the original network, with every original arm restored. -/
theorem integral_saturation_of_owner_paths (two : EulerBound 2 m 1)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) (a : Fin n)
    (F : Stock G) (valid : Feasible G c F) (sat : SaturatedPairing G c F)
    (owner : ∀ x ∈ F, 0 < x.2 → ∀ i j : Fin n, x.1.src = .inl i → x.1.dst = .inl j →
      x.1.src = .inl a ∨ x.1.dst = .inl a) :
    ∃ H : Stock G, Feasible G c H ∧ SaturatedPairing G c H ∧ OnGrid 1 H := by
  let tag : Terminal n m → Terminal 2 m := ownerTag a
  have good (x : Route G × ℝ) (hx : x ∈ F) (pos : 0 < x.2) :
      tag x.1.src ≠ tag x.1.dst ∧ dist (tag x.1.src) (tag x.1.dst) = dist x.1.src x.1.dst := by
    suffices h : tag x.1.src ≠ tag x.1.dst from ⟨h,owner_metric a _ _ h⟩
    have different := x.1.distinct
    cases hs : x.1.src with
    | inr i => cases ht : x.1.dst <;> simp_all [tag,ownerTag]
    | inl i =>
      cases ht : x.1.dst with
      | inr j => simp [tag,ownerTag]
      | inl j =>
        have h := owner x hx pos i j hs ht
        have ij : i ≠ j := by
          rintro rfl
          exact different (hs.trans ht.symm)
        simp only [hs,ht,Sum.inl.injEq] at h
        rcases h with rfl | rfl
        · simp [tag,ownerTag,Ne.symm ij]
        · simp [tag,ownerTag,ij]
  obtain ⟨R,nn,bud,eq⟩ := project_stock tag F valid.1 good
  obtain ⟨U,⟨uvalid,best⟩,ugrid⟩ := two (network G tag) c (innerEuler G tag c even)
  obtain ⟨H,transport⟩ := lift_stock tag (owner_metric a) U
  obtain ⟨hpos,loads,score,grid⟩ := transport uvalid.1
  have hvalid : Feasible G c H := ⟨hpos,fun e => (loads e).le.trans (uvalid.2 e)⟩
  refine ⟨H,hvalid,(ceiling_iff_saturated hvalid).mp ?_,grid 1 ugrid⟩
  apply le_antisymm (value_le_ceiling hvalid)
  rw [← (ceiling_iff_saturated valid).mpr sat,← eq,score]
  exact best R ⟨nn,fun e => (bud e).trans (valid.2 e)⟩

/-- One tight dominance equation suffices to round the whole neutral
island. Each capacity and each individual path refers to its original graph. -/
theorem integral_saturation_of_dominant_red (two : EulerBound 2 m 1)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) (a : Fin n)
    (balance : 2 * degree G c (G.terminal (.inl a)) =
      ∑ i : Fin n, degree G c (G.terminal (.inl i)))
    (F : Stock G) (valid : Feasible G c F) (sat : SaturatedPairing G c F) :
    ∃ H : Stock G, Feasible G c H ∧ SaturatedPairing G c H ∧ OnGrid 1 H := by
  apply integral_saturation_of_owner_paths two c even a F valid sat
  intro x hx pos i j hs ht
  exact dominant_red_incident valid sat a balance x hx pos hs ht

end Multiflow.DoubleClique.Pooling
