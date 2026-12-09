import Multiflow.Existence.Splitting.DoubleCliqueFourValent
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedPacking

/-! Four-valent normalization for the unweighted two-clique problem.
A path may run through terminals. Erasing cycles after routing it through
the switches keeps its original two endpoints and its full weight. -/
namespace Multiflow.DoubleClique.SameColourPacking
open FourValent
open Multiflow.DegreeFour (Reach)
open private FourValent.through FourValent.joins_ends from Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring

variable {n m : ℕ} {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ}

private theorem reach_up (D : Wiring G H c d) (p : Path G) :
    Reach H.edge (fun f => ∃ e, D.owner f = some e ∧ p.uses e)
      (H.terminal p.src) (H.terminal p.dst) := by
  obtain ⟨s,t,ne,_,xs,walk,_⟩ := p
  cases xs with
  | nil => exact (ne (G.terminal_injective walk)).elim
  | cons z xs =>
    obtain ⟨e,v⟩ := z
    obtain ⟨step,rest⟩ := walk
    obtain ⟨b,_,hb,hc,rfl⟩ := FourValent.joins_ends step
    have crossing : Reach H.edge (fun f => D.owner f = some e)
        (D.anchor e b) (D.anchor e (!b)) := by
      cases b
      · exact D.across e
      · exact (D.across e).symm
    refine ((D.start s e b hb.symm).mono ?_).trans
      ((crossing.mono ?_).trans ((FourValent.through D t rfl e (!b) hc rest).mono ?_))
    · intro f h; exact ⟨e,h,List.contains_iff_mem.mpr List.mem_cons_self⟩
    · intro f h; exact ⟨e,h,List.contains_iff_mem.mpr List.mem_cons_self⟩
    · rintro f ⟨j,hj,hm⟩; exact ⟨j,hj,List.contains_iff_mem.mpr hm⟩

private theorem move_path (own : Fin H.nE → Option (Fin G.nE)) (p : Path G)
    (r : Reach H.edge (fun f => ∃ e, own f = some e ∧ p.uses e)
      (H.terminal p.src) (H.terminal p.dst)) :
    ∃ q : Path H, ∀ f, q.uses f → ∃ e, own f = some e ∧ p.uses e := by
  obtain ⟨xs,walk,edges⟩ := to_walk r
  obtain ⟨ys,hy,simple,sub⟩ := Sewing.erase_walk xs walk
  refine ⟨⟨p.src,p.dst,p.distinct,p.same,ys,hy,simple⟩,fun f hf => ?_⟩
  exact edges f ((sub.map Prod.fst).subset (List.contains_iff_mem.mp hf))

private theorem move (own : Fin H.nE → Option (Fin G.nE))
    (budget : ∀ f e, own f = some e → c e ≤ d f)
    (access : ∀ p : Path G, Reach H.edge (fun f => ∃ e, own f = some e ∧ p.uses e)
      (H.terminal p.src) (H.terminal p.dst)) (F : Packing G) (valid : Valid c F) :
    ∃ J : Packing H, Valid d J ∧ mass J = mass F ∧ ∀ k, Grid k F → Grid k J := by
  classical
  choose route uses using fun p => move_path own p (access p)
  let lift (P : Packing G) : Packing H := P.map fun z => (route z.1,z.2)
  have bound (P : Packing G) (nn : ∀ z ∈ P, 0 ≤ z.2) (f : Fin H.nE) :
      edgeLoad (lift P) f ≤ (own f).elim 0 (edgeLoad P) := by
    induction P with
    | nil => cases own f <;> simp [lift,edgeLoad]
    | cons z P ih =>
      have tail := ih (fun b hb => nn b (List.mem_cons_of_mem _ hb))
      have positive := nn z List.mem_cons_self
      change (if (route z.1).uses f then z.2 else 0) + edgeLoad (lift P) f ≤ _
      cases h : own f with
      | none =>
        have unused : ¬ (route z.1).uses f := by
          intro hf; obtain ⟨_,bad,_⟩ := uses z.1 f hf; simp [h] at bad
        simpa [unused,h] using tail
      | some e =>
        simp only [h,Option.elim] at tail ⊢
        change _ ≤ (if z.1.uses e then z.2 else 0) + edgeLoad P e
        apply add_le_add _ tail
        by_cases hf : (route z.1).uses f
        · obtain ⟨j,hj,used⟩ := uses z.1 f hf
          rw [h] at hj
          cases Option.some.inj hj
          simp [hf,used]
        · simp [hf]; split <;> simp_all
  refine ⟨lift F, ⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact valid.1 b hb
  · intro f
    apply (bound F valid.1 f).trans
    cases h : own f with
    | none => exact Nat.cast_nonneg _
    | some e => exact (valid.2 e).trans (by exact_mod_cast budget f e h)
  · simp [lift,mass,List.map_map,Function.comp_def]
  · intro k hg z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact hg b hb

/-- A grid optimum on the wired graph projects to a grid optimum of the
original graph, even when its paths use other terminals internally. -/
theorem gridMaximum_of_wiring (D : Wiring G H c d) {k : ℕ} (h : GridMaximum H d k) :
    GridMaximum G c k := by
  obtain ⟨J,vj,best,grid⟩ := h
  have down (p : Path H) : Reach G.edge (fun e => ∃ f, some (D.external e) = some f ∧ p.uses f)
      (G.terminal p.src) (G.terminal p.dst) := by
    rw [←D.pin p.src,←D.pin p.dst]
    exact (down_reach D p.walksTo).mono (fun e he => ⟨_,rfl,List.contains_iff_mem.mpr he⟩)
  have budget (e f) (hf : some (D.external e) = some f) : d f ≤ c e := by
    rw [←Option.some.inj hf,D.external_cap]
  obtain ⟨F,vf,eq,fg⟩ := move _ budget down J vj
  refine ⟨F,vf,?_,fg _ grid⟩
  intro P vp
  obtain ⟨Q,vq,qe,_⟩ := move D.owner D.owner_cap (reach_up D) P vp
  simpa only [eq,qe] using best Q vq

theorem normalize_unit (G : Network n m) (even : InnerEuler G (fun _ => 1)) :
    ∃ (H : Network n m) (d : Fin H.nE → ℕ), Island.UnitFour H d ∧
      ∀ k, GridMaximum H d k → GridMaximum G (fun _ => 1) k := by
  let S := FourValent.graph G even
  refine ⟨Pad.graph S,Pad.cap S,Pad.normal S (ordinary_degree_cases G even),?_⟩
  intro k h
  exact gridMaximum_of_wiring (wiring G even) (gridMaximum_of_wiring (Pad.wiring S) h)

end Multiflow.DoubleClique.SameColourPacking
