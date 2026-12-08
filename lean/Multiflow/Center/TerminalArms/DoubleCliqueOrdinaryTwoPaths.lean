import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineRounding
import Multiflow.Model.Duality.DoubleCliquePrice
import Multiflow.Model.Networks.Paths

/-! Two edge-disjoint paths with prescribed common endpoints in a
physical multigraph. Deletion of any one allowed edge certifies the
two-unit cut condition used by integral signed transshipment. -/
namespace Multiflow.DoubleClique.Island.TwoPaths
noncomputable section
open scoped Classical
open Finset Multiflow.ThreeTerminal
variable {n m : ℕ} {G : Network n m}

private theorem crosses (C : Finset (Fin G.nV)) {a b : Fin G.nV}
    (xs : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo a xs b) (sep : ¬(a ∈ C ↔ b ∈ C)) :
    ∃ e ∈ xs.map Prod.fst, ¬ ((G.edge e).1 ∈ C ↔ (G.edge e).2 ∈ C) := by
  induction xs generalizing a with
  | nil =>
    change a = b at walk
    exact (sep (walk ▸ Iff.rfl)).elim
  | cons z xs ih =>
    by_cases same : a ∈ C ↔ z.2 ∈ C
    · obtain ⟨e,he,cut⟩ := ih walk.2 (fun h => sep (same.trans h))
      exact ⟨e,List.mem_cons_of_mem _ he,cut⟩
    · refine ⟨z.1,List.mem_cons_self,?_⟩
      rcases walk.1 with h|h <;> rw [h]
      · exact same
      · exact fun eq => same eq.symm

private theorem physical {l r : Fin G.nE → Fin G.nV} {c : Fin G.nE → ℕ}
    (joins : ∀ e, G.Joins e (l e) (r e)) {a z es} (walk : Paths.Walk l r c a z es) :
    G.WalksTo a (es.map (fun e => (e,r e))) z := by
  induction walk with
  | nil => rfl
  | cons e _ _ ih => exact ⟨joins e,ih⟩

/-- Repeated target w is packed twice. Both paths only use allowed
physical records, and their edge lists are individually simple and
mutually disjoint. No simplicity of the underlying graph is required. -/
theorem of_no_bridge (G : Network n m) (allowed : Fin G.nE → Prop) [DecidablePred allowed]
    (u w : Fin G.nV)
    (connected : ∃ xs, G.WalksTo u xs w ∧ ∀ e ∈ xs.map Prod.fst, allowed e)
    (avoid : ∀ e, allowed e → ∃ xs, G.WalksTo u xs w ∧ ∀ f ∈ xs.map Prod.fst, allowed f ∧ f ≠ e) :
    ∃ xs ys, G.WalksTo u xs w ∧ G.WalksTo u ys w ∧
      (∀ e ∈ xs.map Prod.fst, allowed e) ∧ (∀ e ∈ ys.map Prod.fst, allowed e) ∧
      (∀ e ∈ xs.map Prod.fst, e ∉ ys.map Prod.fst) ∧ (xs.map Prod.fst).Nodup ∧ (ys.map Prod.fst).Nodup := by
  classical
  by_cases self : u = w
  · subst w
    exact ⟨[],[],rfl,rfl,by simp,by simp,by simp,by simp,by simp⟩
  let l (e : Fin G.nE) := (G.edge e).1
  let r (e : Fin G.nE) := (G.edge e).2
  let c (e : Fin G.nE) : ℕ := if allowed e then 1 else 0
  let b (z : Fin G.nV) : ℤ := (if u = z then 2 else 0) - (if w = z then 2 else 0)
  have total : ∑ z, b z = 0 := by simp [b,sum_sub_distrib]
  have cuts (C : Finset (Fin G.nV)) : |∑ z ∈ C, b z| ≤ weightedBoundary l r c C := by
    let E := univ.filter (fun e => allowed e ∧ ¬((G.edge e).1 ∈ C ↔ (G.edge e).2 ∈ C))
    have count : weightedBoundary l r c C = (E.card : ℤ) := by
      simp only [weightedBoundary,E,card_filter,Nat.cast_sum]
      apply sum_congr rfl
      intro e _
      by_cases ae : allowed e <;> by_cases eq : (G.edge e).1 ∈ C ↔ (G.edge e).2 ∈ C <;>
        simp [l,r,c,ae,eq]
    rw [count]
    have need : (∑ z ∈ C, b z) = (if u ∈ C then 2 else 0) - (if w ∈ C then 2 else 0) := by
      simp [b,sum_sub_distrib]
    rw [need]
    by_cases same : u ∈ C ↔ w ∈ C
    · by_cases inside : u ∈ C
      · simp [inside,same.mp inside]
      · have outside : w ∉ C := fun h => inside (same.mpr h)
        simp [inside,outside]
    obtain ⟨X,walk,ok⟩ := connected
    obtain ⟨e,he,xe⟩ := crosses C X walk same
    obtain ⟨Y,second,good⟩ := avoid e (ok e he)
    obtain ⟨f,hf,xf⟩ := crosses C Y second same
    have lower : 1 < E.card := one_lt_card.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,ok e he,xe⟩,
      f,mem_filter.mpr ⟨mem_univ _,(good f hf).1,xf⟩,(good f hf).2.symm⟩
    have two : (2:ℤ) ≤ E.card := by exact_mod_cast lower
    by_cases a : u ∈ C <;> by_cases z : w ∈ C <;> simp_all
  obtain ⟨j,budget,bal⟩ := LineFlow.signed_of_cuts l r c b total cuts
  let tail (e : Fin G.nE) := if 0 ≤ j e then l e else r e
  let head (e : Fin G.nE) := if 0 ≤ j e then r e else l e
  let flow (e : Fin G.nE) := (j e).natAbs
  have lim (e) : flow e ≤ c e := by
    exact_mod_cast (show ((flow e : ℕ):ℤ) ≤ c e by simpa [flow,Int.natCast_natAbs] using budget e)
  have balance (z) : divergence tail head (fun e => (flow e : ℤ)) z = Paths.net u [w,w] z := by
    have eq : divergence tail head (fun e => (flow e : ℤ)) z = divergence l r j z := by
      unfold divergence
      apply sum_congr rfl
      intro e _
      by_cases pos : 0 ≤ j e
      · simp [tail,head,flow,pos,Int.natCast_natAbs,abs_of_nonneg pos]
      · have neg := lt_of_not_ge pos
        by_cases a : l e = z <;> by_cases d : r e = z <;>
          simp [tail,head,flow,pos,Int.natCast_natAbs,abs_of_neg neg,a,d]
    rw [eq,bal]
    by_cases hz : w = z <;> simp [b,Paths.net,List.count_cons,hz,eq_comm]
  obtain ⟨R,rs,rb⟩ := (Paths.pack tail head u [w,w] flow (by simp [self]) balance).some
  obtain ⟨X,T,⟨wx,nx⟩,rs1,rfl⟩ := List.forall₂_cons_left_iff.mp rs
  obtain ⟨Y,T2,⟨wy,ny⟩,rs2,rfl⟩ := List.forall₂_cons_left_iff.mp rs1
  obtain rfl := List.forall₂_nil_left_iff.mp rs2
  have join (e) : G.Joins e (tail e) (head e) := by
    by_cases pos : 0 ≤ j e <;> simp [tail,head,l,r,pos,Network.Joins]
  let steps (P : List (Fin G.nE)) := P.map fun e => (e,head e)
  have fst (P : List (Fin G.nE)) : (steps P).map Prod.fst = P := by simp [steps,List.map_map,Function.comp_def]
  have snd (P : List (Fin G.nE)) : (steps P).map Prod.snd = P.map head := by simp [steps,List.map_map,Function.comp_def]
  have count (e) := (rb e).trans (lim e)
  refine ⟨steps X,steps Y,physical join wx,physical join wy,?_,?_,?_,?_,?_⟩
  · rw [fst]
    intro e he
    by_contra no
    have h := count e
    by_cases hm : e ∈ Y <;> simp [he,hm,c,no] at h
  · rw [fst]
    intro e he
    by_contra no
    have h := count e
    by_cases hm : e ∈ X <;> simp [he,hm,c,no] at h
  · rw [fst,fst]
    intro e a z
    have h := count e
    by_cases ok : allowed e <;> simp [a,z,c,ok] at h
  · exact edges_nodup _ (physical join wx) ((snd X).symm ▸ nx)
  · exact edges_nodup _ (physical join wy) ((snd Y).symm ▸ ny)

end
end Multiflow.DoubleClique.Island.TwoPaths
