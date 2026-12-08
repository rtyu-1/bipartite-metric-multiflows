import Multiflow.Existence.Reassembly.DoubleCliqueSewnStock
import Multiflow.Existence.Reassembly.DoubleCliqueSewingCounts

/-! Optimality from the edge budgets of individual matched pieces. -/
namespace Multiflow.DoubleClique.Sewing

variable {n m : ℕ} {G : Network n m}

theorem price_indicator {u v} (p : Walk G u v) (e : Fin G.nE) :
    p.price (fun f => if f = e then 1 else 0) = (p.steps.map Prod.fst).count e := by
  induction p with
  | nil => simp [Walk.price, Walk.steps]
  | cons f _ _ ih =>
    by_cases he : f = e
    · subst f
      simp [Walk.price, Walk.steps, List.count_cons, ih, Nat.add_comm]
    · simp [Walk.price, Walk.steps, List.count_cons, ih, he, Ne.symm he]

theorem price_by_edges {u v} (p : Walk G u v) (l : Fin G.nE → ℕ) :
    p.price l = ∑ e, (p.steps.map Prod.fst).count e * l e := by
  induction p with
  | nil => simp [Walk.price, Walk.steps]
  | cons f _ q ih =>
    change l f + q.price l = ∑ e, (f :: q.steps.map Prod.fst).count e * l e
    have count (e : Fin G.nE) : (f :: q.steps.map Prod.fst).count e =
        (if e = f then 1 else 0) + (q.steps.map Prod.fst).count e := by
      by_cases he : e = f
      · subst e
        simp [List.count_cons, Nat.add_comm]
      · simp [List.count_cons, he, Ne.symm he]
    simp_rw [count, Nat.add_mul]
    rw [Finset.sum_add_distrib, ih]
    simp [ite_mul]

/-- Count traversals of an original edge on the terminal and sleeve fragments
and middle joins before sewing. -/
def localEdgeCount {I : Type} [Fintype I] {d : ℕ} (S : MatchedBanks G I)
    {left right : Fin d → I} {L : Fin d → ℕ}
    (join : ∀ j, Middle S (L j) (left j) (right j)) (e : Fin G.nE) : ℕ :=
  (∑ i, S.fragmentPrice (fun f => if f = e then 1 else 0) i) +
    ∑ j, (join j).price S (fun f => if f = e then 1 else 0)

/-- Seam and neutral joins at length `N * dist` give an optimal stock on
the original grid when the physical fragments fit each scaled capacity and
exhaust the positive-price capacities. -/
theorem gridOpt_of_matchedBanks {I : Type} [Fintype I] [DecidableEq I] {d k N : ℕ}
    (hk : 0 < k) (hN : 0 < N) (c : Fin G.nE → ℕ) (S : MatchedBanks G I)
    (left right : Fin d → I)
    (join : ∀ j, Middle S (N * dist (S.root (left j)) (S.root (right j))) (left j) (right j))
    (partition : UnitPartition S left right)
    (ne : ∀ j, S.root (left j) ≠ S.root (right j))
    (proper : ∀ j v, v ∈ (((sew S (join j)).1.steps).map Prod.snd).dropLast →
      ∀ t, v ≠ G.terminal t)
    (adm : Admissible G (fun e => (S.length e : ℝ) / N))
    (cap : ∀ e, localEdgeCount S join e ≤ k * c e)
    (full : ∀ e, 0 < S.length e → localEdgeCount S join e = k * c e) :
    GridOpt G c k := by
  let w (j : Fin d) := joinedWalk S (join j) (ne j) (proper j)
  have counted (e) : ∑ j, occurrences (w j) e = localEdgeCount S join e := by
    have h := sewn_family_price S left right _ join partition (fun f => if f = e then 1 else 0)
    simpa only [w, occurrences, joinedWalk, localEdgeCount, price_indicator] using h
  apply gridOpt_of_walks hk c w _ adm (fun e => (counted e).le.trans (cap e))
  · intro j
    have len : (∑ e, occurrences (w j) e * S.length e) =
        N * dist (w j).src (w j).dst :=
      (price_by_edges (sew S (join j)).val S.length).symm.trans (sew S (join j)).property
    have realLen : (∑ e, (occurrences (w j) e : ℝ) * (S.length e : ℝ)) =
        (N : ℝ) * (dist (w j).src (w j).dst : ℝ) := by exact_mod_cast len
    simp_rw [div_eq_mul_inv, ← mul_assoc]
    rw [← Finset.sum_mul, realLen, mul_comm (N : ℝ), mul_assoc]
    simp [(Nat.cast_pos (α := ℝ)).mpr hN |>.ne']
  · intro e he
    rw [counted]
    apply full
    by_contra! hz
    have hzero : S.length e = 0 := by omega
    simp [hzero] at he

end Multiflow.DoubleClique.Sewing
