import Multiflow.Model.Duality.DoubleCliquePrice
import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
import Multiflow.Existence.Reassembly.DoubleCliqueSewing

/-! Turn physical terminal walks on a common grid into an optimal path stock.
Edge budgets count occurrences before loop erasure, including repeated
visits and the identities of parallel supply edges. -/
namespace Multiflow.DoubleClique.Sewing

variable {n m : ℕ} {G : Network n m}

structure TerminalWalk (G : Network n m) where
  src : Terminal n m
  dst : Terminal n m
  distinct : src ≠ dst
  steps : List (Fin G.nE × Fin G.nV)
  walk : G.WalksTo (G.terminal src) steps (G.terminal dst)
  proper : ∀ v ∈ (steps.map Prod.snd).dropLast, ∀ a, v ≠ G.terminal a

def occurrences (w : TerminalWalk G) (e : Fin G.nE) : ℕ :=
  (w.steps.map Prod.fst).count e

/-- The sum of endpoint rewards equals the dual cost on the scaled
capacities. Zero-price edges may be left unsaturated. -/
private theorem priced_total {d k : ℕ} (w : Fin d → TerminalWalk G)
    (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (tight : ∀ i, (dist (w i).src (w i).dst : ℝ) =
      ∑ e, (occurrences (w i) e : ℝ) * l e)
    (full : ∀ e, 0 < l e → ∑ i, occurrences (w i) e = k * c e) :
    (∑ i, (dist (w i).src (w i).dst : ℝ)) = (k : ℝ) * dualCost G c l := by
  simp_rw [tight]
  rw [Finset.sum_comm, dualCost, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_mul]
  rcases (adm.1 e).eq_or_lt with h | h
  · simp [← h]
  · have he : (∑ i, (occurrences (w i) e : ℝ)) = (k : ℝ) * (c e : ℝ) := by
      exact_mod_cast full e h
    rw [he]
    ring

private theorem of_routes {d k : ℕ} (hk : 0 < k) (c : Fin G.nE → ℕ)
    (w : Fin d → TerminalWalk G) (r : Fin d → Route G)
    (ends : ∀ i, (r i).src = (w i).src ∧ (r i).dst = (w i).dst)
    (uses : ∀ i e, (r i).uses e = true → e ∈ (w i).steps.map Prod.fst)
    (cap : ∀ e, ∑ i, occurrences (w i) e ≤ k * c e)
    (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (score : (∑ i, (dist (w i).src (w i).dst : ℝ)) = (k : ℝ) * dualCost G c l) :
    GridOpt G c k := by
  let F : Stock G := (List.finRange d).map (fun i => (r i, (1 : ℝ) / k))
  have pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have nn : ∀ a ∈ F, 0 ≤ a.2 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (one_div_pos.mpr pos).le
  have budget (e : Fin G.nE) : load F e ≤ (c e : ℝ) := by
    have term (i : Fin d) : (if (r i).uses e then (1 : ℝ) / k else 0) ≤
        (occurrences (w i) e : ℝ) / k := by
      by_cases he : (r i).uses e = true
      · rw [if_pos he]
        apply div_le_div_of_nonneg_right _ pos.le
        exact_mod_cast List.count_pos_iff.mpr (uses i e he)
      · simp [he, div_nonneg (Nat.cast_nonneg _) pos.le]
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
    simp only [div_eq_mul_inv, ← Finset.sum_mul] at bound
    change ((List.finRange d).map (fun i => (r i, (1 : ℝ)/k)) |>.map
      (fun a => if a.1.uses e then a.2 else 0)).sum ≤ _
    rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    apply bound.trans
    apply (div_le_iff₀ pos).mpr
    rw [mul_comm]
    exact_mod_cast cap e
  refine ⟨F, optimal_of_dual adm ⟨nn,budget⟩ ?_,?_⟩
  · unfold value F
    rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    change (∑ i, (dist (r i).src (r i).dst : ℝ) * (1 / k)) = _
    simp_rw [fun i => (ends i).1, fun i => (ends i).2]
    rw [← Finset.sum_mul, score]
    rw [mul_comm (k : ℝ), mul_assoc]
    simp [pos.ne']
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨1,by simp [pos.ne']⟩

/-- Cut-edge saturation and tight walks certify an original-graph optimum
on the same grid even if loop erasure discards some zero-price subwalks. -/
theorem gridOpt_of_walks {d k : ℕ} (hk : 0 < k) (c : Fin G.nE → ℕ)
    (w : Fin d → TerminalWalk G) (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (cap : ∀ e, ∑ i, occurrences (w i) e ≤ k * c e)
    (tight : ∀ i, (dist (w i).src (w i).dst : ℝ) =
      ∑ e, (occurrences (w i) e : ℝ) * l e)
    (full : ∀ e, 0 < l e → ∑ i, occurrences (w i) e = k * c e) :
    GridOpt G c k := by
  choose r hsrc hdst sub using fun i => route_of_walk (w i).distinct
    (w i).steps (w i).walk (w i).proper
  exact of_routes hk c w r (fun i => ⟨hsrc i,hdst i⟩)
    (fun i _ used => ((sub i).map Prod.fst).subset (List.contains_iff_mem.mp used))
    cap l adm (priced_total w c l adm tight full)

/-- A seam/neutral join packages its actual physical steps and terminal
labels for the stock theorem. Interior vertices must be ordinary. -/
def joinedWalk {I : Type} (S : MatchedBanks G I) {L : ℕ} {a b : I}
    (join : Middle S L a b) (ne : S.root a ≠ S.root b)
    (proper : ∀ v ∈ (((sew S join).1.steps).map Prod.snd).dropLast,
      ∀ t, v ≠ G.terminal t) : TerminalWalk G :=
  ⟨_, _, ne, _, (sew S join).1.validSteps, proper⟩

end Multiflow.DoubleClique.Sewing
