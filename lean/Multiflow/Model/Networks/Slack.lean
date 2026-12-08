import Multiflow.Model.Networks.Model
import Mathlib.Tactic.Linarith

/-! Simultaneous strict slack on an arbitrary selected set of edges. The
construction repeatedly mixes actual feasible path stocks on the same graph;
the resulting witness preserves the six prescribed quotas. -/
namespace Multiflow

namespace RealStock
variable {G : Instance}

def Valid (F : RealStock G) : Prop :=
  (∀ entry ∈ F, 0 ≤ entry.2) ∧
    (∀ k, F.amount k = (G.demand k : ℝ)) ∧ ∀ e, F.load e ≤ (G.capacity e : ℝ)

noncomputable def mid (F H : RealStock G) : RealStock G :=
  (F ++ H).map fun pw => (pw.1, pw.2 / 2)

private theorem real_sum_append (F H : RealStock G) (keep : Route G → Bool) :
    Stock.weightWhere (F ++ H) keep = Stock.weightWhere F keep + Stock.weightWhere H keep := by
  induction F with
  | nil => simp [Stock.weightWhere]
  | cons pw tail ih =>
    obtain ⟨p,w⟩ := pw
    simp [Stock.weightWhere, ih, add_assoc]

theorem sum_mid (F H : RealStock G) (keep : Route G → Bool) :
    Stock.weightWhere (mid F H) keep = (Stock.weightWhere F keep + Stock.weightWhere H keep) / 2 := by
  have halve (T : RealStock G) :
      Stock.weightWhere (T.map fun pw => (pw.1, pw.2 / 2)) keep = Stock.weightWhere T keep / 2 := by
    induction T with
    | nil => simp [Stock.weightWhere]
    | cons pw tail ih =>
      obtain ⟨p,w⟩ := pw
      simp only [List.map_cons, Stock.weightWhere, ih, add_div]
      by_cases h : keep p = true <;> simp [h]
  exact (halve (F ++ H)).trans (congrArg (· / 2) (real_sum_append F H keep))

theorem valid_mid {F H : RealStock G} (hf : Valid F) (hh : Valid H) : Valid (mid F H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro entry he
    obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp he
    apply div_nonneg _ (by norm_num)
    rcases List.mem_append.mp hmem with h | h
    · exact hf.1 _ h
    · exact hh.1 _ h
  · intro k
    change Stock.weightWhere (mid F H) _ = _
    rw [sum_mid]
    change (F.amount k + H.amount k) / 2 = _
    rw [hf.2.1, hh.2.1]
    linarith
  · intro e
    change Stock.weightWhere (mid F H) _ ≤ _
    rw [sum_mid]
    change (F.load e + H.load e) / 2 ≤ _
    linarith [hf.2.2 e, hh.2.2 e]

end RealStock

/-- Each ordinary edge may have a different slack witness. There is one stock
that is strictly slack on every listed edge simultaneously. -/
theorem simultaneous_slack (G : Instance) (edges : List (Fin G.nE))
    (feasible : G.FractionallyFeasible)
    (localSlack : ∀ e ∈ edges, ∃ F : RealStock G,
      F.Valid ∧ F.load e < (G.capacity e : ℝ)) :
    ∃ F : RealStock G, F.Valid ∧ ∀ e ∈ edges, F.load e < (G.capacity e : ℝ) := by
  induction edges with
  | nil =>
    obtain ⟨F, h⟩ := feasible
    exact ⟨F, h, fun _ he => by simp at he⟩
  | cons e rest ih =>
    obtain ⟨F, hf, hstrict⟩ := localSlack e (by simp)
    obtain ⟨H, hh, hall⟩ := ih (fun i hi => localSlack i (List.mem_cons_of_mem _ hi))
    refine ⟨RealStock.mid F H, RealStock.valid_mid hf hh, ?_⟩
    intro i hi
    change Stock.weightWhere (RealStock.mid F H) _ < _
    rw [RealStock.sum_mid]
    change (F.load i + H.load i) / 2 < _
    rcases List.mem_cons.mp hi with rfl | h
    · linarith [hh.2.2 i]
    · linarith [hf.2.2 i, hall i h]

end Multiflow
