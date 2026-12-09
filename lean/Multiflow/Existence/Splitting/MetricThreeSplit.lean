import Multiflow.Existence.Splitting.MetricThreeSplitAggregate
import Multiflow.Existence.Splitting.MetricThreeSplitGraph

/-! The diameter-one three-split bound (paper, Lemma 7.3). The objective
in each of the four networks is optimized over its own feasible physical
terminal-to-terminal path stocks with arbitrary real weights. -/
namespace Multiflow.MetricThreeSplit
open DoubleClique DoubleClique.HiraiPaths DoubleClique.Island
open CenterSplit (Ports)
noncomputable section
variable {n m : ℕ} {G : Network n m}

/-- Supremum over all feasible physical path stocks. The next theorem
exhibits a stock attaining it and an equal-cost feasible dual. -/
def optimum (R : Reward (Terminal n m)) (G : Network n m) (C : Fin G.nE → ℝ) :=
  sSup {v : ℝ | ∃ F : Paths G, Feasible C F ∧ reward R.pay F = v}

theorem optimum_attained (R : Reward (Terminal n m)) (C : Fin G.nE → ℝ)
    (nn : ∀ e, 0 ≤ C e) :
    ∃ (F : Paths G) (l : Fin G.nE → ℝ), Feasible C F ∧ PriceFeasible R.pay G l ∧
      reward R.pay F = optimum R G C ∧ optimum R G C = ∑ e, l e * C e := by
  obtain ⟨F,l,pos,cap,leg,_,cost,_,_⟩ :=
    flow_price R.pay 1 zero_le_one (fun p : Path G => R.bounded p.src p.dst) C nn
  have greatest : IsGreatest {v : ℝ | ∃ P : Paths G, Feasible C P ∧ reward R.pay P = v} (reward R.pay F) := by
    refine ⟨⟨F,⟨pos,cap⟩,rfl⟩,?_⟩
    rintro _ ⟨P,ok,rfl⟩
    exact (weak_duality P ok leg).trans_eq cost.symm
  have eq : optimum R G C = reward R.pay F := greatest.csSup_eq
  exact ⟨F,l,⟨pos,cap⟩,leg,eq.symm,eq.trans cost⟩

private theorem bill_reward (R : Reward (Terminal n m)) (F : Paths G) :
    bill F (fun p => R.pay p.src p.dst) = reward R.pay F := by
  simp only [bill,reward,mul_comm]

private theorem exterior_paid (R : Reward (Terminal n m)) (P : Ports G) (q : Quote P R)
    (C : Fin G.nE → ℝ) (F : Paths G) (ok : Feasible C F) :
    bill F (exterior P q.old) ≤ ∑ e, toll P q.old e * C e := by
  have eq (p : Path G) : exterior P q.old p = physicalLength (toll P q.old) p := by
    rw [length_eq]
    simp [exterior,List.map_map,Function.comp_def]
  simp only [eq,bill,bill_length]
  exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (ok.2 e) (by
    unfold toll
    split <;> first | exact le_rfl | exact q.pos _))

private theorem combine [Nonempty (Terminal n m)] (R : Reward (Terminal n m)) (P : Ports G)
    (all : ∀ e w, G.Joins e P.center w → e ∈ Set.range P.edge)
    (inner : ∀ t, G.terminal t ≠ P.center)
    (C : Fin G.nE → ℝ) (b : ℝ) (ports : ∀ i, C (P.edge i) ≤ b)
    (F : Paths G) (ok : Feasible C F) (f g h : Quote P R) :
    3 * reward R.pay F ≤ (∑ e, toll P f.old e * C e) +
      (∑ e, toll P g.old e * C e) + (∑ e, toll P h.old e * C e) +
      b * limit f.prices g.prices h.prices := by
  choose pick invoice using invoice_exists P R all inner
  have one (q : Quote P R) := bill_mono ok.1 (fun p => (invoice p).2 q)
  simp only [bill_add,bill_reward] at one
  have sl := credits_le P.edge F ok.1 b (fun i => (ok.2 _).trans (ports i)) pick (fun p => (invoice p).1)
    f.prices g.prices h.prices
  simp only [bill_add] at sl
  linarith only [one f,one g,one h,sl,exterior_paid R P f C F ok,exterior_paid R P g C F ok,exterior_paid R P h C F ok]

/-- For a nonterminal with four distinct arms of the same real capacity
`b`, the three pairings (01|23, 02|13, 03|12) together lose at most `2*b`
in optimal weighted multiflow value. Finite terminal metrics may be
arbitrary, including pseudometrics, provided their diameter is at most one. -/
theorem three_split_loss (R : Reward (Terminal n m)) (P : Ports G)
    (incident : ∀ e w, G.Joins e P.center w → e ∈ Set.range P.edge)
    (ordinary : ∀ t, G.terminal t ≠ P.center)
    (C : Fin G.nE → ℝ) (nonnegative : ∀ e, 0 ≤ C e)
    (b : ℝ) (equalArms : ∀ i, C (P.edge i) = b) :
    ∑ k : Fin 3, (optimum R G C - optimum R (child P k) (capacity P k C b)) ≤ 2*b := by
  have b0 : 0 ≤ b := (nonnegative (P.edge 0)).trans_eq (equalArms 0)
  obtain ⟨F,_,ok,_,original,_⟩ := optimum_attained R C nonnegative
  have children (k : Fin 3) :
      ∃ q : Quote P R, optimum R (child P k) (capacity P k C b) =
      (∑ e, toll P q.old e * C e) +
      (q.prices.link (chords k 0).1 (chords k 0).2 + q.prices.link (chords k 1).1 (chords k 1).2) * b := by
    obtain ⟨_,l,_,legal,_,cost⟩ := optimum_attained R _ (capacity_nonneg P k C b nonnegative b0)
    obtain ⟨q,old,links⟩ := quote_child P k R legal
    exact ⟨q,cost.trans (child_cost P k R C b q l old links)⟩
  choose q childCost using children
  by_cases has : Nonempty (Terminal n m)
  · letI := has
    have paid := combine R P incident ordinary C b (fun i => (equalArms i).le) F ok (q 0) (q 1) (q 2)
    rw [original] at paid
    simp only [Fin.sum_univ_three,childCost,chords]
    unfold limit at paid
    linarith only [paid]
  · have empty {H : Network n m} (S : Paths H) : S = [] := by
      cases S with
      | nil => rfl
      | cons z zs => exact (has ⟨z.1.src⟩).elim
    have zero {H : Network n m} {K : Fin H.nE → ℝ} (K0 : ∀ e, 0 ≤ K e) : optimum R H K = 0 := by
      obtain ⟨S,_,_,_,attains,_⟩ := optimum_attained R K K0
      rw [←attains,empty S]
      rfl
    have childZero k := zero (capacity_nonneg P k C b nonnegative b0)
    simpa only [zero nonnegative,childZero,sub_self,Finset.sum_const_zero] using
      (show (0:ℝ) ≤ 2*b from mul_nonneg (by norm_num) b0)

end
end Multiflow.MetricThreeSplit
