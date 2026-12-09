import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCoverEstimate
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery

/-! The one-query support reduction of Lemma B.5. The solver returns only
a feasible rational point at ordinary additive-one accuracy. The common
rational threshold sweep derives both the minimum and the covering labels. -/
namespace Multiflow.DoubleClique.ConstantCover
open Island Island.EdgePriceQuery Island.BatchPriceQuery OptimizedPricing
open OptimizedPricing.SparseValue
variable {n m : ℕ} {G : Network n m}

private def grid (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) :=
  let points := p.points hn hm
  fun v : Fin G.nV => points[v]

private def labelAt (P : Fin G.nV → Threshold.RatPoint n m)
    (pins : ∀ t θ, 0<θ → θ≤1 → (P (G.terminal t)).real.round θ = natural t)
    (q : {t : ℚ // t ∈ 1 :: Threshold.candidates P}) : Pinned G :=
  ⟨fun v => (P v).round q, by
    intro t
    have bounds := Threshold.in_unit_interval P (List.mem_cons.mp q.2)
    dsimp only
    rw [← Threshold.RatPoint.round_cast]
    exact pins t q (by exact_mod_cast bounds.1) (by exact_mod_cast bounds.2)⟩

private abbrev atThreshold (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) :=
  labelAt (grid p hn hm) (p.points_spec hn hm).2

/-- Keep every rational common threshold with the smallest swept bill. -/
def sweep (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : List (Pinned G) :=
  let P := grid p hn hm
  let best := (Threshold.searchCounted G P c).cost
  ((1 :: Threshold.candidates P).attach.map (labelAt P (p.points_spec hn hm).2)).filter (fun f => bill c f == best)

theorem sweep_length (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (sweep p hn hm c).length ≤ 2 * G.nV + 1 := by
  apply (List.length_filter_le ..).trans
  simpa using Nat.add_le_add_right (Threshold.candidates_length (grid p hn hm)) 1

/-- Every returned label is optimal, the list is nonempty even with no
candidates, and it detects exactly the exposable candidate edges. -/
theorem sweep_correct (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE))
    (live : ∀ e ∈ U, 0 < c e) (a : Point G U) (ok : Feasible a) (gap : GapOne c a) :
    let fs := sweep (readPrices a.x ok.1) hn hm c
    fs ≠ [] ∧ (∀ f ∈ fs, f ∈ minimizers G c) ∧
      ∀ e ∈ U, (e ∈ support c U ↔ ∃ f ∈ fs, 0 < edgeLength f e) := by
  classical
  let p := readPrices a.x ok.1
  let P := grid p hn hm
  let f₀ := BoundedQuery.labels (G:=G) hn hm c
  have opt := BoundedQuery.labels_minimize (G:=G) hn hm c
  obtain ⟨b,bok,cost,reward⟩ := comparison_point hn c U opt
  have near := gap b bok
  simp only [objective,cost,reward] at near
  have upper : ∑ e, a.z e ≤ (U.card : ℚ) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => (ok.2 e).2.1)
  have huge : (U.card : ℚ) + 1 ≤ penalty U.card := by
    unfold penalty
    nlinarith [sq_nonneg (U.card : ℚ),pow_nonneg (Nat.cast_nonneg (α:=ℚ) U.card) 3,
      Nat.cast_nonneg (α:=ℚ) U.card]
  have small : rawCost c a.x < (bill c f₀ : ℚ) + 1 := by
    by_contra! h
    have prod := mul_le_mul_of_nonneg_left h (by unfold penalty; positivity : 0 ≤ penalty U.card)
    change 8 * (((support c U).card : ℚ) - penalty U.card * (bill c f₀ : ℚ)) < _ at near
    nlinarith only [near,prod,huge,upper,Nat.cast_nonneg (α:=ℚ) (support c U).card]
  have eqcost : 2 * ∑ e, (p.lengths e : ℝ) * c e = (rawCost c a.x : ℝ) := by
    simp only [rawCost,doubled,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by change 2 * ((SparseNewton.length G a.x e : ℝ) * _) = _ * (2 * _); ring
  have win := p.witness_minimizes hn hm c (fun f => by
    rw [eqcost]
    have hi := (minimum_iff c _).1 opt f
    have lt : rawCost c a.x < (bill c f : ℚ) + 1 := small.trans_le (by exact_mod_cast Nat.add_le_add_right hi 1)
    exact_mod_cast lt)
  let best := (Threshold.searchCounted G P c).cost
  have winBill : bill c (p.witness hn hm c) = bill c f₀ :=
    le_antisymm ((minimum_iff c _).1 win _) ((minimum_iff c _).1 opt _)
  have bestEq : best = bill c f₀ := by
    rw [← winBill]
    exact (Threshold.search_minimum G P c).2.1.trans (by
      simp only [Threshold.score,bill,edgeLength,SparseWitness.Prices.witness,Fin.getElem_fin,Vector.getElem_ofFn]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..)
  have mem (f : Pinned G) : f ∈ sweep p hn hm c ↔
      (∃ q, atThreshold p hn hm q = f) ∧ bill c f = bill c f₀ := by
    rw [← bestEq]
    simp only [sweep,List.mem_filter,List.mem_map,List.mem_attach,true_and,beq_iff_eq,best,P]
  have all (f : Pinned G) (hit : f ∈ sweep p hn hm c) : f ∈ minimizers G c := by
    apply (minimum_iff c f).2
    intro g
    rw [(mem f).1 hit |>.2]; exact (minimum_iff c _).1 opt _
  have base : p.witness hn hm c ∈ sweep p hn hm c := by
    refine (mem _).2 ⟨⟨⟨(Threshold.searchCounted G P c).θ,List.mem_cons.mpr
      (Threshold.search_minimum G P c).1⟩,?_⟩,winBill⟩
    apply Subtype.ext; funext v
    simp only [atThreshold,labelAt,SparseWitness.Prices.witness,Threshold.search,Fin.getElem_fin,Vector.getElem_ofFn]
    rfl
  refine ⟨fun h => by rw [h] at base; simp at base,all,?_⟩
  let R := fun v => (P v).real
  obtain ⟨L⟩ := Threshold.Law.exists_of_grid (grid:=Threshold.breaks R) (Finset.mem_insert_self ..)
    (Threshold.breaks_bounds R)
  let ρ (i : ↥(Threshold.breaks R)) : Pinned G := ⟨fun v => (R v).round i,fun t =>
    (p.points_spec hn hm).2 t i (Threshold.breaks_bounds R i i.2).1 (Threshold.breaks_bounds R i i.2).2⟩
  have dom (e : Fin G.nE) : ∑ i, L.weight i * (edgeLength (ρ i) e : ℝ) ≤ (doubled a.x e : ℝ) := by
    obtain ⟨pu,pv⟩ := Threshold.breaks_hit R (G.edge e).1
    obtain ⟨qu,qv⟩ := Threshold.breaks_hit R (G.edge e).2
    have E := L.edge _ _ pu pv qu qv
    change (∑ i, L.weight i * (siteDist ((R (G.edge e).1).round i) ((R (G.edge e).2).round i) : ℝ)) ≤ _
    rw [E]
    have sh := (p.points_spec hn hm).1 e
    change 2 * _ ≤ ((2 * p.lengths e : ℚ) : ℝ)
    push_cast; exact mul_le_mul_of_nonneg_left sh (by norm_num)
  have cover := threshold_cover c U live f₀ opt ρ L.weight L.nonneg L.total
    (fun e => (doubled a.x e : ℝ)) (fun e => (a.z e : ℝ)) dom
    (fun e => ⟨by dsimp only; exact_mod_cast (ok.2 e).2.1,by dsimp only; exact_mod_cast (ok.2 e).2.2⟩)
    (by dsimp only; unfold rawCost at near; exact_mod_cast near)
  intro e he
  constructor
  · intro hit
    obtain ⟨i,hi,pos⟩ := cover e hit
    obtain ⟨q,hq,member⟩ := Threshold.rational_break P i.2
    refine ⟨ρ i,(mem _).2 ⟨⟨⟨q,List.mem_cons.mpr member⟩,?_⟩,hi⟩,pos⟩
    apply Subtype.ext; funext v
    exact (Threshold.RatPoint.round_cast (P v) q).symm.trans (congrArg (P v).real.round hq)
  · rintro ⟨f,hf,pos⟩
    exact Finset.mem_filter.mpr ⟨he,by
      unfold cutLength
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨f,all f hf,pos⟩⟩

end Multiflow.DoubleClique.ConstantCover
