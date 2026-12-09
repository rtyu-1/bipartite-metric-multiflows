import Multiflow.Results.Unweighted.DoubleCliqueHiraiStarProjection
import Multiflow.Results.Unweighted.DoubleCliqueHiraiThresholdChamber
import Multiflow.Model.TerminalMetrics.DoubleCliqueThresholdPin

/-! A single finite threshold realizes an optimal first-complex dual for the
unweighted packing problem on the original supply graph. -/
namespace Multiflow.DoubleClique.HiraiStar

noncomputable section
open private Threshold.least_le_average from Multiflow.Model.TerminalMetrics.DoubleCliqueThresholdPin
variable {n m : ℕ}

def Point.round (p : Point n m) (θ : ℝ) : HiraiRegions.Node n m := (roundKind p.x p.y θ).node p.i p.j

private theorem diagonal_gap (p q : Point n m) :
    |p.x + p.y - reframeU p.i p.j q.i q.j (q.x + q.y) (q.x - q.y)| +
    |p.x - p.y - reframeV p.i p.j q.i q.j (q.x + q.y) (q.x - q.y)| = 2 * p.gap q := by
  have h (a b : ℝ) : |a+b| + |a-b| = 2*max |a| |b| := by
    simp only [abs,max_def]
    split_ifs <;> linarith
  by_cases i : p.i=q.i <;> by_cases j : p.j=q.j <;>
    simp only [reframeU,reframeV,Point.gap,Threshold.branchDist,i,j,↓reduceIte]
  · have g := h (p.x-q.x) (p.y-q.y)
    ring_nf at g ⊢
    exact g
  · have g := h (p.x-q.x) (p.y+q.y)
    rw [abs_of_nonneg (add_nonneg p.hy q.hy)] at g
    ring_nf at g ⊢
    exact g
  · have g := h (p.x+q.x) (p.y-q.y)
    rw [abs_of_nonneg (add_nonneg p.hx q.hx)] at g
    ring_nf at g ⊢
    exact g
  · have g := h (p.x+q.x) (p.y+q.y)
    rw [abs_of_nonneg (add_nonneg p.hx q.hx),abs_of_nonneg (add_nonneg p.hy q.hy)] at g
    ring_nf at g ⊢
    exact g

private def InGrid (S : Finset ℝ) (a : ℝ) : Prop :=
  |a| ≤ 2 ∧ (foldBreak a = 0 ∨ foldBreak a ∈ S)

private theorem InGrid.neg {S a} (h : InGrid S a) : InGrid S (-a) := by
  simpa only [InGrid,abs_neg,foldBreak] using h

private theorem round_edge {S : Finset ℝ} (L : Threshold.Law S) (p q : Point n m)
    (pu : InGrid S (p.x+p.y)) (pv : InGrid S (p.x-p.y))
    (qu : InGrid S (q.x+q.y)) (qv : InGrid S (q.x-q.y)) :
    (∑ t : ↥S, L.weight t * ((HiraiRegions.graph n m).dist (p.round t.val) (q.round t.val) : ℝ)) ≤
      2 * p.gap q := by
  let u := reframeU p.i p.j q.i q.j (q.x+q.y) (q.x-q.y)
  let v := reframeV p.i p.j q.i q.j (q.x+q.y) (q.x-q.y)
  have hu : InGrid S u := by
    unfold u reframeU
    split <;> split <;> first | exact qu | exact qv | exact qu.neg | exact qv.neg
  have hv : InGrid S v := by
    unfold v reframeV
    split <;> split <;> first | exact qu | exact qv | exact qu.neg | exact qv.neg
  have step (t : ↥S) : ((HiraiRegions.graph n m).dist (p.round t.val) (q.round t.val) : ℝ) ≤
      |stair (p.x+p.y) t.val-stair u t.val| + |stair (p.x-p.y) t.val-stair v t.val| := by
    have h := distance_le p.i p.j q.i q.j (roundKind p.x p.y t.val) (roundKind q.x q.y t.val)
    have pc := roundKind_coordinates p.hx p.hy p.x_le p.y_le (L.positive t)
    have qc := roundKind_coordinates q.hx q.hy q.x_le q.y_le (L.positive t)
    rw [pc.1,pc.2,qc.1,qc.2] at h
    by_cases i : p.i=q.i <;> by_cases j : p.j=q.j <;>
      simpa only [Point.round,u,v,reframeU,reframeV,i,j,↓reduceIte,stair_neg _ _ (L.positive t)] using h
  calc
    _ ≤ ∑ t : ↥S, L.weight t * (|stair (p.x+p.y) t.val-stair u t.val| +
        |stair (p.x-p.y) t.val-stair v t.val|) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (step t) (L.nonneg t)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      rw [abs_stair L _ _ pu.1 hu.1 pu.2 hu.2,abs_stair L _ _ pv.1 hv.1 pv.2 hv.2]
      exact diagonal_gap p q

private def breaks {V : Type*} [Fintype V] (p : V → Point n m) : Finset ℝ :=
  insert 1 (((Finset.univ.image (fun v => foldBreak ((p v).x+(p v).y))) ∪
    (Finset.univ.image (fun v => foldBreak ((p v).x-(p v).y)))).filter (fun z => 0<z ∧ z≤1))

private theorem breaks_bounds {V : Type*} [Fintype V] (p : V → Point n m) (z : ℝ)
    (mem : z ∈ breaks p) : 0<z ∧ z≤1 := by
  rcases Finset.mem_insert.mp mem with rfl | hm
  · norm_num
  · exact (Finset.mem_filter.mp hm).2

private theorem entries {V : Type*} [Fintype V] (p : V → Point n m) (v : V) :
    InGrid (breaks p) ((p v).x+(p v).y) ∧ InGrid (breaks p) ((p v).x-(p v).y) := by
  let S := (Finset.univ.image (fun v => foldBreak ((p v).x+(p v).y))) ∪
    (Finset.univ.image (fun v => foldBreak ((p v).x-(p v).y)))
  have enter (z : ℝ) (b : |z| ≤ 2) (mem : foldBreak z ∈ S) : InGrid (breaks p) z := by
    refine ⟨b,?_⟩
    have hb : 0 ≤ foldBreak z ∧ foldBreak z ≤ 1 := by
      unfold foldBreak
      split <;> constructor <;> linarith [abs_nonneg z]
    rcases hb.1.eq_or_lt with h|h
    · exact Or.inl h.symm
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem,h,hb.2⟩))
  have sum : |(p v).x+(p v).y| ≤ 2 :=
    abs_le.mpr ⟨by linarith [(p v).hx,(p v).hy],by linarith [(p v).x_le,(p v).y_le]⟩
  have dif : |(p v).x-(p v).y| ≤ 2 :=
    abs_le.mpr ⟨by linarith [(p v).hx,(p v).y_le],by linarith [(p v).x_le,(p v).hy]⟩
  exact ⟨enter _ sum (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))),
    enter _ dif (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))⟩

/-- The same positive threshold on all vertices gives a region-compatible
discrete potential at most four times the cost of the physical edge lengths. -/
theorem round_price (G : Network n m) (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ)
    (p : Fin G.nV → Point n m) (pins : Pinned G p)
    (short : ∀ e, (p (G.edge e).1).gap (p (G.edge e).2) ≤ 2*l e) :
    ∃ θ : ℝ, 0<θ ∧ θ≤1 ∧ (∀ s, HiraiRegions.region s ((p (G.terminal s)).round θ)) ∧
      dualCost G c (HiraiRegions.legLength G (fun v => (p v).round θ)) ≤ 4*dualCost G c l := by
  classical
  let S := breaks p
  have one : (1:ℝ) ∈ S := Finset.mem_insert_self ..
  obtain ⟨L⟩ := Threshold.Law.exists_of_grid one (breaks_bounds p)
  letI : Nonempty ↥S := ⟨⟨1,one⟩⟩
  let price (t : ↥S) := HiraiRegions.legLength G (fun v => (p v).round t.val)
  obtain ⟨t,cheap⟩ := Threshold.least_le_average L.weight (fun t => dualCost G c (price t)) L.nonneg L.total
  obtain ⟨pos,le⟩ := breaks_bounds p t.val t.property
  refine ⟨t.val,pos,le,?_,cheap.trans ?_⟩
  · rintro (a|b)
    · obtain ⟨i,x⟩ := pins.1 a
      unfold Point.round
      rw [x,i]
      exact round_left_region _ _ (p _).y_le pos le
    · obtain ⟨j,y⟩ := pins.2 b
      unfold Point.round
      rw [y,j]
      exact round_right_region _ _ (p _).x_le pos le
  · unfold dualCost
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have u := entries p (G.edge e).1
    have v := entries p (G.edge e).2
    have bound := round_edge L _ _ u.1 u.2 v.1 v.2
    have up : (∑ t : ↥S, L.weight t * price t e) ≤ 4*l e := by
      calc
        _ ≤ _ := bound
        _ ≤ 4*l e := by linarith only [short e]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right up (Nat.cast_nonneg (c e))

/-- An optimal unweighted packing and an optimal first-complex discrete
dual coexist on every original graph with both cliques nonempty.
Distances are measured in legs of physical length one quarter. -/
theorem first_complex_duality (hn : 0 < n) (hm : 0 < m) (G : Network n m) (c : Fin G.nE → ℕ) :
    ∃ (F : SameColourPacking.Packing G) (ρ : Fin G.nV → HiraiRegions.Node n m),
      SameColourPacking.Valid c F ∧ (∀ s, HiraiRegions.region s (ρ (G.terminal s))) ∧
      (∀ H : SameColourPacking.Packing G, SameColourPacking.Valid c H →
        SameColourPacking.mass H ≤ SameColourPacking.mass F) ∧
      4 * SameColourPacking.mass F = dualCost G c (HiraiRegions.legLength G ρ) := by
  obtain ⟨F,l,p,valid,_,eq,best,pins,short⟩ := optimal_projection hn hm G c
  obtain ⟨θ,_,_,pin,cost⟩ := round_price G c l p pins short
  let ρ (v : Fin G.nV) := (p v).round θ
  let leg := HiraiRegions.legLength G ρ
  have admissible : HiraiPaths.PriceFeasible HiraiPaths.commodity G (fun e => leg e / 4) := by
    refine ⟨fun e => div_nonneg (Nat.cast_nonneg _) (by norm_num),fun q => ?_⟩
    have h := HiraiRegions.price_path hn hm ρ pin q
    have scale : HiraiPaths.physicalLength (fun e => leg e/4) q =
        (∑ e, if q.uses e then leg e else 0)/4 := by
      unfold HiraiPaths.physicalLength
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp
    rw [scale]
    apply (le_div_iff₀ (by norm_num)).2
    simpa only [mul_comm] using h
  have lower := HiraiPaths.unweighted_price_bound F valid admissible
  have scaled : (∑ e, leg e/4*(c e : ℝ)) = dualCost G c leg / 4 := by
    rw [dualCost,Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [scaled] at lower
  refine ⟨F,ρ,valid,pin,best,le_antisymm ?_ (cost.trans_eq ?_)⟩
  · linarith
  · exact congrArg (4*·) eq.symm

end
end Multiflow.DoubleClique.HiraiStar
