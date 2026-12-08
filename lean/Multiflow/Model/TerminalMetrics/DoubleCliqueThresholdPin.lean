import Multiflow.Model.TerminalMetrics.DoubleCliqueThresholdEdge
import Multiflow.Model.Duality.DoubleCliqueFreeDuality

/-! A single positive threshold rounds all vertices of a finite network.
The two breakpoints of each point suffice for every incident edge. -/
namespace Multiflow.DoubleClique.Threshold
open Island
noncomputable section
variable {n m : ℕ}

theorem Point.round_left (p : Point n m) (hx : p.x=1) (hy : p.y=0) {θ : ℝ} (h : θ≤1) :
    p.round θ = .left p.i := by simp [Point.round,hx,hy,h]

theorem Point.round_right (p : Point n m) (hx : p.x=0) (hy : p.y=1) {θ : ℝ}
    (pos : 0<θ) (h : θ≤1) : p.round θ = .right p.j := by
  have above : ¬ θ ≤ -1 := by linarith
  simp [Point.round,hx,hy,above,h]

def breaks {V : Type*} [Fintype V] (P : V → Point n m) : Finset ℝ :=
  insert 1 (((Finset.univ.image (fun v => |(P v).x + (P v).y|)) ∪
    (Finset.univ.image (fun v => |(P v).x - (P v).y|))).filter (0 < ·))

theorem breaks_bounds {V : Type*} [Fintype V] (P : V → Point n m) (θ : ℝ)
    (h : θ ∈ breaks P) : 0 < θ ∧ θ ≤ 1 := by
  classical
  rcases Finset.mem_insert.mp h with rfl | mem
  · norm_num
  obtain ⟨hm,pos⟩ := Finset.mem_filter.mp mem
  refine ⟨pos,?_⟩
  rcases Finset.mem_union.mp hm with a|a <;> obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp a
  · rw [abs_of_nonneg (add_nonneg (P v).hx (P v).hy)]
    exact (P v).hxy
  · rw [abs_le]
    constructor <;> linarith only [(P v).hx,(P v).hy,(P v).hxy]

theorem breaks_hit {V : Type*} [Fintype V] (P : V → Point n m) (v : V) :
    (|(P v).x + (P v).y| = 0 ∨ |(P v).x + (P v).y| ∈ breaks P) ∧
    (|(P v).x - (P v).y| = 0 ∨ |(P v).x - (P v).y| ∈ breaks P) := by
  classical
  constructor
  · rcases (abs_nonneg ((P v).x + (P v).y)).eq_or_lt with h|h
    · exact Or.inl h.symm
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),h⟩))
  · rcases (abs_nonneg ((P v).x - (P v).y)).eq_or_lt with h|h
    · exact Or.inl h.symm
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),h⟩))

private theorem least_le_average {α : Type*} [Fintype α] [Nonempty α]
    (w cost : α → ℝ) (nonneg : ∀ u, 0≤w u) (total : ∑ u, w u = 1) :
    ∃ u, cost u ≤ ∑ u, w u * cost u := by
  classical
  obtain ⟨u,_,least⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  refine ⟨u,?_⟩
  calc
    cost u = (∑ v, w v) * cost u := by rw [total,one_mul]
    _ = ∑ v, w v * cost u := Finset.sum_mul ..
    _ ≤ ∑ v, w v * cost v := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (least v (Finset.mem_univ v)) (nonneg v)

private theorem edge_average {grid : Finset ℝ} (G : Network n m) (P : Fin G.nV → Point n m)
    (C : Fin G.nE → ℝ) (w : ↥grid → ℝ)
    (edge : ∀ e, (∑ h : ↥grid, w h *
      (siteDist ((P (G.edge e).1).round h.val) ((P (G.edge e).2).round h.val) : ℝ)) =
      2 * (P (G.edge e).1).gap (P (G.edge e).2)) :
    (∑ h : ↥grid, w h * ∑ e, lengthOf (G:=G) (fun v => (P v).round h.val) e * C e) =
      ∑ e, (P (G.edge e).1).gap (P (G.edge e).2) * C e := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  calc
    _ = ∑ h : ↥grid, (w h * (siteDist ((P (G.edge e).1).round h.val)
        ((P (G.edge e).2).round h.val) : ℝ)) * (C e / 2) :=
      Finset.sum_congr rfl fun h _ => by unfold lengthOf; ring
    _ = _ := by rw [← Finset.sum_mul,edge]; ring

/-- One positive threshold pins every terminal and rounds all edge costs
simultaneously within the given real length budget. -/
theorem exists_pinned_break_of_gap (G : Network n m) (P : Fin G.nV → Point n m)
    (C l : Fin G.nE → ℝ) (nn : ∀ e, 0≤C e)
    (short : ∀ e, (P (G.edge e).1).gap (P (G.edge e).2) ≤ l e)
    (pins : ∀ t θ, 0<θ → θ≤1 → (P (G.terminal t)).round θ=natural t) :
    ∃ θ ∈ breaks P, 0<θ ∧ θ≤1 ∧ ∃ f : Pinned G, (∀ v, f.val v=(P v).round θ) ∧
      (∑ e, lengthOf (G:=G) f.val e * C e) ≤ ∑ e, l e * C e := by
  classical
  have one : (1:ℝ) ∈ breaks P := Finset.mem_insert_self ..
  obtain ⟨L⟩ := Law.exists_of_grid one (breaks_bounds P)
  letI : Nonempty ↥(breaks P) := ⟨⟨1,one⟩⟩
  let cost (h : ↥(breaks P)) := ∑ e, lengthOf (G:=G) (fun v => (P v).round h.val) e * C e
  obtain ⟨h,cheap⟩ := least_le_average L.weight cost L.nonneg L.total
  obtain ⟨pos,hi⟩ := breaks_bounds P h.val h.property
  refine ⟨h.val,h.property,pos,hi,⟨fun v => (P v).round h.val,fun t => pins t h.val pos hi⟩,fun _ => rfl,?_⟩
  apply (cheap.trans_eq (edge_average G P C L.weight ?_)).trans
    (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (short e) (nn e))
  intro e
  obtain ⟨pu,pv⟩ := breaks_hit P (G.edge e).1
  obtain ⟨qu,qv⟩ := breaks_hit P (G.edge e).2
  exact L.edge _ _ pu pv qu qv

/-- One positive threshold pins every terminal and rounds all edge costs
simultaneously within the given real length budget. -/
theorem exists_pinned_of_gap (G : Network n m) (P : Fin G.nV → Point n m)
    (C l : Fin G.nE → ℝ) (nn : ∀ e, 0≤C e)
    (short : ∀ e, (P (G.edge e).1).gap (P (G.edge e).2) ≤ l e)
    (pins : ∀ t θ, 0<θ → θ≤1 → (P (G.terminal t)).round θ=natural t) :
    ∃ θ : ℝ, 0<θ ∧ θ≤1 ∧ ∃ f : Pinned G, (∀ v, f.val v=(P v).round θ) ∧
      (∑ e, lengthOf (G:=G) f.val e * C e) ≤ ∑ e, l e * C e := by
  obtain ⟨θ, _, h⟩ := exists_pinned_break_of_gap G P C l nn short pins
  exact ⟨θ, h⟩

end
end Multiflow.DoubleClique.Threshold
