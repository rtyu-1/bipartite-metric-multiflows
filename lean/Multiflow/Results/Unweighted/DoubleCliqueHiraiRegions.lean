import Multiflow.Results.Unweighted.DoubleCliqueHiraiTransfer

/-! Hirai's first complex for the disjoint union of two cliques.
The leg graph has an additional vertex for each maximal stable set.
The vertices of a terminal's region are its own point and the
anticlique tips of the hypotenuses incident to that point. -/
namespace Multiflow.DoubleClique.HiraiRegions
open HiraiPaths
open private HiraiGeometry.height HiraiGeometry.height_step from Multiflow.Results.Unweighted.DoubleCliqueHiraiGeometry
variable {n m : ℕ}

inductive Node (n m : ℕ) where
  | core (u : HiraiGeometry.Node n m)
  | tip (a : Fin n) (b : Fin m)
  deriving DecidableEq

private def adjacent : Node n m → Node n m → Prop
  | .core u, .core v => (HiraiGeometry.graph n m).Adj u v
  | .core u, .tip a b | .tip a b, .core u => u = .mid a b
  | .tip _ _, .tip _ _ => False

def graph (n m : ℕ) : SimpleGraph (Node n m) where
  Adj := adjacent
  symm := by
    intro u v h
    cases u <;> cases v
    · exact (HiraiGeometry.graph n m).symm h
    all_goals exact h
  loopless := by
    intro u
    cases u
    · exact (HiraiGeometry.graph n m).loopless _
    · exact id

def region (s : Terminal n m) : Node n m → Prop
  | .core (.terminal t) => t = s
  | .tip a b => s = .inl a ∨ s = .inr b
  | _ => False

private def height (s : Terminal n m) : Node n m → ℕ
  | .core u => HiraiGeometry.height s u
  | .tip a b => if s = .inl a ∨ s = .inr b then 0 else 4

private theorem height_step (s : Terminal n m) {u v : Node n m} (h : (graph n m).Adj u v) :
    height s v ≤ height s u + 1 := by
  cases u with
  | core u =>
    cases v with
    | core v => exact HiraiGeometry.height_step s h
    | tip a b =>
      change u = .mid a b at h
      subst u
      simp only [height,HiraiGeometry.height]
      split <;> decide
  | tip a b =>
    cases v with
    | core u =>
      change u = .mid a b at h
      subst u
      simp only [height,HiraiGeometry.height]
      split <;> decide
    | tip c d => exact False.elim h

private theorem height_walk (s : Terminal n m) {u v : Node n m} (w : (graph n m).Walk u v) :
    height s v ≤ height s u + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have step := height_step s h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem height_zero (s : Terminal n m) {u : Node n m} (h : region s u) :
    height s u = 0 := by
  cases u with
  | core u =>
    cases u with
    | terminal t =>
      change t = s at h
      subst t
      cases s <;> simp [height,HiraiGeometry.height,dist]
    | mid a b => exact False.elim h
    | center => exact False.elim h
  | tip a b => exact if_pos h

private theorem height_region (s t : Terminal n m) {u : Node n m} (h : region t u) :
    4 * commodity s t ≤ height s u := by
  cases u with
  | core u =>
    cases u with
    | terminal z =>
      change z = t at h
      subst z
      cases s <;> cases t <;> simp [commodity,height,HiraiGeometry.height,dist]
    | mid a b => exact False.elim h
    | center => exact False.elim h
  | tip a b =>
    rcases h with rfl | rfl <;> cases s <;>
      simp [commodity,height,dist]

theorem walk_lower {s t : Terminal n m} {u v : Node n m} (hu : region s u) (hv : region t v)
    (w : (graph n m).Walk u v) : 4 * commodity s t ≤ w.length := by
  simpa [height_zero s hu] using (height_region s t hv).trans (height_walk s w)

private def inclusion : HiraiGeometry.graph n m →g graph n m :=
  ⟨Node.core, fun h => h⟩

/-- The two regions intersect for a cross pair.  In the same clique the
terminal vertices themselves realize the shortest walk. -/
theorem exists_shortest (hn : 0 < n) (hm : 0 < m) (s t : Terminal n m) :
    ∃ u v, region s u ∧ region t v ∧ ∃ w : (graph n m).Walk u v, w.length = 4 * commodity s t := by
  by_cases same : dist s t = 2
  · obtain ⟨w,hw⟩ := HiraiGeometry.exists_terminal_walk hn hm s t
    exact ⟨.core (.terminal s),.core (.terminal t),rfl,rfl,w.map inclusion,by simp [hw,same,commodity]⟩
  cases s with
  | inl a =>
    cases t with
    | inl c =>
      have eq : a = c := by simpa [dist] using same
      subst c
      exact ⟨.core (.terminal (.inl a)),.core (.terminal (.inl a)),rfl,rfl,.nil,by simp [commodity,dist]⟩
    | inr b =>
      exact ⟨.tip a b,.tip a b,Or.inl rfl,Or.inr rfl,.nil,rfl⟩
  | inr b =>
    cases t with
    | inl a => exact ⟨.tip a b,.tip a b,Or.inr rfl,Or.inl rfl,.nil,rfl⟩
    | inr d =>
      have eq : b = d := by simpa [dist] using same
      subst d
      exact ⟨.core (.terminal (.inr b)),.core (.terminal (.inr b)),rfl,rfl,.nil,by simp [commodity,dist]⟩

private theorem reaches_center (hn : 0 < n) (hm : 0 < m) (x : Node n m) :
    (graph n m).Reachable x (.core .center) := by
  have midpoint (a : Fin n) (b : Fin m) :
      (graph n m).Adj (.core (.mid a b)) (.core .center) := True.intro
  cases x with
  | tip a b =>
    exact ⟨.cons (show (graph n m).Adj (.tip a b) (.core (.mid a b)) from rfl)
      (.cons (midpoint a b) .nil)⟩
  | core x =>
    cases x with
    | center => exact ⟨.nil⟩
    | mid a b => exact ⟨.cons (midpoint a b) .nil⟩
    | terminal s =>
      cases s with
      | inl a =>
        let b : Fin m := ⟨0,hm⟩
        exact ⟨.cons (show (graph n m).Adj (.core (.terminal (.inl a))) (.core (.mid a b))
          from Or.inl rfl) (.cons (midpoint a b) .nil)⟩
      | inr b =>
        let a : Fin n := ⟨0,hn⟩
        exact ⟨.cons (show (graph n m).Adj (.core (.terminal (.inr b))) (.core (.mid a b))
          from Or.inr rfl) (.cons (midpoint a b) .nil)⟩

private theorem height_dist (hn : 0 < n) (hm : 0 < m) (s : Terminal n m) (u v : Node n m) :
    height s v ≤ height s u + (graph n m).dist u v := by
  have link := (reaches_center hn hm u).trans (reaches_center hn hm v).symm
  obtain ⟨w,hw⟩ := link.exists_walk_length_eq_dist
  exact hw ▸ height_walk s w

/-- Exact set distance in number of legs. A leg has physical length one quarter. -/
theorem region_distance (hn : 0 < n) (hm : 0 < m) (s t : Terminal n m) :
    IsLeast {d | ∃ u v, region s u ∧ region t v ∧ (graph n m).dist u v = d}
      (4 * commodity s t) := by
  have lower {u v : Node n m} (hu : region s u) (hv : region t v) :
      4 * commodity s t ≤ (graph n m).dist u v := by
    simpa [height_zero s hu] using (height_region s t hv).trans (height_dist hn hm s u v)
  constructor
  · obtain ⟨u,v,hu,hv,w,hw⟩ := exists_shortest hn hm s t
    exact ⟨u,v,hu,hv,le_antisymm ((SimpleGraph.dist_le w).trans_eq hw) (lower hu hv)⟩
  · rintro d ⟨u,v,hu,hv,rfl⟩
    exact lower hu hv

variable {G : Network n m}

noncomputable def legLength (G : Network n m) (ρ : Fin G.nV → Node n m) (e : Fin G.nE) : ℝ :=
  ((graph n m).dist (ρ (G.edge e).1) (ρ (G.edge e).2) : ℝ)

/-- A region-compatible potential bounds each physical path, including paths
with other terminals in their interiors. -/
theorem price_path (hn : 0 < n) (hm : 0 < m) (ρ : Fin G.nV → Node n m)
    (pin : ∀ s, region s (ρ (G.terminal s))) (p : Path G) :
    4 * (commodity p.src p.dst : ℝ) ≤ ∑ e, if p.uses e then legLength G ρ e else 0 := by
  let f (v : Fin G.nV) : ℝ := height p.src (ρ v)
  have edgeBound (e u v) (hj : G.Joins e u v) : f v - f u ≤ legLength G ρ e := by
    have hh := height_dist hn hm p.src (ρ u) (ρ v)
    have hh' : (height p.src (ρ v) : ℝ) ≤ height p.src (ρ u) + (graph n m).dist (ρ u) (ρ v) :=
      by exact_mod_cast hh
    rcases hj with hr | hr
    · simpa [f,legLength,hr] using sub_le_iff_le_add'.mpr hh'
    · simpa [f,legLength,hr,SimpleGraph.dist_comm] using sub_le_iff_le_add'.mpr hh'
  have ep := height_region p.src p.dst (pin p.dst)
  have lb : 4 * (commodity p.src p.dst : ℝ) ≤ f (G.terminal p.dst) - f (G.terminal p.src) := by
    simp only [f,height_zero p.src (pin p.src),Nat.cast_zero,sub_zero]
    exact_mod_cast ep
  have es := edges_nodup _ p.walksTo p.simple
  have eq : Finset.univ.filter (fun e => p.uses e = true) = (p.steps.map Prod.fst).toFinset := by
    ext e
    simp [Path.uses,List.contains_iff_mem]
  rw [← Finset.sum_filter,eq,List.sum_toFinset _ es]
  simpa [List.map_map,Function.comp_def] using
    lb.trans (potential_bound (legLength G ρ) f edgeBound _ p.walksTo)

/-- Summing a pathwise bound over the actual stock preserves physical edge usage. -/
theorem price_stock (μ : Terminal n m → Terminal n m → ℕ) (A : ℝ)
    (l : Fin G.nE → ℝ) (one : ∀ p : Path G,
      A * (μ p.src p.dst : ℝ) ≤ ∑ e, if p.uses e then l e else 0)
    (F : Paths G) (nn : ∀ a ∈ F, 0 ≤ a.2) :
    A * pathValue μ F ≤ ∑ e, l e * edgeLoad F e := by
  induction F with
  | nil => simp [pathValue,edgeLoad]
  | cons a F ih =>
    obtain ⟨p,w⟩ := a
    have bound := mul_le_mul_of_nonneg_right (one p) (nn (p,w) (by simp))
    have expand (e : Fin G.nE) :
        l e * edgeLoad ((p,w)::F) e =
          (if p.uses e then l e else 0) * w + l e * edgeLoad F e := by
      by_cases h : p.uses e = true <;> simp [edgeLoad,h,mul_add]
    simp_rw [expand]
    rw [Finset.sum_add_distrib,← Finset.sum_mul]
    change A * ((μ p.src p.dst : ℝ) * w + pathValue μ F) ≤ _
    rw [mul_add,←mul_assoc]
    exact add_le_add bound (ih (fun a ha => nn a (List.mem_cons_of_mem _ ha)))

theorem weak_duality (hn : 0 < n) (hm : 0 < m) (ρ : Fin G.nV → Node n m)
    (pin : ∀ s, region s (ρ (G.terminal s))) {c : Fin G.nE → ℕ} {F : Paths G}
    (valid : Valid c F) : 4 * pathValue commodity F ≤ dualCost G c (legLength G ρ) :=
  (price_stock commodity 4 (legLength G ρ) (price_path hn hm ρ pin) F valid.1).trans
    (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (valid.2 e) (Nat.cast_nonneg _))

theorem indicatorGrid_of_equal_cost (hn : 0 < n) (hm : 0 < m) (ρ : Fin G.nV → Node n m)
    (pin : ∀ s, region s (ρ (G.terminal s))) {c : Fin G.nE → ℕ} {k : ℕ} {F : Paths G}
    (valid : Valid c F) (tight : 4 * pathValue commodity F = dualCost G c (legLength G ρ))
    (grid : Grid k F) : IndicatorGrid G c k := by
  refine ⟨F,valid,fun H hH => ?_,grid⟩
  have bound := weak_duality hn hm ρ pin hH
  linarith

end Multiflow.DoubleClique.HiraiRegions
