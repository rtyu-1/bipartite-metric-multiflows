import Multiflow.Model.TerminalMetrics.DoubleCliqueThresholdPoint

/-! Heights above a nearest terminal in each bank give a point in the
product of two stars. Each star distance is bounded by the physical
edge length, including when its two endpoints select different branches. -/
namespace Multiflow.DoubleClique.Threshold
variable {n m : ℕ} {G : Network n m}

private theorem nearest {k : ℕ} (pos : 0<k) (D : Fin k → ℝ) : ∃ i, ∀ j, D i ≤ D j := by
  obtain ⟨i,_,min⟩ := Finset.univ.exists_min_image D ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  exact ⟨i,fun j => min j (Finset.mem_univ _)⟩

private noncomputable def height (b : ℝ) := max 0 (1-b)

private theorem triangle_heights {d e : ℝ} (d0 : 0≤d) (e0 : 0≤e) (sum : 1≤d+e) :
    height d+height e≤1 := by
  unfold height
  rcases le_total (1-d) 0 with h|h <;> rcases le_total (1-e) 0 with k|k <;>
    simp only [max_eq_left h,max_eq_right h,max_eq_left k,max_eq_right k] <;> linarith

private theorem star_edge {k : ℕ} (du dv : Fin k → ℝ) (i j : Fin k) (L : ℝ) (nn : 0≤L)
    (imin : ∀ a, du i ≤ du a) (jmin : ∀ a, dv j ≤ dv a)
    (lip : ∀ a, |du a-dv a|≤L) (separate : i≠j → 2≤du i+L+dv j) :
    branchDist i j (height (du i)) (height (dv j)) ≤ L := by
  have il := (abs_le.mp (lip i)).1
  have jl := (abs_le.mp (lip j)).2
  have d : du i ≤ dv j + L := by linarith only [imin j,jl]
  have e : dv j ≤ du i + L := by linarith only [jmin i,il]
  have both : |height (du i)-height (dv j)| ≤ L := by
    unfold height
    rcases le_total (1-du i) 0 with a|a <;> rcases le_total (1-dv j) 0 with b|b <;>
      simp only [max_eq_left a,max_eq_right a,max_eq_left b,max_eq_right b] <;>
      apply abs_le.mpr <;> constructor <;> linarith
  by_cases eq : i=j
  · simpa only [branchDist,if_pos eq] using both
  rw [branchDist,if_neg eq]
  have bound := separate eq
  have hlo := (abs_le.mp both).1
  have hhi := (abs_le.mp both).2
  unfold height at *
  rcases le_total (1-du i) 0 with a|a <;> rcases le_total (1-dv j) 0 with b|b <;>
    simp only [max_eq_left a,max_eq_right a,max_eq_left b,max_eq_right b] at * <;> linarith

/-- The two heights at specified branch names. Only separation of different
banks is needed to place the result in the product of stars. -/
noncomputable def distancePoint (d : Terminal n m → Fin G.nV → ℝ)
    (nonneg : ∀ t v, 0 ≤ d t v)
    (vertex : ∀ s t v, (dist s t : ℝ) ≤ d s v + d t v)
    (i : Fin G.nV → Fin n) (j : Fin G.nV → Fin m) (v : Fin G.nV) : Point n m :=
  ⟨i v, j v, height (d (.inl (i v)) v), height (d (.inr (j v)) v),
    le_max_left .., le_max_left ..,
    triangle_heights (nonneg _ _) (nonneg _ _) (by
      simpa only [dist, Nat.cast_one] using vertex (.inl (i v)) (.inr (j v)) v)⟩

/-- Any choice of nearest names works, including the result of a rational scan. -/
theorem distancePoint_spec (l : Fin G.nE → ℝ)
    (nn : ∀ e, 0≤l e) (d : Terminal n m → Fin G.nV → ℝ) (nonneg : ∀ t v, 0≤d t v)
    (own : ∀ t, d t (G.terminal t)=0)
    (lip : ∀ t e, |d t (G.edge e).1-d t (G.edge e).2|≤l e)
    (vertex : ∀ s t v, (dist s t : ℝ)≤d s v+d t v)
    (edge : ∀ s t e, (dist s t : ℝ)≤d s (G.edge e).1+l e+d t (G.edge e).2)
    (i : Fin G.nV → Fin n) (j : Fin G.nV → Fin m)
    (leastA : ∀ v a, d (.inl (i v)) v ≤ d (.inl a) v)
    (leastB : ∀ v b, d (.inr (j v)) v ≤ d (.inr b) v) :
    let f := distancePoint d nonneg vertex i j
    (∀ a, (f (G.terminal (.inl a))).i=a ∧ (f (G.terminal (.inl a))).x=1 ∧ (f (G.terminal (.inl a))).y=0) ∧
    (∀ b, (f (G.terminal (.inr b))).j=b ∧ (f (G.terminal (.inr b))).x=0 ∧ (f (G.terminal (.inr b))).y=1) ∧
    ∀ e, (f (G.edge e).1).gap (f (G.edge e).2) ≤ l e := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro a
    let v := G.terminal (.inl a)
    have chosen : d (.inl (i v)) v=0 := le_antisymm ((leastA v a).trans_eq (own (.inl a))) (nonneg _ _)
    have name : i v=a := by
      by_cases eq : i v=a
      · exact eq
      · have h := vertex (.inl (i v)) (.inl a) v
        have ownV : d (.inl a) v=0 := own _
        simp only [dist,if_neg eq,chosen,ownV,Nat.cast_ofNat,add_zero] at h
        norm_num at h
    have other : 1≤d (.inr (j v)) v := by
      have h := vertex (.inl a) (.inr (j v)) v
      simpa only [dist,Nat.cast_one,v,own,zero_add] using h
    refine ⟨name,?_,?_⟩
    · change height (d (.inl (i v)) v)=1; simp [height,chosen]
    · change height (d (.inr (j v)) v)=0; exact max_eq_left (by linarith)
  · intro b
    let v := G.terminal (.inr b)
    have chosen : d (.inr (j v)) v=0 := le_antisymm ((leastB v b).trans_eq (own (.inr b))) (nonneg _ _)
    have name : j v=b := by
      by_cases eq : j v=b
      · exact eq
      · have h := vertex (.inr (j v)) (.inr b) v
        have ownV : d (.inr b) v=0 := own _
        simp only [dist,if_neg eq,chosen,ownV,Nat.cast_ofNat,add_zero] at h
        norm_num at h
    have other : 1≤d (.inl (i v)) v := by
      have h := vertex (.inl (i v)) (.inr b) v
      simpa only [dist,Nat.cast_one,v,own,add_zero] using h
    refine ⟨name,?_,?_⟩
    · change height (d (.inl (i v)) v)=0; exact max_eq_left (by linarith)
    · change height (d (.inr (j v)) v)=1; simp [height,chosen]
  · intro e
    apply max_le
    · apply star_edge _ _ _ _ _ (nn e) (leastA _) (leastA _) (fun a => lip (.inl a) e)
      intro ne
      simpa only [dist,if_neg ne,Nat.cast_ofNat] using edge (.inl (i (G.edge e).1)) (.inl (i (G.edge e).2)) e
    · apply star_edge _ _ _ _ _ (nn e) (leastB _) (leastB _) (fun a => lip (.inr a) e)
      intro ne
      simpa only [dist,if_neg ne,Nat.cast_ofNat] using edge (.inr (j (G.edge e).1)) (.inr (j (G.edge e).2)) e

/-- The terminal separation and single-terminal edge Lipschitz inequalities
suffice to construct the two-star coordinates on every vertex. -/
theorem continuous_pins_of_distances (hn : 0<n) (hm : 0<m) (l : Fin G.nE → ℝ)
    (nn : ∀ e, 0≤l e) (d : Terminal n m → Fin G.nV → ℝ) (nonneg : ∀ t v, 0≤d t v)
    (own : ∀ t, d t (G.terminal t)=0)
    (lip : ∀ t e, |d t (G.edge e).1-d t (G.edge e).2|≤l e)
    (vertex : ∀ s t v, (dist s t : ℝ)≤d s v+d t v)
    (edge : ∀ s t e, (dist s t : ℝ)≤d s (G.edge e).1+l e+d t (G.edge e).2) :
    ∃ f : Fin G.nV → Point n m,
      (∀ i, (f (G.terminal (.inl i))).i=i ∧ (f (G.terminal (.inl i))).x=1 ∧ (f (G.terminal (.inl i))).y=0) ∧
      (∀ j, (f (G.terminal (.inr j))).j=j ∧ (f (G.terminal (.inr j))).x=0 ∧ (f (G.terminal (.inr j))).y=1) ∧
      ∀ e, (f (G.edge e).1).gap (f (G.edge e).2) ≤ l e := by
  classical
  choose i leastA using fun v : Fin G.nV => nearest hn (fun a => d (.inl a) v)
  choose j leastB using fun v : Fin G.nV => nearest hm (fun b => d (.inr b) v)
  exact ⟨distancePoint d nonneg vertex i j,
    distancePoint_spec l nn d nonneg own lip vertex edge i j leastA leastB⟩

end Multiflow.DoubleClique.Threshold
