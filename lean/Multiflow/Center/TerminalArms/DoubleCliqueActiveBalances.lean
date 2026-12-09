import Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland

/-! Active physical neutral-island rows reduce to at most one dominance
balance per color. Direction vectors retain the individual physical stubs. -/

namespace Multiflow.DoubleClique.Island

variable {n m k : ℕ}

/-- A midpoint row is active at a neutral optimum only when both of its
natural dominance rows are active. Conversely each natural row itself
occurs as a site test. -/
theorem neutral_active_iff (x : Fin n → ℝ) (y : Fin m → ℝ)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ)
    (feas : ∀ s : Site n m, cost x y .center ≤ cost x y s) :
    (∀ s : Site n m, cost x y s = cost x y .center → cost dx dy s = cost dx dy .center) ↔
      (∀ a, dominance x a = 0 → dominance dx a = 0) ∧
      (∀ b, dominance y b = 0 → dominance dy b = 0) := by
  obtain ⟨xp,yp⟩ := (neutral_constant_feasible x y).mp feas
  constructor
  · intro rows
    constructor
    · intro a h
      have he := neutral_slack x y (.left a)
      have hd := neutral_slack dx dy (.left a)
      dsimp only at he hd
      have := rows (.left a) (by linarith)
      linarith
    · intro b h
      have he := neutral_slack x y (.right b)
      have hd := neutral_slack dx dy (.right b)
      dsimp only at he hd
      have := rows (.right b) (by linarith)
      linarith
  · rintro ⟨ha,hb⟩ s tight
    apply sub_eq_zero.mp
    have zero := neutral_slack x y s
    rw [tight,sub_self] at zero
    rw [neutral_slack]
    cases s with
    | center => rfl
    | left a => dsimp only at zero ⊢; rw [ha a (by linarith)]; ring
    | right b => dsimp only at zero ⊢; rw [hb b (by linarith)]; ring
    | midpoint a b =>
      dsimp only at zero ⊢
      rw [ha a (by linarith [xp a,yp b]),hb b (by linarith [xp a,yp b]),zero_add]

/-- Two distinct roots reaching half the mass exhaust the color. This also
covers the case when the whole color is absent. -/
theorem zero_away_of_tight_pair (x : Fin k → ℝ) (nn : ∀ i, 0 ≤ x i)
    {a b : Fin k} (ab : a ≠ b) (ha : dominance x a = 0) (hb : dominance x b = 0)
    (i : Fin k) (ia : i ≠ a) (ib : i ≠ b) : x i = 0 := by
  let two (j : Fin k) := (if j = a then x a else 0) + (if j = b then x b else 0)
  have le (j : Fin k) : two j ≤ x j := by
    by_cases ja : j = a
    · subst j; simp [two,ab]
    · by_cases jb : j = b
      · subst j; simp [two,ab.symm]
      · simpa [two,ja,jb] using nn j
  have total : (∑ j, two j) = ∑ j, x j := by
    simp [two,Finset.sum_add_distrib]
    unfold dominance at ha hb
    linarith
  have he := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp total i (Finset.mem_univ i)
  simpa [two,ia,ib] using he.symm

/-- On directions supported on roots with physical mass, the two active
balances are negatives of one another. -/
theorem dominance_opposite (x d : Fin k → ℝ) (nn : ∀ i, 0 ≤ x i)
    (support : ∀ i, x i = 0 → d i = 0) {a b : Fin k} (ab : a ≠ b)
    (ha : dominance x a = 0) (hb : dominance x b = 0) :
    dominance d b = -dominance d a := by
  have one (i : Fin k) : d i = (if i = a then d a else 0) + (if i = b then d b else 0) := by
    by_cases ia : i = a
    · subst i; simp [ab]
    · by_cases ib : i = b
      · subst i; simp [ab.symm]
      · simp [ia,ib,support i (zero_away_of_tight_pair x nn ab ha hb i ia ib)]
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => one i)
  simp [Finset.sum_add_distrib] at total
  unfold dominance
  linarith

/-- Select at most one tight natural row, uniformly in all subsequent
physical perturbations. Its vanishing is equivalent to vanishing on every
tight natural row of the same color. -/
theorem one_dominance_row (x : Fin k → ℝ) (nn : ∀ i, 0 ≤ x i) :
    ∃ R : Finset (Fin k), R.card ≤ 1 ∧ (∀ a ∈ R, dominance x a = 0) ∧
      ∀ d : Fin k → ℝ, (∀ i, x i = 0 → d i = 0) →
        ((∀ a ∈ R, dominance d a = 0) ↔ (∀ a, dominance x a = 0 → dominance d a = 0)) := by
  classical
  by_cases exists_tight : ∃ a, dominance x a = 0
  · obtain ⟨a,ha⟩ := exists_tight
    refine ⟨{a},by simp,by simpa using ha,?_⟩
    intro d hd
    constructor
    · intro h b hb
      have da := h a (Finset.mem_singleton_self a)
      by_cases ab : a = b
      · exact ab ▸ da
      · rw [dominance_opposite x d nn hd ab ha hb,da,neg_zero]
    · intro h b mem
      exact h b ((Finset.mem_singleton.mp mem) ▸ ha)
  · exact ⟨∅,by simp,by simp,fun _ _ => ⟨fun _ i hi => (exists_tight ⟨i,hi⟩).elim,
      by simp⟩⟩

namespace LocalIsland

variable {G : Network n m}

private theorem rootMass_nn (I : LocalIsland G) (C : Fin G.nE → ℝ)
    (pos : ∀ e t, I.stub e = some t → 0 < C e) (t : Terminal n m) : 0 ≤ I.rootMass C t := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs with h
  · exact (pos e t h).le
  · exact le_rfl

/-- A root of zero base mass has no surviving physical stub, so its
directional mass vanishes for every change of individual edge capacities. -/
theorem rootMass_direction_of_zero (I : LocalIsland G) (C : Fin G.nE → ℝ)
    (pos : ∀ e t, I.stub e = some t → 0 < C e) (D : Fin G.nE → ℝ)
    (t : Terminal n m) (zero : I.rootMass C t = 0) : I.rootMass D t = 0 := by
  have none (e : Fin G.nE) : I.stub e ≠ some t := by
    intro h
    have term (f : Fin G.nE) : (0 : ℝ) ≤ if I.stub f = some t then C f else 0 := by
      split_ifs with hh
      · exact (pos f t hh).le
      · exact le_rfl
    have le := Finset.single_le_sum (fun f _ => term f) (Finset.mem_univ e)
    change (if I.stub e = some t then C e else 0) ≤ I.rootMass C t at le
    rw [if_pos h,zero] at le
    exact (not_le_of_gt (pos e t h)) le
  simp [rootMass,none]

/-- The annihilator of every active physical price row on a neutral island
is determined by at most one selected row per color. Interior slack is on
the original physical supply edges. No row representation or generation
hypothesis is required. -/
theorem neutral_active_physical (I : LocalIsland G) (C : Fin G.nE → ℝ) (S : Stock G)
    (nn : ∀ z ∈ S, 0 ≤ z.2) (cap : ∀ e, load S e ≤ C e)
    (pos : ∀ e t, I.stub e = some t → 0 < C e)
    (slack : ∀ e, I.stub e = none → (G.edge e).1 ≠ (G.edge e).2 → load S e < C e)
    (target : value S = I.constantRow .center C) :
    ∃ (A : Finset (Fin n)) (B : Finset (Fin m)), A.card ≤ 1 ∧ B.card ≤ 1 ∧
      (∀ a ∈ A, dominance (fun i => I.rootMass C (.inl i)) a = 0) ∧
      (∀ b ∈ B, dominance (fun i => I.rootMass C (.inr i)) b = 0) ∧
      ∀ (D : Fin G.nE → ℝ),
        (∀ a ∈ A, dominance (fun i => I.rootMass D (.inl i)) a = 0) →
        (∀ b ∈ B, dominance (fun i => I.rootMass D (.inr i)) b = 0) →
        ∀ f : Pinned G, value S = ∑ e, lengthOf (G := G) f.val e * C e →
          (∑ e, lengthOf (G := G) f.val e * D e) = I.constantRow .center D := by
  let x (c : Fin G.nE → ℝ) (i : Fin n) := I.rootMass c (.inl i)
  let y (c : Fin G.nE → ℝ) (i : Fin m) := I.rootMass c (.inr i)
  obtain ⟨A,ac,atight,ar⟩ := one_dominance_row (x C) (fun i => I.rootMass_nn C pos (.inl i))
  obtain ⟨B,bc,btight,br⟩ := one_dominance_row (y C) (fun i => I.rootMass_nn C pos (.inr i))
  refine ⟨A,B,ac,bc,atight,btight,?_⟩
  intro D da db f tight
  have feas (s : Site n m) : cost (x C) (y C) .center ≤ cost (x C) (y C) s := by
    obtain ⟨p,row⟩ := I.constant_row_realized s
    have bound := realWeakDuality _ (pinned_admissible p.val p.property) S nn C cap
    rw [row C,target] at bound
    exact (I.doubled_row_eq_cost C .center) ▸ (I.doubled_row_eq_cost C s) ▸
      mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 2)
  have site := (I.active_eq_constant C S nn cap slack f tight).2
  have qeq : I.constantRow (f.val I.base) C = I.constantRow .center C :=
    (site C).symm.trans (tight.symm.trans target)
  have dcost := (neutral_active_iff (x C) (y C) (x D) (y D) feas).mpr
    ⟨(ar (x D) (fun i => I.rootMass_direction_of_zero C pos D (.inl i))).mp da,
     (br (y D) (fun i => I.rootMass_direction_of_zero C pos D (.inr i))).mp db⟩ (f.val I.base)
  have costeq (c : Fin G.nE → ℝ) (s : Site n m) : cost (x c) (y c) s = 2 * I.constantRow s c :=
    (I.doubled_row_eq_cost c s).symm
  simp only [costeq,qeq,forall_const] at dcost
  rw [site D]
  linarith

end LocalIsland

/-- At a pure midpoint, the derivative of total excess is zero because
the two shares of a sleeve add to one. The single remaining difference
balance then annihilates every constant-site row relative to the target. -/
theorem pure_direction_of_balance (dx dy : Fin 2 → ℝ)
    (fixed : (dx 0 - dx 1) + (dy 0 - dy 1) = 0)
    (balance : dx 0 - dx 1 = dy 0 - dy 1) (s : Site 2 2) :
    cost dx dy s = cost dx dy (.midpoint 0 0) := by
  cases s with
  | center => norm_num [cost,leftPrice,rightPrice,Fin.sum_univ_two]; linarith
  | left i => fin_cases i <;> norm_num [cost,leftPrice,rightPrice,Fin.sum_univ_two] <;> linarith
  | right i => fin_cases i <;> norm_num [cost,leftPrice,rightPrice,Fin.sum_univ_two] <;> linarith
  | midpoint i j => fin_cases i <;> fin_cases j <;>
      norm_num [cost,leftPrice,rightPrice,Fin.sum_univ_two] <;> linarith

namespace LocalIsland

variable {G : Network 2 2} {E : Type*} [Fintype E]

/-- Add signed changes to physical stub edges. Different sleeves are
allowed to be recorded at the same edge; their changes then sum. -/
noncomputable def stubChanges (edge : E → Fin G.nE) (d : E → ℝ) (e : Fin G.nE) : ℝ :=
  ∑ j, if e = edge j then d j else 0

private theorem rootMass_stubChanges (I : LocalIsland G) (edge : E → Fin G.nE)
    (d : E → ℝ) (t : Terminal 2 2) : I.rootMass (stubChanges edge d) t =
      ∑ j, if I.stub (edge j) = some t then d j else 0 := by
  classical
  have one (e : Fin G.nE) : (if I.stub e = some t then stubChanges edge d e else 0) =
      ∑ j, if e = edge j then (if I.stub (edge j) = some t then d j else 0) else 0 := by
    by_cases h : I.stub e = some t
    · rw [if_pos h]
      apply Finset.sum_congr rfl
      intro j _
      by_cases eq : e = edge j
      · subst e; simp [h]
      · simp [eq]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro j _
      by_cases eq : e = edge j
      · subst e; simp [h]
      · simp [eq]
  unfold rootMass
  simp_rw [one]
  rw [Finset.sum_comm]
  simp

/-- At a pure midpoint, a sleeve increases its red nonowner stub and
decreases its blue nonowner stub by the same amount. If the unique
signed balance vanishes, the derivative of every physical constant price
vanishes, including the target, with no condition on the interior graph. -/
theorem pure_rows_of_sleeve_balance (I : LocalIsland G) (red blue : E → Fin G.nE)
    (hr : ∀ j, I.stub (red j) = some (.inl 1)) (hb : ∀ j, I.stub (blue j) = some (.inr 1))
    (d : E → ℝ) (balance : (∑ j, d j) = 0) (s : Site 2 2) :
    I.constantRow s (fun e => stubChanges red d e - stubChanges blue d e) = 0 := by
  have side (edge : E → Fin G.nE) (label : Terminal 2 2) (tags : ∀ j, I.stub (edge j) = some label)
      (t : Terminal 2 2) : I.rootMass (stubChanges edge d) t = 0 := by
    rw [rootMass_stubChanges]
    simp_rw [tags]
    by_cases h : label = t <;> simp [h,balance]
  have zero (t : Terminal 2 2) :
      I.rootMass (fun e => stubChanges red d e - stubChanges blue d e) t = 0 := by
    have sub : I.rootMass (fun e => stubChanges red d e - stubChanges blue d e) t =
        I.rootMass (stubChanges red d) t - I.rootMass (stubChanges blue d) t := by
      unfold rootMass
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases eq : I.stub e = some t <;> simp [eq]
    rw [sub,side red _ hr,side blue _ hb,sub_self]
  rw [I.constantRow_by_root]
  simp [zero]

end LocalIsland

end Multiflow.DoubleClique.Island
