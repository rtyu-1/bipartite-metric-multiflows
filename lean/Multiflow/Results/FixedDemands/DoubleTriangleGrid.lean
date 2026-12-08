import Multiflow.Model.Duality.GammaRecovery

/-! The prescribed double triangle as a private-stem metric maximum.
The fifteen-pair objective in `Gamma` is twice the unscaled metric value.
All grid implications below preserve the denominator of each physical path. -/

namespace Multiflow.Gamma

open SaturatedTerminals

/-- Every fresh terminal has exactly its prescribed total as supply capacity. -/
theorem privateStem_caps (G : Instance) :
    TerminalCaps (Stems.attach G) (fun e => ((Stems.attach G).capacity e : ℝ))
      (fun j => (G.demand j : ℝ)) := by
  intro a
  obtain ⟨s, i, rfl⟩ := Stems.tag_surj a
  rw [Stems.site_tag]
  let H := Stems.attach G
  let v := Stems.fresh G.nV (Stems.tag s i)
  have supply : (∑ e, (H.capacity e : ℝ) * (incidences H v e : ℝ)) = H.supplyDegree v := by
    exact_mod_cast supply_charge H v
  have demand : degreeFor H (fun j => (H.demand j : ℝ)) v = H.demandDegree v := by
    unfold degreeFor
    rw [← demand_charge, cast_sum]
    simp only [Nat.cast_mul]
  change (∑ e, (H.capacity e : ℝ) * (incidences H v e : ℝ)) ≤
    degreeFor H (fun j => (H.demand j : ℝ)) v
  rw [supply, demand]
  exact_mod_cast (Stems.supplyDegree_fresh G (Stems.tag s i)).le.trans
    (Stems.demandDegree_fresh G (Stems.tag s i)).symm.le

/-- The full metric score is attained exactly for feasible prescribed demands.
This also covers demands of size zero and zero-capacity private stems. -/
theorem fixed_iff_stem_score (G : Instance) :
    G.FractionallyFeasible ↔ ∃ F : FreeStock (Stems.attach G),
      FreeValid (fun e => ((Stems.attach G).capacity e : ℝ)) F ∧
      objective F = prescribedTarget (fun j => (G.demand j : ℝ)) := by
  constructor
  · intro h
    obtain ⟨F, ok, enough⟩ := free_of_prescribed (G := Stems.attach G)
      (c := fun e => ((Stems.attach G).capacity e : ℝ)) (d := fun j => (G.demand j : ℝ))
      (Stems.extend_fractional h)
    exact ⟨F, ok, le_antisymm (objective_le_prescribedTarget (privateStem_caps G) F ok) enough⟩
  · rintro ⟨F, ok, hit⟩
    exact (Stems.fractional_iff G).mp (recover_prescribed (privateStem_caps G) F ok hit.ge)

private theorem grid_samePart {G : Instance} (F : FreeStock G) {k : ℕ}
    (grid : ∀ a ∈ F, ∃ z : ℕ, (k : ℝ) * a.2 = (z : ℝ)) :
    ∀ a ∈ samePart F, ∃ z : ℕ, (k : ℝ) * a.2 = (z : ℝ) := by
  induction F with
  | nil => simp [samePart]
  | cons x F ih =>
    rcases x with ⟨r, w⟩
    have tail := ih (fun a ha => grid a (List.mem_cons_of_mem _ ha))
    cases r with
    | cross p => exact tail
    | same p =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact grid (.same p, w) (by simp)
      · exact tail a h

/-- Choose integer numerators without aggregating, splitting or rerouting a path. -/
private theorem grid_counts {G : Instance} (k : ℕ) (F : RealStock G)
    (grid : ∀ a ∈ F, ∃ z : ℕ, (k : ℝ) * a.2 = (z : ℝ)) :
    ∃ N : NatStock G, ∀ keep : Route G → Bool,
      ((Stock.weightWhere N keep : ℕ) : ℝ) = (k : ℝ) * Stock.weightWhere F keep := by
  induction F with
  | nil => exact ⟨[], fun _ => by simp [Stock.weightWhere]⟩
  | cons x F ih =>
    rcases x with ⟨p, w⟩
    obtain ⟨z, hz⟩ := grid (p, w) (by simp)
    obtain ⟨N, totals⟩ := ih (fun a ha => grid a (List.mem_cons_of_mem _ ha))
    refine ⟨(p, z) :: N, ?_⟩
    intro keep
    change (k : ℝ) * w = (z : ℝ) at hz
    cases h : keep p <;> simp [Stock.weightWhere, h, totals, mul_add, hz]

/-- A free optimum on the private stems attaining the prescribed target returns
actual original simple paths on the very same grid. -/
theorem fixedGrid_of_stem_target {G : Instance} {k : ℕ} (F : FreeStock (Stems.attach G))
    (valid : FreeValid (fun e => ((Stems.attach G).capacity e : ℝ)) F)
    (enough : prescribedTarget (fun j => (G.demand j : ℝ)) ≤ objective F)
    (grid : ∀ a ∈ F, ∃ z : ℕ, (k : ℝ) * a.2 = (z : ℝ)) :
    ∃ N : NatStock G, (∀ j, N.amount j = k * G.demand j) ∧
      ∀ e, N.load e ≤ k * G.capacity e := by
  obtain ⟨_, quota, loads⟩ := recover_samePart (privateStem_caps G) F valid enough
  obtain ⟨N, counts⟩ := grid_counts k (samePart F) (grid_samePart F grid)
  obtain ⟨P, pquota, pload⟩ := Stems.project_counts N
  refine ⟨P, ?_, ?_⟩
  · intro j
    rw [pquota]
    have h : (N.amount j : ℝ) = (k : ℝ) * (samePart F).amount j :=
      counts (fun p => decide (p.commodity = j))
    rw [quota j] at h
    exact_mod_cast h
  · intro e
    rw [pload]
    let f := Stems.old e
    have h : (N.load f : ℝ) = (k : ℝ) * (samePart F).load f := counts (fun p => p.uses f)
    rw [loads f] at h
    have bound := h.le.trans (mul_le_mul_of_nonneg_left (valid.2 f) (Nat.cast_nonneg k))
    change (N.load (Stems.old e) : ℝ) ≤ (k : ℝ) * ((Stems.attach G).capacity (Stems.old e) : ℝ) at bound
    rw [Stems.cap_old] at bound
    exact_mod_cast bound

/-- The threshold in the preceding theorem is automatic for a maximizing free
stock whenever the original prescribed instance is fractionally feasible. -/
theorem fixedGrid_of_stem_optimum {G : Instance} {k : ℕ} (feas : G.FractionallyFeasible)
    (F : FreeStock (Stems.attach G))
    (valid : FreeValid (fun e => ((Stems.attach G).capacity e : ℝ)) F)
    (best : ∀ H, FreeValid (fun e => ((Stems.attach G).capacity e : ℝ)) H →
      objective H ≤ objective F)
    (grid : ∀ a ∈ F, ∃ z : ℕ, (k : ℝ) * a.2 = (z : ℝ)) :
    ∃ N : NatStock G, (∀ j, N.amount j = k * G.demand j) ∧
      ∀ e, N.load e ≤ k * G.capacity e := by
  obtain ⟨H, ok, score⟩ := (fixed_iff_stem_score G).mp feas
  exact fixedGrid_of_stem_target F valid (score ▸ best H ok) grid

end Multiflow.Gamma

namespace Multiflow

/-- Uniform denominator for prescribed demands on the original six-terminal
physical graphs. The integers in the stock are path-weight numerators. -/
def FixedTriangleBound (k : ℕ) : Prop :=
  ∀ G : Instance, G.FractionallyFeasible → ∃ N : NatStock G,
    (∀ j, N.amount j = k * G.demand j) ∧ ∀ e, N.load e ≤ k * G.capacity e

/-- Uniform denominator for feasible joint-Euler instances with the six
prescribed quotas. The path records carry integer numerators. -/
def FixedTriangleEulerBound (k : ℕ) : Prop :=
  ∀ G : Instance, G.JointEuler → G.FractionallyFeasible → ∃ N : NatStock G,
    (∀ j, N.amount j = k * G.demand j) ∧ ∀ e, N.load e ≤ k * G.capacity e

/-- Doubling both capacities and quotas makes the instance joint Euler.
The same path counts then use twice the denominator on the input graph. -/
theorem fixedTriangle_double_of_joint {k : ℕ} (bound : FixedTriangleEulerBound k) :
    FixedTriangleBound (k*2) := by
  intro G feasible
  let c (e : Fin G.nE) := 2 * G.capacity e
  let d (j : Commodity) := 2 * G.demand j
  let H := G.withData c d
  have sumEven {α : Type} (l : List α) (f : α → ℕ) (hf : ∀ x, f x % 2 = 0) :
      (l.map f).sum % 2 = 0 := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [Nat.add_mod, hf, ih]
  have joint : H.JointEuler := by
    intro v
    have cap : H.supplyDegree v % 2 = 0 := by
      apply sumEven
      intro e
      change ((if (G.edge e).1 = v then 2 * G.capacity e else 0) +
        (if (G.edge e).2 = v then 2 * G.capacity e else 0)) % 2 = 0
      split <;> split <;> omega
    have dem : H.demandDegree v % 2 = 0 := by
      apply sumEven
      intro j
      change ((if G.source j = v then 2 * G.demand j else 0) +
        (if G.target j = v then 2 * G.demand j else 0)) % 2 = 0
      split <;> split <;> omega
    simp only [Nat.add_mod, cap, dem, Nat.zero_add, Nat.zero_mod]
  obtain ⟨F, nn, quota, loads⟩ := feasible
  let T : RealStock H := F.map fun x => (x.1.withData c d, 2 * x.2)
  have realFeas : H.FractionallyFeasible := by
    refine ⟨T, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (by norm_num) (nn y hy)
    · intro j
      have h : T.amount j = 2 * F.amount j := Stock.weightWhere_map F
        (fun p => p.withData c d) (fun w => 2 * w) (by simp) (mul_add 2) _
      rw [h, quota]
      change 2 * (G.demand j : ℝ) = ((2 * G.demand j : ℕ) : ℝ)
      simp
    · intro e
      have h : T.load e = 2 * F.load e := Stock.weightWhere_map F
        (fun p => p.withData c d) (fun w => 2 * w) (by simp) (mul_add 2) _
      rw [h]
      change 2 * F.load e ≤ ((2 * G.capacity e : ℕ) : ℝ)
      exact_mod_cast (mul_le_mul_of_nonneg_left (loads e) (by norm_num : (0 : ℝ) ≤ 2))
  obtain ⟨N, nq, nl⟩ := bound H joint realFeas
  let back : NatStock G := N.map fun x => (x.1.forgetData, x.2)
  refine ⟨back, ?_, ?_⟩
  · intro j
    have h : back.amount j = N.amount j :=
      Stock.weightWhere_map N Route.forgetData id rfl (fun _ _ => rfl) _
    rw [h, nq]
    change k * (2 * G.demand j) = (k * 2) * G.demand j
    exact (Nat.mul_assoc _ _ _).symm
  · intro e
    have h : back.load e = N.load e :=
      Stock.weightWhere_map N Route.forgetData id rfl (fun _ _ => rfl) _
    rw [h]
    have b := nl e
    change N.load e ≤ k * (2 * G.capacity e) at b
    simpa only [Nat.mul_assoc] using b

theorem fixedTriangle_quarter_of_half (half : DoubleTriangleExistence) : FixedTriangleBound 4 :=
  fixedTriangle_double_of_joint (k := 2) half

/-- Published lower bound for the prescribed double triangle, independent of
the nine-edge free metric example. See Schrijver, *Combinatorial Optimization*,
p. 1275, and Hirai, JCTB 102 (2012), introduction before Theorem 1.3. -/
def FixedTriangleLower : Prop :=
  ∀ k : ℕ, 0 < k → FixedTriangleBound k → 4 ≤ k

theorem fixedTriangle_exact (lower : FixedTriangleLower) (upper : FixedTriangleBound 4) :
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleBound k} 4 :=
  ⟨⟨by decide, upper⟩, fun k hk => lower k hk.1 hk.2⟩

/-- The joint-Euler denominator is sharp as soon as the general lower
bound and the joint-Euler half-integral upper bound are available. -/
theorem fixedTriangle_joint_exact (lower : FixedTriangleLower) (half : DoubleTriangleExistence) :
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleEulerBound k} 2 := by
  refine ⟨⟨by decide,half⟩,?_⟩
  intro k hk
  have hp := hk.1
  have bound := lower (k*2) (by omega) (fixedTriangle_double_of_joint hk.2)
  omega

end Multiflow
