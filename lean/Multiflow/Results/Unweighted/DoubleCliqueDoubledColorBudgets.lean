import Multiflow.Results.Unweighted.DoubleCliqueColorPartition

/-! Integral per-color budgets on the doubled physical graph may split
an edge between the colors. Each budget must be inner Eulerian. -/
namespace Multiflow.DoubleClique.Pooling
open Island
open scoped Classical
open private redTag blueTag red_metric blue_metric split_value from Multiflow.Results.Unweighted.DoubleCliqueColorPartition
variable {n m q : ℕ} {G : Network n m}

private theorem recover_integer (tag : Terminal n m → Terminal 2 q)
    (metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t)
    (small : EulerBound 2 q 1) (d : Fin G.nE → ℕ) (eu : InnerEuler G d)
    (F : Stock G) (valid : Feasible G d F)
    (good : ∀ a ∈ F, 0 < a.2 → tag a.1.src ≠ tag a.1.dst) :
    ∃ H : Stock G, Feasible G d H ∧ value F ≤ value H ∧ OnGrid 1 H := by
  obtain ⟨L,nn,bud,score⟩ := project_stock tag F valid.1
    (fun a ha pos => ⟨good a ha pos,metric _ _ (good a ha pos)⟩)
  obtain ⟨R,opt,grid⟩ := small (network G tag) d (innerEuler G tag d eu)
  obtain ⟨H,lift⟩ := lift_stock tag metric R
  obtain ⟨hn,hc,hv,hg⟩ := lift opt.1.1
  refine ⟨H,⟨hn,fun e => (hc e).le.trans (opt.1.2 e)⟩,?_,hg 1 grid⟩
  rw [hv,← score]
  exact opt.2 L ⟨nn,fun e => (bud e).trans (valid.2 e)⟩

/-- Combine two integral physical stocks into one half-grid stock whenever
their doubled budgets fit and their scores cover twice the terminal ceiling. -/
theorem half_of_integer_banks (c : Fin G.nE → ℕ) (d : Bool → Fin G.nE → ℕ)
    (fit : ∀ e, d false e + d true e ≤ 2 * c e)
    (R T : Stock G) (rv : Feasible G (d false) R) (tv : Feasible G (d true) T)
    (rg : OnGrid 1 R) (tg : OnGrid 1 T) (score : 2 * terminalCeiling G c ≤ value R + value T) :
    GridOpt G c 2 := by
  have valid : Feasible G (doubleCapacity (G := G) c) (R ++ T) := by
    refine ⟨fun a ha => (List.mem_append.mp ha).elim (rv.1 _) (tv.1 _),fun e => ?_⟩
    have le : (d false e : ℝ) + d true e ≤ 2 * c e := by exact_mod_cast fit e
    simpa [load,doubleCapacity] using (add_le_add (rv.2 e) (tv.2 e)).trans le
  have grid : OnGrid 1 (R ++ T) :=
    fun a ha => (List.mem_append.mp ha).elim (rg _) (tg _)
  refine ⟨scale (1/2) (R ++ T),⟨feasible_half valid,fun H hH => (value_le_ceiling hH).trans ?_⟩,
    onGrid_half grid⟩
  rw [value_scale]
  have val : value (R ++ T) = value R + value T := by simp [value]
  rw [val]
  linarith

/-- An integral pair of Eulerian doubled budgets suffices to round a
terminal-saturated real stock. Each color can receive one of the two
copies of the same unit-capacity physical edge. -/
theorem half_of_doubled_budgets (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (c : Fin G.nE → ℕ) (F : Stock G) (valid : Feasible G c F) (sat : SaturatedPairing G c F)
    (d : Bool → Fin G.nE → ℕ) (fit : ∀ e, d false e + d true e ≤ 2 * c e)
    (eu : ∀ b, InnerEuler G (d b))
    (bud : ∀ b e, 2 * load (bank F b) e ≤ (d b e : ℝ)) : GridOpt G c 2 := by
  let S b := scale 2 (bank F b)
  have validBank b : Feasible G (d b) (S b) := by
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg (by norm_num) (valid.1 _ (List.mem_filter.mp hz).1)
    · intro e
      simpa [S,load_scale] using bud b e
  have info b a (ha : a ∈ S b) (pos : 0 < a.2) :
      terminalBlue a.1.src = b ∧ dist a.1.src a.1.dst = 2 := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨mem,flag⟩ := List.mem_filter.mp hz
    exact ⟨beq_iff_eq.mp flag,sat.2 z mem (by change 0 < (2:ℝ)*z.2 at pos; linarith)⟩
  obtain ⟨R,rv,rs,rg⟩ := recover_integer redTag red_metric blue (d false) (eu false) (S false)
    (validBank false) (by
      intro a ha pos
      obtain ⟨hh,score⟩ := info false a ha pos
      cases hs : a.1.src <;> cases ht : a.1.dst <;>
        simp_all [redTag,terminalBlue,dist])
  obtain ⟨T,tv,ts,tg⟩ := recover_integer blueTag blue_metric red (d true) (eu true) (S true)
    (validBank true) (by
      intro a ha pos
      obtain ⟨hh,score⟩ := info true a ha pos
      cases hs : a.1.src <;> cases ht : a.1.dst <;>
        simp_all [blueTag,terminalBlue,dist])
  apply half_of_integer_banks c d fit R T rv tv rg tg
  have bound := add_le_add rs ts
  simpa only [S,value_scale,← mul_add,split_value,(ceiling_iff_saturated valid).mpr sat] using bound

end Multiflow.DoubleClique.Pooling
