import Multiflow.Results.Fractionality.DoubleCliqueExact
import Multiflow.Results.Unweighted.DoubleCliqueHiraiTransfer
import Multiflow.Results.Unweighted.DoubleCliqueUnweightedLoadParity

/-! For two separate integral edge budgets, each colour has an ordinary
free multiflow problem. If both budgets on the doubled graph are Eulerian
at their nonterminals, reoptimizing the colours gives a half-grid packing. -/
namespace Multiflow.DoubleClique.SameColourPacking

variable {n m r : ℕ} {G : Network n m}

open private HiraiPaths.include_value HiraiPaths.include_load from Multiflow.Results.Unweighted.DoubleCliqueHiraiPaths

private theorem one_colour_distance {r : ℕ} (s t : Terminal r 0) (ne : s ≠ t) : dist s t = 2 := by
  cases s with
  | inr i => exact Fin.elim0 i
  | inl i =>
    cases t with
    | inr j => exact Fin.elim0 j
    | inl j => exact if_neg (fun h => ne (congrArg Sum.inl h))

private theorem one_colour_value {K : Network r 0} (F : HiraiPaths.Paths K) :
    HiraiPaths.pathValue dist F = 2 * HiraiPaths.pathValue HiraiPaths.commodity F := by
  induction F with
  | nil => simp [HiraiPaths.pathValue]
  | cons a F ih =>
    change (dist a.1.src a.1.dst : ℝ)*a.2 + HiraiPaths.pathValue dist F =
      2*((HiraiPaths.commodity a.1.src a.1.dst : ℝ)*a.2 + HiraiPaths.pathValue HiraiPaths.commodity F)
    rw [ih]
    simp [HiraiPaths.commodity,one_colour_distance _ _ a.1.distinct,mul_add]

/-- One clique, with no restrictions on visits to other terminals. Padding
the empty part by an isolated label invokes the integral weighted row. -/
theorem singleCliqueIntegral (hr : 0 < r) (K : Network r 0) (c : Fin K.nE → ℕ)
    (even : InnerEuler K c) : GridMaximum K c 1 := by
  have pad : EulerBound r 1 1 := ((grid_spectrum r 1 hr (by decide) 1 (by decide)).1).2 (by
    simp [denominators]; split_ifs <;> decide)
  obtain ⟨F, optimal, grid⟩ := DoubleClique.euler_mono (Nat.le_refl r) (Nat.zero_le 1) pad K c even
  apply HiraiPaths.gridMaximum_of_indicator
  refine ⟨HiraiPaths.includeStock F, ⟨?_,?_⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact optimal.1.1 a ha
  · intro e
    rw [HiraiPaths.include_load]
    exact optimal.1.2 e
  · intro H valid
    have h := (HiraiPaths.cutStock_value H valid.1).trans
      (optimal.2 _ (HiraiPaths.cutStock_valid valid))
    rw [← HiraiPaths.include_value F, one_colour_value, one_colour_value] at h
    linarith
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact grid a ha

/-- Keep a single clique of labels on the same physical graph. Dormant
terminals of the other colour become ordinary vertices for this subproblem. -/
structure Clique (G : Network n m) (r : ℕ) where
  tag : Fin r ↪ Terminal n m
  same : ∀ i j, i ≠ j → dist (tag i) (tag j) = 2

namespace Clique

def red (G : Network n m) : Clique G n :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, fun _ _ h => if_neg h⟩

def blue (G : Network n m) : Clique G m :=
  ⟨⟨Sum.inr, Sum.inr_injective⟩, fun _ _ h => if_neg h⟩

variable (A : Clique G r)

private def idx : Terminal r 0 → Fin r := Sum.elim id Fin.elim0

private theorem idx_inj : Function.Injective (idx (r := r)) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl h
  · exact Fin.elim0 j
  · exact Fin.elim0 i
  · exact Fin.elim0 i

def network : Network r 0 where
  nV := G.nV
  nE := G.nE
  edge := G.edge
  terminal := fun s => G.terminal (A.tag (idx s))
  terminal_injective := G.terminal_injective.comp (A.tag.injective.comp idx_inj)

private theorem walk (u v : Fin G.nV) (xs : List (Fin G.nE × Fin G.nV)) :
    A.network.WalksTo u xs v ↔ G.WalksTo u xs v := by
  induction xs generalizing u with
  | nil => rfl
  | cons z xs ih => exact and_congr Iff.rfl (ih z.2)

private def liftPath (p : Path A.network) : Path G where
  src := A.tag (idx p.src)
  dst := A.tag (idx p.dst)
  distinct := fun eq => p.distinct (idx_inj (A.tag.injective eq))
  same := A.same _ _ (fun eq => p.distinct (idx_inj eq))
  steps := p.steps
  walksTo := (A.walk _ _ _).1 p.walksTo
  simple := p.simple

private def lift (F : Packing A.network) : Packing G := F.map fun a => (A.liftPath a.1,a.2)

private theorem lift_load (F : Packing A.network) (e : Fin G.nE) :
    edgeLoad (A.lift F) e = edgeLoad F e := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    change (if a.1.uses e then a.2 else 0) + edgeLoad (A.lift F) e = _ + _
    rw [ih]
    rfl

private theorem lift_mass (F : Packing A.network) : mass (A.lift F) = mass F := by
  simp [mass,lift,List.map_map,Function.comp_def]

end Clique

/-- Restricting the two colours to these capacities on the doubled graph
preserves the real optimum. The comparison has no grid requirements. -/
def PreservesRealPacking (G : Network n m) (c red blue : Fin G.nE → ℕ) : Prop :=
  ∀ F : Packing G, Valid c F →
    ∃ (R : Packing (Clique.red G).network) (B : Packing (Clique.blue G).network),
      Valid (G := (Clique.red G).network) red R ∧ Valid (G := (Clique.blue G).network) blue B ∧ 2 * mass F ≤ mass R + mass B

open private SameColourPacking.scaled SameColourPacking.mass_scale SameColourPacking.load_scale from Multiflow.Results.Unweighted.DoubleCliqueUnweightedPacking

theorem half_of_colour_budgets (hn : 0 < n) (hm : 0 < m) {c red blue : Fin G.nE → ℕ}
    (budget : ∀ e, red e + blue e ≤ 2*c e)
    (re : InnerEuler (Clique.red G).network red) (be : InnerEuler (Clique.blue G).network blue)
    (preserves : PreservesRealPacking G c red blue) : GridMaximum G c 2 := by
  let A := Clique.red G
  let D := Clique.blue G
  obtain ⟨R, rv, rmax, rg⟩ := singleCliqueIntegral hn A.network red re
  obtain ⟨B, bv, bmax, bg⟩ := singleCliqueIntegral hm D.network blue be
  let U := A.lift R ++ D.lift B
  have rows (P : ℝ → Prop) (hr : ∀ z ∈ R, P z.2) (hb : ∀ z ∈ B, P z.2) :
      ∀ z ∈ U, P z.2 := by
    intro z hz
    rcases List.mem_append.mp hz with l | r
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp l
      exact hr a ha
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp r
      exact hb a ha
  refine ⟨SameColourPacking.scaled (1/2) U, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg (by norm_num) (rows _ rv.1 bv.1 z hz)
  · intro e
    rw [SameColourPacking.load_scale]
    have sum : edgeLoad U e = edgeLoad R e + edgeLoad B e := by
      change edgeLoad (A.lift R ++ D.lift B) e = _
      simpa only [edgeLoad,List.map_append,List.sum_append] using
        congrArg₂ (· + ·) (A.lift_load R e) (D.lift_load B e)
    have cap : (red e : ℝ) + (blue e : ℝ) ≤ 2*(c e : ℝ) := by exact_mod_cast budget e
    linarith [rv.2 e, bv.2 e]
  · intro F fv
    obtain ⟨R',B',hr,hb,score⟩ := preserves F fv
    rw [SameColourPacking.mass_scale]
    have sum : mass U = mass R + mass B := by
      simpa only [U,mass,List.map_append,List.sum_append] using
        congrArg₂ (· + ·) (A.lift_mass R) (D.lift_mass B)
    linarith [rmax R' hr,bmax B' hb]
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,hk⟩ := rows (fun x : ℝ => ∃ k : ℕ, ((1 : ℕ) : ℝ)*x = k) rg bg z hz
    refine ⟨k,?_⟩
    change (2:ℝ)*((1/2)*z.2) = k
    norm_num at hk
    linarith

private theorem classifies (p : Path G) :
    (∃ q : Path (Clique.red G).network, ∀ e, q.uses e = p.uses e) ∨
    (∃ q : Path (Clique.blue G).network, ∀ e, q.uses e = p.uses e) := by
  obtain ⟨s, t, ne, same, xs, walk, simple⟩ := p
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      have neq : i ≠ j := fun h => ne (congrArg Sum.inl h)
      let q : Path (Clique.red G).network :=
        ⟨.inl i, .inl j, fun h => neq (Sum.inl.inj h), if_neg neq, xs,
          ((Clique.red G).walk _ _ _).2 walk, simple⟩
      exact Or.inl ⟨q, fun _ => rfl⟩
    | inr j => exact (by decide : 1 ≠ 2) same |>.elim
  | inr i =>
    cases t with
    | inl j => exact (by decide : 1 ≠ 2) same |>.elim
    | inr j =>
      have neq : i ≠ j := fun h => ne (congrArg Sum.inr h)
      let q : Path (Clique.blue G).network :=
        ⟨.inl i, .inl j, fun h => neq (Sum.inl.inj h), if_neg neq, xs,
          ((Clique.blue G).walk _ _ _).2 walk, simple⟩
      exact Or.inr ⟨q, fun _ => rfl⟩

/-- Doubling each row of a half-grid packing yields two integral physical
path tables with exactly the same doubled mass and doubled edge loads. -/
private theorem split_rows (F : Packing G) (grid : Grid 2 F) :
    ∃ (R : List (Path (Clique.red G).network × ℕ)) (B : List (Path (Clique.blue G).network × ℕ)),
      ((R.map Prod.snd).sum : ℝ) + ((B.map Prod.snd).sum : ℝ) = 2*mass F ∧
      ∀ e, (natEdgeLoad R e : ℝ) + (natEdgeLoad B e : ℝ) = 2*edgeLoad F e := by
  induction F with
  | nil => exact ⟨[], [], by simp [mass], fun e => by simp [natEdgeLoad, edgeLoad]⟩
  | cons a F ih =>
    obtain ⟨k, h⟩ := grid a List.mem_cons_self
    norm_num at h
    obtain ⟨R, B, mass_eq, loads⟩ := ih (fun z hz => grid z (List.mem_cons_of_mem _ hz))
    rcases classifies a.1 with ⟨q, use⟩ | ⟨q, use⟩
    · refine ⟨(q,k)::R, B, ?_, fun e => ?_⟩
      · simp only [List.map_cons, List.sum_cons, Nat.cast_add, mass] at mass_eq ⊢
        linarith
      · change (((if q.uses e then k else 0) + natEdgeLoad R e : ℕ) : ℝ) +
          (natEdgeLoad B e : ℝ) = 2*((if a.1.uses e then a.2 else 0) + edgeLoad F e)
        rw [Nat.cast_add,use]
        by_cases p : a.1.uses e = true <;> simp [p] <;> linarith [loads e]
    · refine ⟨R, (q,k)::B, ?_, fun e => ?_⟩
      · simp only [List.map_cons, List.sum_cons, Nat.cast_add, mass] at mass_eq ⊢
        linarith
      · change (natEdgeLoad R e : ℝ) +
          (((if q.uses e then k else 0) + natEdgeLoad B e : ℕ) : ℝ) =
          2*((if a.1.uses e then a.2 else 0) + edgeLoad F e)
        rw [Nat.cast_add,use]
        by_cases p : a.1.uses e = true <;> simp [p] <;> linarith [loads e]

private theorem natRows_valid {K : Network n m} (R : List (Path K × ℕ)) :
    Valid (G := K) (natEdgeLoad R) (R.map fun z => (z.1,(z.2 : ℝ))) := by
  refine ⟨?_, fun e => (edgeLoad_natRows R e).le⟩
  intro a ha
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
  exact Nat.cast_nonneg _

private theorem natRows_mass {K : Network n m} (R : List (Path K × ℕ)) :
    mass (R.map fun z => (z.1,(z.2 : ℝ))) = ((R.map Prod.snd).sum : ℝ) := by
  induction R with
  | nil => simp [mass]
  | cons a R ih =>
    change (a.2 : ℝ) + mass _ = _
    rw [ih]
    simp

/-- Equivalently, the rounding problem can be posed entirely on two
integer edge-capacity vectors with per-colour parity on the doubled graph. -/
theorem half_iff_colour_budgets (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) :
    GridMaximum G c 2 ↔
      ∃ red blue : Fin G.nE → ℕ, (∀ e, red e + blue e ≤ 2*c e) ∧
        InnerEuler (Clique.red G).network red ∧ InnerEuler (Clique.blue G).network blue ∧
        PreservesRealPacking G c red blue := by
  constructor
  · rintro ⟨F, valid, best, grid⟩
    obtain ⟨R, B, eq, loads⟩ := split_rows F grid
    refine ⟨natEdgeLoad (G := (Clique.red G).network) R, natEdgeLoad (G := (Clique.blue G).network) B, ?_, innerEuler_natEdgeLoad R,
      innerEuler_natEdgeLoad B, ?_⟩
    · intro e
      have le : (natEdgeLoad R e : ℝ) + (natEdgeLoad B e : ℝ) ≤ 2 * (c e : ℝ) := by
        rw [loads]
        linarith [valid.2 e]
      exact_mod_cast le
    · intro H hv
      refine ⟨_, _, natRows_valid R, natRows_valid B, ?_⟩
      rw [natRows_mass,natRows_mass,eq]
      linarith [best H hv]
  · rintro ⟨red, blue, budget, re, be, keep⟩
    exact half_of_colour_budgets hn hm budget re be keep

end Multiflow.DoubleClique.SameColourPacking
