import Multiflow.Results.Unweighted.DoubleCliqueHiraiTransfer
import Multiflow.Model.Duality.DoubleCliquePrice
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! On the two unit edges red₀–blue₀–red₁, with the other three labels
isolated, a weighted optimal stock consists of the two cross-colour edges.
Its same-colour projection is empty. The unweighted optimum is the unit
path between the two red terminals through the blue terminal. -/
namespace Multiflow.DoubleClique.UnweightedProjectionExample

abbrev red (i : Fin 3) : Terminal 3 3 := .inl i
abbrev blue : Terminal 3 3 := .inr 0

private def site : Terminal 3 3 → Fin 6
  | .inl i => ⟨i.val, by omega⟩
  | .inr i => ⟨3 + i.val, by omega⟩

private def ends : Fin 2 → Fin 6 × Fin 6 := ![(0,3), (3,1)]

def graph : Network 3 3 where
  nV := 6
  nE := 2
  edge := ends
  terminal := site
  terminal_injective := by
    change ∀ a b : Terminal 3 3, site a = site b → a = b
    decide

def capacity (_ : Fin graph.nE) : ℕ := 1

theorem innerEuler : InnerEuler graph capacity := by
  intro v away
  have all : ∀ x : Fin 6, ∃ t : Terminal 3 3, x = site t := by decide
  obtain ⟨t,h⟩ := all v
  exact (away t h).elim

private def link (s t : Terminal 3 3) (e : Fin graph.nE) (ne : s ≠ t)
    (joins : graph.Joins e (graph.terminal s) (graph.terminal t)) : Route graph where
  src := s
  dst := t
  distinct := ne
  steps := [(e, graph.terminal t)]
  walksTo := ⟨joins,rfl⟩
  simple := by simpa using fun eq => ne (graph.terminal_injective eq)
  interior := by simp

private def first := link (red 0) blue (0 : Fin 2) (by decide) (Or.inl rfl)
private def second := link blue (red 1) (1 : Fin 2) (by decide) (Or.inl rfl)

noncomputable def weighted : Stock graph := [(first,1),(second,1)]

theorem integral : OnGrid 1 weighted := by
  intro x hx
  simp only [weighted,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;> exact ⟨1, by norm_num⟩

theorem weighted_value : value weighted = 2 := by
  norm_num [value,weighted,first,second,link,dist]

private theorem feasible : Feasible graph capacity weighted := by
  constructor
  · intro x hx
    simp only [weighted,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · intro e
    fin_cases e <;> norm_num [load,weighted,first,second,link,Route.uses,capacity]

private def labels : Fin 6 → Terminal 3 3 := ![red 0,red 1,red 2,blue,.inr 1,.inr 2]

private theorem prices : Admissible graph (fun _ => 1) := by
  apply admissible_of_potentials _ (by simp) (fun t v => (dist t (labels v) : ℝ))
  · intro t e u v joins
    rw [sub_le_iff_le_add]
    have edge : ∀ (t : Terminal 3 3) (e : Fin 2), dist t (labels (ends e).2) ≤ 1+dist t (labels (ends e).1) ∧
        dist t (labels (ends e).1) ≤ 1+dist t (labels (ends e).2) := by decide
    rcases joins with h | h
    · have bound := (edge t e).1
      rw [show ends e=(u,v) from h] at bound
      exact_mod_cast bound
    · have bound := (edge t e).2
      rw [show ends e=(v,u) from h] at bound
      exact_mod_cast bound
  · intro s t
    rw [le_sub_iff_add_le]
    have pins : ∀ s t : Terminal 3 3, dist s t + dist s (labels (site s)) ≤ dist s (labels (site t)) := by decide
    exact_mod_cast pins s t

theorem optimal : Optimal graph capacity weighted := by
  apply optimal_of_dual prices feasible
  rw [weighted_value]
  norm_num [dualCost,capacity,graph]

theorem smooth_optimal : HiraiPaths.SmoothOptimal capacity (HiraiPaths.includeStock weighted) :=
  HiraiPaths.smoothOptimal_of_optimal (by decide) (by decide) optimal

theorem projection_empty : HiraiPaths.project (HiraiPaths.includeStock weighted) = [] := by rfl

private def throughBlue : SameColourPacking.Path graph where
  src := red 0
  dst := red 1
  distinct := by decide
  same := by decide
  steps := ([(0,3),(1,1)] : List (Fin 2 × Fin 6))
  walksTo := ⟨Or.inl rfl,Or.inl rfl,rfl⟩
  simple := by decide

noncomputable def unweighted : SameColourPacking.Packing graph := [(throughBlue,1)]

theorem unweighted_valid : SameColourPacking.Valid capacity unweighted := by
  constructor
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    norm_num
  · intro e
    fin_cases e <;> norm_num [SameColourPacking.edgeLoad,unweighted,throughBlue,SameColourPacking.Path.uses,capacity]

theorem unweighted_value : SameColourPacking.mass unweighted = 1 := by simp [SameColourPacking.mass,unweighted]

open private HiraiPaths.includeSame HiraiPaths.same_load from Multiflow.Results.Unweighted.DoubleCliqueHiraiTransfer

theorem unweighted_best (H : SameColourPacking.Packing graph) (valid : SameColourPacking.Valid capacity H) :
    SameColourPacking.mass H ≤ SameColourPacking.mass unweighted := by
  let R := HiraiPaths.includeSame H
  have nn : ∀ a ∈ R, 0 ≤ a.2 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact valid.1 b hb
  have rv : HiraiPaths.Valid capacity R :=
    ⟨nn, fun e => (HiraiPaths.same_load H e).trans_le (valid.2 e)⟩
  have same (J : SameColourPacking.Packing graph) :
      HiraiPaths.pathValue dist (HiraiPaths.includeSame J) = 2*SameColourPacking.mass J := by
    induction J with
    | nil => simp [HiraiPaths.includeSame,HiraiPaths.pathValue,SameColourPacking.mass]
    | cons a J ih =>
      change (dist a.1.src a.1.dst : ℝ)*a.2 + HiraiPaths.pathValue dist (HiraiPaths.includeSame J) =
        2*(a.2 + SameColourPacking.mass J)
      rw [a.1.same,ih]
      push_cast
      ring
  have bound := (HiraiPaths.cutStock_value R nn).trans (optimal.2 _ (HiraiPaths.cutStock_valid rv))
  change HiraiPaths.pathValue dist (HiraiPaths.includeSame H) ≤ value weighted at bound
  rw [same,weighted_value] at bound
  rw [unweighted_value]
  linarith

/-- Keeping just the same-colour rows of this integral weighted maximizer
strictly loses against the optimal same-colour packing on the same network. -/
theorem projection_loses :
    SameColourPacking.mass (HiraiPaths.project (HiraiPaths.includeStock weighted)) <
      SameColourPacking.mass unweighted := by
  rw [projection_empty,unweighted_value]
  norm_num [SameColourPacking.mass]

end Multiflow.DoubleClique.UnweightedProjectionExample
