import Multiflow.Optimization.Pricing.DoubleCliqueMeasuredCapacityBasis

/-! The capacity fallback completes its reduced basis by testing every physical
axis, including slack directions that already lie in the current span. -/
namespace Multiflow.DoubleClique.BasisCompletionExecution

open GeneratorAssembly CapacityRays
open private positiveRows positive_rep from Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
open private appendSlack asPhysical Filled.basis Filled.spans oneSlack fillAxes from Multiflow.Optimization.Pricing.DoubleCliqueMeasuredCapacityBasis
open private Position Position.inside Position.outside locate from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private full_of_axes from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityBasis

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

structure Site (G : Network n m) where
  basis : SupportPivot.Basis G
  edge : Fin G.nE

def Site.charge (s : Site G) : ℕ := (locate s.basis (.slack s.edge)).2

/-- Track the new basis after each actual membership test before advancing
to the next edge. The returned basis and the sites use the same run. -/
def run (B : BasisPool G c l) : List (Fin G.nE) → BasisPool G c l × List (Site G)
  | [] => (B,[])
  | e::es =>
    let next := oneSlack B e
    let rest := run (Filled.basis next.value) es
    (rest.1,⟨asPhysical B,e⟩ :: rest.2)

theorem run_spec (B : BasisPool G c l) (es : List (Fin G.nE)) :
    (run B es).1 = Filled.basis (fillAxes B es).value ∧
      (run B es).2.map Site.edge = es ∧
      ((run B es).2.map Site.charge).sum = (fillAxes B es).ops := by
  induction es generalizing B with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e es ih =>
    let next := Filled.basis (oneSlack B e).value
    obtain ⟨basis,edges,cost⟩ := ih next
    exact ⟨basis,congrArg (List.cons e) edges,congrArg ((locate (asPhysical B) (.slack e)).2 + ·) cost⟩

private theorem one_weight (P : ℚ → Prop) (zero : P 0) (B : BasisPool G c l) (e : Fin G.nE)
    (stored : ∀ i, P (B.weight i)) : ∀ i, P ((Filled.basis (oneSlack B e).value).weight i) := by
  dsimp only [oneSlack]
  cases h : (locate (asPhysical B) (.slack e)).1 with
  | inside a proof => exact stored
  | outside proof =>
    intro i
    change P ((Vector.ofFn (Fin.cons (0:ℚ) B.weight))[i])
    simp only [Fin.getElem_fin,Vector.getElem_ofFn]
    refine Fin.cases (motive:=fun j : Fin (B.size+1) => P (Fin.cons (α:=fun _ : Fin (B.size+1) => ℚ) 0 B.weight j)) ?_ (fun j => ?_) i
    · simpa using zero
    · simpa using stored j

/-- Completion only adds zero weights. All copied weights in every
tested and returned basis inherit any bound holding for the input basis. -/
theorem carried (P : ℚ → Prop) (zero : P 0) (B : BasisPool G c l) (es : List (Fin G.nE))
    (stored : ∀ i, P (B.weight i)) :
    (∀ s∈(run B es).2, ∀ i, P (s.basis.weight i)) ∧ ∀ i, P ((run B es).1.weight i) := by
  induction es generalizing B with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim,stored⟩
  | cons e es ih =>
    obtain ⟨prior,last⟩ := ih _ (one_weight P zero B e stored)
    refine ⟨?_,last⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact stored
    · exact prior s hs

private def positive (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G)
    (valid : Feasible G c (interpret d ps)) :=
  let rows := pool c d ps
  SupportPivot.solve (positiveRows rows)
    (fun z h => pool_nonnegative c d ps valid z (List.mem_filter.mp h).1)

/-- Precisely the positive path and slack rays selected by the insertion
pass form the initial basis of the subsequent completion scan. -/
def starting (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret d ps)) (adm : Admissible G l)
    (opt : value (interpret d ps) = dualCost G c l) : BasisPool G c l := by
  let reduced := positive c d ps valid
  let b := reduced.basis
  refine ⟨b.size,b.ray,b.weight,b.nonnegative,?_,?_,b.independent⟩
  · intro e
    exact (reduced.rep e).trans ((positive_rep _ (pool_nonnegative c d ps valid) e).trans
      (represented_pool c d ps e))
  · intro i _
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp (reduced.source i)
    rw [←eq]
    exact positive_tight c d ps l valid adm opt z (List.mem_filter.mp hz).1
      (of_decide_eq_true (List.mem_filter.mp hz).2)

def sites (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret d ps)) (adm : Admissible G l)
    (opt : value (interpret d ps) = dualCost G c l) :=
  (run (starting c d ps l valid adm opt) (List.finRange G.nE)).2

/-- Every edge is tested once in physical order. The summed cost is the
completion portion of the production frame-setup counter. The returned
rays and their weights come from the final state of this same sequence. -/
theorem measured (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret d ps)) (adm : Admissible G l)
    (opt : value (interpret d ps) = dualCost G c l) :
    let B := starting c d ps l valid adm opt
    let out := run B (List.finRange G.nE)
    let real := measuredBasis c d ps l valid adm opt
    out.2.map Site.edge = List.finRange G.nE ∧
      real.ops = ps.length+G.nE*(ps.length*(G.nE+3)+4)+(pool c d ps).length+
        (positive c d ps valid).ops+(out.2.map Site.charge).sum ∧
      ∃ idx : Fin G.nE ≃ Fin out.1.size, (∀ i, real.value.ray i = out.1.ray (idx i)) ∧
        (∀ i, real.value.weight i = out.1.weight (idx i)) := by
  let B := starting c d ps l valid adm opt
  let es := List.finRange G.nE
  let actual := fillAxes B es
  let P := Filled.basis actual.value
  have result := run_spec B es
  dsimp only
  refine ⟨result.2.1,?_,?_⟩
  · rw [result.2.2]; rfl
  · rw [result.1]
    let idx : Fin G.nE ≃ Fin P.size := finCongr
      (full_of_axes P (fun e => Filled.spans actual.value e (List.mem_finRange e))).symm
    exact ⟨idx,fun _ => rfl,fun _ => rfl⟩

end Multiflow.DoubleClique.BasisCompletionExecution
