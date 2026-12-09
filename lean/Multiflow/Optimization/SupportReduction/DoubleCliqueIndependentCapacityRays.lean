import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityRays
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialRowMinor

/-! Thin the path-incidence/doubled-slack representation to linearly
independent columns. There is one row per physical edge and no rows for
terminal quotas in the free weighted problem. -/
namespace Multiflow.DoubleClique.CapacityRays
open AlgorithmArithmetic.InitialBox AlgorithmArithmetic.InitialBox.Physical
open Matrix Finset GeneratorAssembly

variable {n m : ℕ} {G : Network n m}

def vec (r : Ray G) : Vec G.nE := fun e => r.column e

private def entry (rows : Pool G) (e : Fin G.nE) : Vec rows.length :=
  fun i => vec (rows.get i).1 e

private def equations (rows : Pool G) :=
  (List.finRange G.nE).map (entry rows)

private def system (rows : Pool G) : SupportReduction.System rows.length where
  feasible x := ∀ e, x ⬝ᵥ entry rows e = represented rows e
  null w := ∀ a ∈ equations rows, w ⬝ᵥ a = 0
  move x w t hx hw e := by
    have hk := hw _ (List.mem_map.mpr ⟨e,List.mem_finRange _,rfl⟩)
    change (x - t • w) ⬝ᵥ entry rows e = _
    rw [sub_dotProduct,smul_dotProduct,hk,smul_zero,sub_zero,hx]
  neg w hw a ha := by change (-w) ⬝ᵥ a = 0; simp [neg_dotProduct, hw a ha]
  find := SupportElimination.findDependency (equations rows)
  some_spec := SupportElimination.findDependency_some
  none_spec := SupportElimination.findDependency_none

private def startWeight (rows : Pool G) : Vec rows.length := fun i => (rows.get i).2

private theorem start_ok (rows : Pool G) : (system rows).feasible (startWeight rows) := by
  intro e
  rw [dotProduct, ← Fin.sum_ofFn]
  unfold represented
  conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn]
  rfl

private theorem independent_on (rows : Pool G) (x : Vec rows.length)
    (ind : ∀ w, (system rows).null w → Included w x → ¬ Nonzero w) :
    LinearIndependent ℚ (fun i : activeColumns x => vec (rows.get i.val).1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  let w : Vec rows.length := fun j => if h : j ∈ activeColumns x then c ⟨j,h⟩ else 0
  have inc : Included w x := by intro j hj; simp [w,activeColumns,hj]
  have ker : (system rows).null w := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    let term (j : activeColumns x) := c j * entry rows e j.val
    have restrict : w ⬝ᵥ entry rows e =
        ∑ j, if h : j ∈ activeColumns x then term ⟨j,h⟩ else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ activeColumns x <;> simp [w,hj,term]
    rw [restrict,←sum_attach_eq_sum_dite,←univ_eq_attach]
    simpa only [term,entry,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun eq e
  by_contra hi
  exact ind w ker inc ⟨i.val,by simpa only [w,dif_pos i.property] using hi⟩

private theorem active_sum {d : ℕ} (x z : Vec d) :
    (∑ i : Fin (activeColumns x).card, x ((activeColumns x).orderEmbOfFin rfl i) *
      z ((activeColumns x).orderEmbOfFin rfl i)) = x ⬝ᵥ z := by
  let s := activeColumns x
  let f := fun j => x j * z j
  calc
    _ = ∑ i : s, f i := (s.orderIsoOfFin rfl).toEquiv.sum_comp (fun i : s => f i)
    _ = ∑ i ∈ s, f i := (Finset.sum_subtype s (by simp) f).symm
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have h : x i = 0 := by simpa [s,activeColumns] using hi
      simp [f,h]

structure Independent (G : Network n m) (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) where
  size : ℕ
  ray : Fin size → Ray G
  weight : Vec size
  positive : ∀ i, 0 < weight i
  capacity : ∀ e, (∑ i, weight i * vec (ray i) e) = c e
  tight : ∀ i, (ray i).Tight l
  independent : LinearIndependent ℚ (fun i => vec (ray i))

theorem Independent.size_le {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ} (S : Independent G c l) :
    S.size ≤ G.nE := by
  simpa [Module.finrank_fintype_fun_eq_card] using S.independent.fintype_card_le_finrank

/-- Run Gaussian kernel search and minimum-ratio elimination on the finite
physical columns obtained from the actual input optimum. -/
def compress (c : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (valid : Feasible G c (interpret den ps)) (adm : Admissible G l)
    (opt : value (interpret den ps) = dualCost G c l) : Independent G c l := by
  let rows := pool c den ps
  let x := startWeight rows
  have nn (i) : 0 ≤ x i := pool_nonnegative c den ps valid _ (List.get_mem rows i)
  let out := SupportReduction.reduce (system rows) x (start_ok rows) nn
  let s := activeColumns out.point
  let index := s.orderEmbOfFin rfl
  have pos (i) : 0 < out.point (index i) :=
    lt_of_le_of_ne (out.nonnegative _) (Ne.symm (mem_filter.mp ((s.orderIsoOfFin rfl i).property)).2)
  exact {
    size := s.card
    ray := fun i => (rows.get (index i)).1
    weight := fun i => out.point (index i)
    positive := pos
    capacity := fun e => (active_sum out.point (entry rows e)).trans ((out.affine e).trans (represented_pool c den ps e))
    tight := fun i => positive_tight c den ps l valid adm opt _ (List.get_mem rows _) <|
      lt_of_le_of_ne (nn (index i)) fun h => (pos i).ne' (out.included _ h.symm)
    independent := (independent_on rows out.point out.independent).comp _ (s.orderIsoOfFin rfl).injective }

end Multiflow.DoubleClique.CapacityRays
