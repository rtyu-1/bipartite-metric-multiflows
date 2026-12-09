import Multiflow.Optimization.SupportReduction.DoubleCliqueIndependentCapacityRays

/-! Complete independent tight capacity rays by testing the doubled slack
axes, assigning weight zero to every accepted extension. -/
namespace Multiflow.DoubleClique.CapacityRays
open AlgorithmArithmetic.InitialBox AlgorithmArithmetic.InitialBox.Physical
open Matrix Finset Submodule
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

structure BasisPool (G : Network n m) (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) where
  size : ℕ
  ray : Fin size → Ray G
  weight : Vec size
  nn : ∀ i, 0 ≤ weight i
  capacity : ∀ e, (∑ i, weight i * vec (ray i) e) = c e
  tight : ∀ i, 0 < weight i → (ray i).Tight l
  independent : LinearIndependent ℚ (fun i => vec (ray i))

def BasisPool.space (B : BasisPool G c l) := span ℚ (Set.range (fun i => vec (B.ray i)))

private structure Added (B : BasisPool G c l) (g : Ray G) where
  basis : BasisPool G c l
  old : B.space ≤ basis.space
  mem : vec g ∈ basis.space

private def add (B : BasisPool G c l) (g : Ray G) : Added B g := by
  let family := fun i => vec (B.ray i)
  let w : Fin (B.size+1) → Vec G.nE := Fin.cons (vec g) family
  if h : RowSelection.independenceTest w then
    let ray' : Fin (B.size+1) → Ray G := Fin.cons g B.ray
    have v : (fun i => vec (ray' i)) = w := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    let C : BasisPool G c l := {
      size := B.size + 1
      ray := ray'
      weight := Fin.cons 0 B.weight
      nn := fun i => Fin.cases (le_refl (0:ℚ)) B.nn i
      capacity := fun e => by rw [Fin.sum_univ_succ]; simpa [ray'] using B.capacity e
      tight := fun i => Fin.cases (by simp : 0 < (0:ℚ) → g.Tight l) B.tight i
      independent := v ▸ (RowSelection.independenceTest_iff w).mp h }
    refine ⟨C,span_mono ?_,subset_span ⟨0,rfl⟩⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,rfl⟩
  else
    refine ⟨B,le_rfl,?_⟩
    by_contra outside
    exact h ((RowSelection.independenceTest_iff w).mpr (linearIndependent_fin_cons.mpr ⟨B.independent,outside⟩))

private structure Extension (B : BasisPool G c l) (es : List (Fin G.nE)) where
  basis : BasisPool G c l
  old : B.space ≤ basis.space
  spans : ∀ e ∈ es, vec (Ray.slack e) ∈ basis.space

private def extend (B : BasisPool G c l) : (es : List (Fin G.nE)) → Extension B es
  | [] => ⟨B,le_rfl,by simp⟩
  | e::es =>
    let nxt := add B (.slack e)
    let out := extend nxt.basis es
    ⟨out.basis,nxt.old.trans out.old,fun j hj =>
      (List.mem_cons.mp hj).elim (fun eq => eq.symm ▸ out.old nxt.mem) (out.spans j)⟩

private theorem full_of_axes (B : BasisPool G c l) (axes : ∀ e, vec (Ray.slack e) ∈ B.space) :
    B.size = G.nE := by
  have full : B.space = ⊤ := by
    apply eq_top_iff.mpr
    intro w _
    have eq : w = ∑ e, (w e / 2) • vec (Ray.slack (G:=G) e) := by
      funext i
      simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vec,Ray.column,mul_ite]
    rw [eq]
    apply B.space.sum_mem
    exact fun e _ => B.space.smul_mem _ (axes e)
  have rank := finrank_span_eq_card B.independent
  change Module.finrank ℚ B.space = _ at rank
  rw [full] at rank
  simpa [Module.finrank_fintype_fun_eq_card] using rank.symm

/-- A square physical basis on precisely the original edge rows. -/
structure FullBasis (G : Network n m) (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) where
  ray : Fin G.nE → Ray G
  weight : Vec G.nE
  nn : ∀ i, 0 ≤ weight i
  capacity : ∀ e, (∑ i, weight i * vec (ray i) e) = c e
  tight : ∀ i, 0 < weight i → (ray i).Tight l
  independent : LinearIndependent ℚ (fun i => vec (ray i))

def complete (b : Independent G c l) : FullBasis G c l := by
  let B : BasisPool G c l := ⟨b.size,b.ray,b.weight,fun i => (b.positive i).le,b.capacity,
    fun i _ => b.tight i,b.independent⟩
  let out := extend B (List.finRange G.nE)
  let P := out.basis
  let T : Fin G.nE ≃ Fin P.size := Fin.castOrderIso
    (full_of_axes P (fun j => out.spans j (List.mem_finRange j))).symm
  refine ⟨fun i => P.ray (T i),fun i => P.weight (T i),fun i => P.nn (T i),?_,
    fun i => P.tight (T i), P.independent.comp _ T.injective⟩
  intro e
  exact (T.sum_comp (fun i => P.weight i * vec (P.ray i) e)).trans (P.capacity e)

end Multiflow.DoubleClique.CapacityRays
