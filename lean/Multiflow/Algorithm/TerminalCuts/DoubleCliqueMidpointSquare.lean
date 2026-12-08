import Multiflow.Existence.Splitting.DoubleCliqueNoSleeves

/-! A constant midpoint uses only two pooled labels on each side.
Its integral rounding reduces to the single four-terminal square. -/
namespace Multiflow.DoubleClique.NoSleeves
open Island CutParity
variable {n m : ℕ} {G : Network n m}

private def bank {k : ℕ} (a i : Fin k) : Fin 2 := if i = a then 0 else 1
private def squareTag (a : Fin n) (b : Fin m) : Terminal n m → Terminal 2 2 :=
  Sum.map (bank a) (bank b)

private theorem square_metric (a : Fin n) (b : Fin m) (s t : Terminal n m)
    (different : squareTag a b s ≠ squareTag a b t) :
    dist (squareTag a b s) (squareTag a b t) = dist s t := by
  have ne : s ≠ t := fun h => different (congrArg _ h)
  cases s <;> cases t <;> simp_all [squareTag,dist]

/-- For a monochromatic geodesic the two roots lie in distinct owner
banks. Opposite colors have different pooled labels automatically. -/
private theorem square_separates (a : Fin n) (b : Fin m) (s t : Terminal n m) (ne : s ≠ t)
    (interval : siteDist (natural s) (.midpoint a b) + siteDist (.midpoint a b) (natural t) =
      siteDist (natural s) (natural t)) : squareTag a b s ≠ squareTag a b t := by
  cases s with
  | inl i =>
    cases t with
    | inr j => simp [squareTag]
    | inl j =>
      by_cases hi : i = a <;> by_cases hj : j = a <;>
        simp_all [squareTag,bank,natural,siteDist,leftPrice,rightPrice,eq_comm]
  | inr i =>
    cases t with
    | inl j => simp [squareTag]
    | inr j =>
      by_cases hi : i = b <;> by_cases hj : j = b <;>
        simp_all [squareTag,bank,natural,siteDist,leftPrice,rightPrice,eq_comm]

theorem midpoint_square (square : EulerBound 2 2 1) (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (dual : PinnedDuality G) (nd : NoDirect c) (f : Pinned G) (hf : f ∈ minimizers G c)
    (a : Fin n) (b : Fin m) (allMid : ∀ v, Ordinary G v → f.val v = .midpoint a b) :
    GridOpt G c 1 := by
  obtain ⟨_,_,F,opt,_⟩ := all_minimizers_price c dual
  have tight := tight_at_minimizer c dual opt hf
  let tag := squareTag a b
  apply Pooling.gridOpt_of_separated_optimum tag (square_metric a b) F opt _
    (square (Pooling.network G tag) c (Pooling.innerEuler G tag c even))
  intro x mem pos
  exact square_separates a b _ _ x.1.distinct
    (positive_midpoint_interval c nd f a b allMid opt.1 tight mem pos)

end Multiflow.DoubleClique.NoSleeves
