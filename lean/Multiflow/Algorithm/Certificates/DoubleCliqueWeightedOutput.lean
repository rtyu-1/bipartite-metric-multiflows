import Multiflow.Algorithm.PathRecovery.DoubleCliquePositiveCounts

/-! Scale each output coefficient and discard zero counts in the same pass.
No generator or path is expanded into its integer multiplicity. -/
namespace Multiflow.DoubleClique.GeneratorAssembly.WeightedOutput
variable {n m : ℕ} {G : Network n m}

def scale (a : ℕ) : Counts G → Counts G × ℕ
  | [] => ([],0)
  | x::xs =>
    let b := a*x.2
    let rest := scale a xs
    (if 0<b then (x.1,b)::rest.1 else rest.1,rest.2+2)

theorem scale_spec (a : ℕ) (xs : Counts G) :
    (scale a xs).1=RawPaths.positiveCounts (multiply a xs) ∧
    (scale a xs).2=2*xs.length := by
  induction xs with
  | nil => simp [scale,multiply,RawPaths.positiveCounts]
  | cons x xs ih =>
    simp only [scale, List.length_cons,Nat.mul_succ,ih.1,ih.2,multiply,RawPaths.positiveCounts,
      List.map_cons,List.filter_cons]
    by_cases h : 0<a*x.2 <;> simp [h]

def join {α : Type*} (weight : α → ℕ) (stock : α → Counts G) :
    List α → Counts G × ℕ
  | [] => ([],0)
  | a::as =>
    let first := scale (weight a) (stock a)
    let tail := join weight stock as
    (first.1++tail.1,first.2+tail.2)

theorem join_spec {α : Type*} (weight : α → ℕ) (stock : α → Counts G) (xs : List α) :
    let raw := xs.flatMap fun x => multiply (weight x) (stock x)
    (join weight stock xs).1=RawPaths.positiveCounts raw ∧ (join weight stock xs).2=2*raw.length := by
  induction xs with
  | nil => simp [join,RawPaths.positiveCounts]
  | cons x xs ih =>
    have first := scale_spec (weight x) (stock x)
    simp only [List.flatMap_cons,join,first.1,first.2,ih.1,ih.2,RawPaths.positiveCounts,
      List.filter_append,List.length_append,multiply,List.length_map,Nat.mul_add,and_self]

end Multiflow.DoubleClique.GeneratorAssembly.WeightedOutput
