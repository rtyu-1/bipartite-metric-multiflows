import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityParityChart

/-! Adjoin one parity equation at a time. An odd coordinate becomes a pivot:
double its basis column and add it once to each of the other odd columns.
Every operation that decides a parity reads only a column of the graph's
incidence chart. -/
namespace Multiflow.DoubleClique.CapacityRays

open Matrix Finset
variable {d : ℕ}
private abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
private abbrev ZV (d : ℕ) := Fin d → ℤ

private def coeff (a : ZV d) (p j : Fin d) : ℤ := if j = p then 1 else a j % 2
private def pivotRow (a : ZV d) (p j : Fin d) : ℤ := (if p = j then 1 else 0) + coeff a p j
private def step (a : ZV d) (p : Fin d) : Square d := (1 : Square d).updateRow p (pivotRow a p)

private theorem step_det (a : ZV d) (p : Fin d) : (step a p).det = 2 := by
  have idsum : (∑ i, (pivotRow a p i) • (1 : Square d) i) = pivotRow a p := by
    funext j
    simp [Pi.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite]
  have h := Matrix.det_updateRow_sum (1 : Square d) p (pivotRow a p)
  rw [idsum] at h
  simpa [step, pivotRow, coeff] using h

private theorem entries (a : ZV d) (p i j : Fin d) : step a p i j =
    (if i = j then 1 else 0) + (if i = p then coeff a p j else 0) := by
  by_cases h : i = p <;> simp [step, updateRow_apply, pivotRow, one_apply, h]

private theorem row_step (a r : ZV d) (p j : Fin d) :
    (r ᵥ* step a p) j = r j + r p * coeff a p j := by
  simp [vecMul, dotProduct, entries, mul_add, mul_ite, sum_add_distrib]

private theorem even_step (a : ZV d) (p : Fin d) (odd : ¬ (2:ℤ) ∣ a p) (j : Fin d) :
    (2:ℤ) ∣ (a ᵥ* step a p) j := by
  rw [row_step]
  by_cases h : j = p
  · subst j
    simp [coeff, ←two_mul]
  · have hp : a p % 2 = 1 := by omega
    rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, Int.mul_emod]
    simp only [coeff,if_neg h,Int.emod_emod_of_dvd _ (dvd_refl 2),hp,one_mul]
    omega

private def other (a : ZV d) (p : Fin d) (y : ZV d) : ℤ :=
  ∑ j ∈ univ.erase p, coeff a p j * y j

private def divide (a : ZV d) (p : Fin d) (y : ZV d) : ZV d :=
  Function.update y p ((y p - other a p y)/2)

private theorem pivot_parity (a y : ZV d) (p : Fin d) (odd : ¬ (2:ℤ) ∣ a p)
    (valid : (2:ℤ) ∣ a ⬝ᵥ y) : (2:ℤ) ∣ y p - other a p y := by
  have eq : (∑ j, coeff a p j * y j) = y p + other a p y := by
    rw [←Finset.add_sum_erase univ _ (mem_univ p)]
    simp [coeff,other]
  have diff : (2:ℤ) ∣ ∑ j, (a j - coeff a p j) * y j := by
    apply dvd_sum
    intro j _
    apply dvd_mul_of_dvd_left
    by_cases h : j = p
    · subst j; simp only [coeff,if_true]; omega
    · simp only [coeff,if_neg h]; omega
  simp_rw [sub_mul] at diff
  rw [sum_sub_distrib, eq] at diff
  change (2:ℤ) ∣ ∑ j, a j * y j at valid
  omega

private theorem step_divide (a : ZV d) (p : Fin d) (odd : ¬ (2:ℤ) ∣ a p)
    (y : ZV d) (valid : (2:ℤ) ∣ a ⬝ᵥ y) : (step a p) *ᵥ (divide a p y) = y := by
  funext i
  by_cases h : i = p
  · subst i
    change (∑ j, step a p p j * divide a p y j) = _
    rw [← Finset.add_sum_erase univ _ (mem_univ p)]
    have tail : (∑ j ∈ univ.erase p, step a p p j * divide a p y j) = other a p y := by
      apply sum_congr rfl
      intro j hj
      have ne := (mem_erase.mp hj).1
      simp [entries, divide, ne,Ne.symm ne]
    rw [tail]
    have parity := pivot_parity a y p odd valid
    simp only [entries,if_true,coeff,one_add_one_eq_two,divide,Function.update_self]
    omega
  · change (∑ j, step a p i j * divide a p y j) = _
    simp [entries,h,ite_mul,divide]

private structure ChartFor (d : ℕ) (rows : List (ZV d)) where
  E : Square d
  encode : ZV d → ZV d
  restore : ∀ x, (∀ a ∈ rows, (2:ℤ) ∣ a ⬝ᵥ x) → E *ᵥ encode x = x
  nonsingular : E.det ≠ 0
  even : ∀ a ∈ rows, ∀ j, (2:ℤ) ∣ (a ᵥ* E) j

private def buildChart (rows : List (ZV d)) : ChartFor d rows :=
  match rows with
  | [] => ⟨1,id,fun x _ => by simp, by simp, by simp⟩
  | r :: rs =>
    let C := buildChart rs
    let a := r ᵥ* C.E
    match hit : (List.finRange d).find? (fun j => decide (¬ (2:ℤ) ∣ a j)) with
    | none =>
      have noOdd (j) : (2:ℤ) ∣ a j := by
        have h := List.find?_eq_none.mp hit j (List.mem_finRange j)
        by_contra hn
        exact h (decide_eq_true hn)
      ⟨C.E, C.encode, fun x hx => C.restore x (fun q hq => hx q (.tail _ hq)), C.nonsingular, by
        intro q hq j
        rcases List.mem_cons.mp hq with rfl | h
        · exact noOdd j
        · exact C.even _ h j⟩
    | some p =>
      have odd : ¬ (2:ℤ) ∣ a p := of_decide_eq_true (List.find?_some (p := fun j => decide (¬ (2:ℤ) ∣ a j)) hit)
      ⟨C.E * step a p, fun x => divide a p (C.encode x), by
        intro x hx
        have parent := C.restore x (fun q hq => hx q (.tail _ hq))
        have valid : (2:ℤ) ∣ a ⬝ᵥ C.encode x := by
          simpa only [a, ←Matrix.dotProduct_mulVec, parent] using hx r (.head _)
        rw [←Matrix.mulVec_mulVec,step_divide a p odd _ valid,parent],
       by rw [Matrix.det_mul,step_det]; exact mul_ne_zero C.nonsingular (by decide), by
        intro q hq j
        rw [← Matrix.vecMul_vecMul]
        rcases List.mem_cons.mp hq with rfl | h
        · exact even_step a p odd j
        · rw [row_step]
          exact dvd_add (C.even q h j) (dvd_mul_of_dvd_left (C.even q h p) _)⟩

/-- Construct the full-index lattice chart from the graph only. Parallel
edges retain distinct coordinates. A physical loop contributes twice. -/
def parityChart {n m : ℕ} (G : Network n m) : ParityChart G :=
  let vs := (List.finRange G.nV).filter fun v => decide (∀ t, v ≠ G.terminal t)
  let C := buildChart (vs.map (incidence G))
  ⟨C.E, C.encode, by
    intro x hx
    apply C.restore
    intro row mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact hx v (of_decide_eq_true (List.mem_filter.mp hv).2),
   C.nonsingular, by
    intro v ord j
    have hv : v ∈ vs := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ord⟩
    exact C.even (incidence G v) (List.mem_map.mpr ⟨v,hv,rfl⟩) j⟩

end Multiflow.DoubleClique.CapacityRays
