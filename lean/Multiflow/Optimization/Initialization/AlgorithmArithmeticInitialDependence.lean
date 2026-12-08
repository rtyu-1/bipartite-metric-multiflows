import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhysical
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCG

/-! Exact row elimination for the physical LP restricted to a support.
The elimination table spans the surviving kernel and fixes every vector in
it. Hence a nonzero table row is a usable pivot direction, and a zero table
certifies that the columns in the support are independent. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical
open AlgorithmCertificate.LP AlgorithmArithmetic.Residue Matrix

private def touched {G : Instance} : Column G → List (Row G)
  | .arc a => (entries G a).map Prod.fst
  | .slack e => [.capacity e]

/-- Row indices occurring in an arc or slack column. This list may repeat a
row, but it never scans isolated supply vertices. -/
def relevantRows (G : Instance) : List (Row G) := (physicalColumns G).flatMap touched

theorem relevantRows_length (G : Instance) : (relevantRows G).length ≤ 39 * G.nE := by
  have bound (xs : List (Column G)) : (xs.flatMap touched).length ≤ 3 * xs.length := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      have hc : (touched c).length ≤ 3 := by cases c <;> simp [touched,entries]
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  calc
    _ ≤ 3 * Width G := bound _
    _ = _ := by rw [width_eq]; omega

theorem zero_entry_of_not_mem_relevantRows (G : Instance) (r : Row G)
    (h : r ∉ relevantRows G) (i : Fin (Width G)) :
    ((physicalColumns G).get i).entry r = 0 := by
  have off : r ∉ touched ((physicalColumns G).get i) := fun hr =>
    h (List.mem_flatMap.mpr ⟨_,List.get_mem _ i,hr⟩)
  cases eq : (physicalColumns G).get i with
  | arc a =>
    rw [eq] at off
    have h₁ : (Row.balance a.1 (tail G a) : Row G) ≠ r := fun hr => off (by simp [touched,entries,←hr])
    have h₂ : (Row.balance a.1 (head G a) : Row G) ≠ r := fun hr => off (by simp [touched,entries,←hr])
    have h₃ : (Row.capacity a.2.1 : Row G) ≠ r := fun hr => off (by simp [touched,entries,←hr])
    simp [Column.entry,coefficient,entries,h₁,h₂,h₃]
  | slack e =>
    rw [eq] at off
    cases r with
    | balance k v => rfl
    | capacity j =>
      have ne : e ≠ j := by intro he; exact off (by simp [touched,he])
      simp [Column.entry,ne]

namespace SupportElimination
variable {n : Nat}

abbrev Table (n : Nat) := Matrix (Fin n) (Fin n) ℚ

private def pivot (q : Vec n) := (List.finRange n).find? (fun i => decide (q i ≠ 0))

private theorem pivot_some {q : Vec n} {p : Fin n} (h : pivot q = some p) : q p ≠ 0 :=
  of_decide_eq_true (List.find?_some (p := fun i => decide (q i ≠ 0)) h)

private theorem pivot_none {q : Vec n} (h : pivot q = none) (i : Fin n) : q i = 0 := by
  have hi := (List.find?_eq_none.mp h) i (by simp)
  simpa using hi

/-- Charge dense dot products and at most n tests for the pivot scan. A
successful pivot also charges one inverse, n pivot-row scalings and the
multiply/subtract pair in each updated table cell. -/
private def eliminateWork (a : Vec n) (T : Table n) : AlgorithmArithmeticCG.Work (Table n) :=
  let products := Vector.ofFn (T *ᵥ a)
  let q : Vec n := fun i => products[i.val]
  let scan := 2 * n^2 + n
  match pivot q with
  | none => ⟨T,scan⟩
  | some p =>
    let inv := (q p)⁻¹
    let z := Vector.ofFn (inv • T p)
    let cells := Vector.ofFn fun i =>
      Vector.ofFn fun j : Fin n => T i j - q i * z[j.val]
    ⟨fun i j => cells[i.val][j.val],scan + 1 + n + 2 * n^2⟩

private def eliminate (a : Vec n) (T : Table n) := (eliminateWork a T).value

private theorem eliminateWork_le (a : Vec n) (T : Table n) :
    (eliminateWork a T).ops ≤ 4*n^2 + 2*n + 1 := by
  unfold eliminateWork
  dsimp only
  split <;> dsimp only <;> omega

private theorem eliminate_some (a : Vec n) (T : Table n) {p : Fin n}
    (h : pivot (T *ᵥ a) = some p) (i : Fin n) :
    eliminate a T i = T i - (T *ᵥ a) i • (((T *ᵥ a) p)⁻¹ • T p) := by
  funext j
  simp [eliminate,eliminateWork,h,Pi.sub_apply,Pi.smul_apply]

private theorem eliminate_kills (a : Vec n) (T : Table n) (i : Fin n) :
    eliminate a T i ⬝ᵥ a = 0 := by
  cases h : pivot (T *ᵥ a) with
  | none =>
    have hz := pivot_none h i
    simpa [eliminate,eliminateWork,h] using hz
  | some p =>
    have hp : (T *ᵥ a) p ≠ 0 := by simpa using pivot_some h
    rw [eliminate_some a T h,sub_dotProduct,smul_dotProduct,smul_dotProduct]
    change (T *ᵥ a) i - (T *ᵥ a) i * (((T *ᵥ a) p)⁻¹ * (T *ᵥ a) p) = 0
    simp [hp]

private theorem eliminate_preserves (a b : Vec n) (T : Table n)
    (ok : ∀ i, T i ⬝ᵥ b = 0) (i : Fin n) : eliminate a T i ⬝ᵥ b = 0 := by
  cases h : pivot (T *ᵥ a) with
  | none => simpa [eliminate,eliminateWork,h] using ok i
  | some p => rw [eliminate_some a T h,sub_dotProduct,smul_dotProduct,smul_dotProduct,ok,ok]; simp

private theorem eliminate_fixes (a w : Vec n) (T : Table n)
    (hk : w ⬝ᵥ a = 0) (fixed : w ᵥ* T = w) : w ᵥ* eliminate a T = w := by
  cases h : pivot (T *ᵥ a) with
  | none => simpa [eliminate,eliminateWork,h] using fixed
  | some p =>
    let z := ((T *ᵥ a) p)⁻¹ • T p
    funext j
    have col : (fun i => eliminate a T i j) =
        (fun i => T i j) - z j • (T *ᵥ a) := by
      funext i
      rw [eliminate_some a T h]
      change _ - (T *ᵥ a) i * z j = _ - z j * (T *ᵥ a) i
      rw [mul_comm ((T *ᵥ a) i)]
    change w ⬝ᵥ (fun i => eliminate a T i j) = w j
    rw [col,dotProduct_sub,dotProduct_smul,dotProduct_mulVec,fixed,hk,smul_zero,sub_zero]
    exact congrFun fixed j

def tableWork : List (Vec n) → AlgorithmArithmeticCG.Work (Table n)
  | [] => ⟨1,0⟩
  | a :: rows =>
    let prev := tableWork rows
    let next := eliminateWork a prev.value
    ⟨next.value, prev.ops + next.ops⟩

def table (rows : List (Vec n)) : Table n := (tableWork rows).value

theorem tableWork_le (rows : List (Vec n)) :
    (tableWork rows).ops ≤ rows.length * (4*n^2 + 2*n + 1) := by
  induction rows with
  | nil => simp [tableWork]
  | cons a rows ih =>
    simpa only [tableWork,List.length_cons,Nat.succ_mul] using
      Nat.add_le_add ih (eliminateWork_le a (table rows))

theorem table_kills (rows : List (Vec n)) (a : Vec n) (mem : a ∈ rows)
    (i : Fin n) : table rows i ⬝ᵥ a = 0 := by
  induction rows generalizing i with
  | nil => simp at mem
  | cons b tail ih =>
    change eliminate b (table tail) i ⬝ᵥ a = 0
    rcases List.mem_cons.mp mem with rfl | after
    · exact eliminate_kills ..
    · exact eliminate_preserves _ _ _ (fun k => ih after k) i

theorem table_fixes (rows : List (Vec n)) (w : Vec n)
    (ok : ∀ a ∈ rows, w ⬝ᵥ a = 0) : w ᵥ* table rows = w := by
  induction rows with
  | nil => exact Matrix.vecMul_one w
  | cons b tail ih =>
    exact eliminate_fixes _ _ _ (ok _ List.mem_cons_self)
      (ih fun a ha => ok _ (List.mem_cons_of_mem _ ha))

/-- In every nonzero surviving row slot, the corresponding column remains
a unit column. Thus all surviving table rows are linearly independent. -/
theorem table_survivor_column (rows : List (Vec n)) (j : Fin n)
    (nz : Nonzero (table rows j)) (i : Fin n) :
    table rows i j = if i = j then 1 else 0 := by
  induction rows generalizing i with
  | nil => exact Matrix.one_apply
  | cons a rows ih =>
    let T := table rows
    change Nonzero (eliminate a T j) at nz
    change eliminate a T i j = _
    cases h : pivot (T *ᵥ a) with
    | none =>
      have same : eliminate a T = T := by simp [eliminate,eliminateWork,h]
      rw [same] at nz ⊢
      exact ih nz i
    | some p =>
      have hp : (T *ᵥ a) p ≠ 0 := by simpa using pivot_some h
      have gone : eliminate a T p = 0 := by
        rw [eliminate_some a T h,smul_smul,mul_inv_cancel₀ hp,one_smul,sub_self]
      have diff : p ≠ j := by
        rintro rfl
        obtain ⟨k,hk⟩ := nz
        exact hk (congrFun gone k)
      have old : Nonzero (T j) := by
        by_cases hzero : Nonzero (T j)
        · exact hzero
        exfalso
        have zj : T j = 0 := funext fun k => by
          by_contra hk
          exact hzero ⟨k,hk⟩
        have qj : (T *ᵥ a) j = 0 := by change T j ⬝ᵥ a = 0; rw [zj,zero_dotProduct]
        have still : eliminate a T j = 0 := by
          rw [eliminate_some a T h,qj,zero_smul,sub_zero,zj]
        obtain ⟨k,hk⟩ := nz
        exact hk (congrFun still k)
      have unused : T p j = 0 := by simpa [diff] using ih old p
      rw [eliminate_some a T h]
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unused,mul_zero,sub_zero]
      exact ih old i

private def augmented (rows : List (Vec n)) (x : Vec n) : List (Vec n) :=
  rows ++ (((List.finRange n).filter fun i => decide (x i = 0)).map fun i => Pi.single i 1)

private theorem augmented_iff (rows : List (Vec n)) (x w : Vec n) :
    (∀ a ∈ augmented rows x, w ⬝ᵥ a = 0) ↔ (∀ a ∈ rows, w ⬝ᵥ a = 0) ∧ Included w x := by
  constructor
  · intro ok
    refine ⟨fun a ha => ok _ (List.mem_append_left _ ha),?_⟩
    intro i hi
    have eq := ok _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨by simp,decide_eq_true hi⟩,rfl⟩))
    simpa using eq
  · rintro ⟨hk,inc⟩ a ha
    rcases List.mem_append.mp ha with old | unit
    · exact hk a old
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp unit
      simpa using inc i (of_decide_eq_true (List.mem_filter.mp hi).2)

private def nonzeroRow (T : Table n) :=
  (List.finRange n).find? (fun i => decide (∃ j, T i j ≠ 0))

/-- In addition to the row eliminations, charge n comparisons to restrict
the support and at most n² comparisons to locate a surviving row. The input
rows are evaluated as stored coordinates. -/
def findDependencyWork (rows : List (Vec n)) (x : Vec n) :
    AlgorithmArithmeticCG.Work (Option (Vec n)) :=
  let T := tableWork (augmented rows x)
  ⟨(nonzeroRow T.value).map (fun i => T.value i), n + T.ops + n^2⟩

theorem findDependencyWork_le (rows : List (Vec n)) (x : Vec n) :
    (findDependencyWork rows x).ops ≤ n + (rows.length + n)*(4*n^2 + 2*n + 1) + n^2 := by
  have size : (augmented rows x).length ≤ rows.length + n := by
    simp only [augmented,List.length_append,List.length_map]
    exact Nat.add_le_add_left (by simpa using (List.length_filter_le
      (p := fun i => decide (x i = 0)) (l := List.finRange n))) _
  exact Nat.add_le_add_right (Nat.add_le_add_left
    ((tableWork_le _).trans (Nat.mul_le_mul_right _ size)) n) _

/-- Find a nonzero vector in the row kernel supported on the nonzero
coordinates of the supplied point. -/
def findDependency (rows : List (Vec n)) (x : Vec n) : Option (Vec n) :=
  (findDependencyWork rows x).value

theorem findDependency_some {rows : List (Vec n)} {x w : Vec n}
    (h : findDependency rows x = some w) :
    (∀ a ∈ rows, w ⬝ᵥ a = 0) ∧ Included w x ∧ Nonzero w := by
  let T := table (augmented rows x)
  change (nonzeroRow T).map (fun i => T i) = some w at h
  cases found : nonzeroRow T with
  | none => simp [found] at h
  | some i =>
    have eq : T i = w := by simpa [found] using h
    subst w
    have ok := (augmented_iff rows x (T i)).mp (fun a ha => table_kills _ a ha i)
    have nz : ∃ j, T i j ≠ 0 :=
      of_decide_eq_true (List.find?_some (p := fun i => decide (∃ j, T i j ≠ 0)) found)
    exact ⟨ok.1,ok.2,nz⟩

theorem findDependency_none {rows : List (Vec n)} {x : Vec n}
    (h : findDependency rows x = none) :
    ∀ w, (∀ a ∈ rows, w ⬝ᵥ a = 0) → Included w x → ¬Nonzero w := by
  let T := table (augmented rows x)
  change (nonzeroRow T).map (fun i => T i) = none at h
  intro w hk inc
  have fixed := table_fixes _ w ((augmented_iff rows x w).mpr ⟨hk,inc⟩)
  have no : nonzeroRow T = none := by simpa using h
  have zero : T = 0 := by
    funext i j
    have hi := List.find?_eq_none.mp no i (by simp)
    by_contra hn
    exact hi (decide_eq_true (show ∃ k, T i k ≠ 0 from ⟨j,hn⟩))
  change w ᵥ* T = w at fixed
  rw [zero,Matrix.vecMul_zero] at fixed
  rintro ⟨i,hi⟩
  exact hi (congrFun fixed.symm i)

end SupportElimination

open SupportElimination

private def storedPhysicalRows (G : Instance) : List (Vector ℚ (Width G)) :=
  (relevantRows G).map fun r => Vector.ofFn fun i => (((physicalColumns G).get i).entry r : ℚ)

/-- Store the touched physical rows as rational coefficient vectors. -/
def physicalRowVectors (G : Instance) : List (Vec (Width G)) :=
  (storedPhysicalRows G).map fun row i => row[i.val]

private theorem physicalRowVectors_eq (G : Instance) :
    physicalRowVectors G = (relevantRows G).map
      (fun r i => (((physicalColumns G).get i).entry r : ℚ)) := by
  simp [physicalRowVectors,storedPhysicalRows,List.map_map,Function.comp_def]

theorem physicalRowVectors_length_le (G : Instance) :
    (physicalRowVectors G).length ≤ 39*G.nE := by
  simpa only [physicalRowVectors_eq,List.length_map] using relevantRows_length G

theorem physicalRowVectors_iff (G : Instance) (w : Vec (Width G)) :
    (∀ a ∈ physicalRowVectors G, w ⬝ᵥ a = 0) ↔ kernel G w := by
  rw [physicalRowVectors_eq]
  constructor
  · intro ok r
    by_cases hr : r ∈ relevantRows G
    · have eq := ok _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
      simpa only [rowValue,dotProduct,mul_comm] using eq
    · apply Finset.sum_eq_zero
      intro i _
      rw [zero_entry_of_not_mem_relevantRows G r hr i,Int.cast_zero,zero_mul]
  · intro h a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    simpa only [dotProduct,rowValue,mul_comm] using h r

/-- Form the dense rows once, charging up to three integer additions for
the signed incidence sum in an arc entry. Indexing and the comparison of
graph labels follow the discrete-index convention of the arithmetic model. -/
def dependentDirectionWork (G : Instance) (x : Vec (Width G)) :
    AlgorithmArithmeticCG.Work (Option (Vec (Width G))) :=
  let rs := physicalRowVectors G
  let next := findDependencyWork rs x
  ⟨next.value,3 * rs.length * Width G + next.ops⟩

theorem dependentDirectionWork_le (G : Instance) (x : Vec (Width G)) :
    (dependentDirectionWork G x).ops ≤ 40000*(G.nE+1)^3 := by
  have size := physicalRowVectors_length_le G
  let n := Width G
  let r := (physicalRowVectors G).length
  calc
    _ ≤ 3*r*n + (n + (r+n)*(4*n^2 + 2*n + 1) + n^2) :=
      Nat.add_le_add_left (findDependencyWork_le _ _) _
    _ ≤ 3*(39*G.nE)*n + (n + (39*G.nE+n)*(4*n^2 + 2*n + 1) + n^2) := by
      gcongr
    _ ≤ 40000*(G.nE+1)^3 := by dsimp [n]; rw [width_eq]; ring_nf; omega

/-- Find a nonzero kernel direction supported on the nonzero columns of x. -/
def dependentDirection (G : Instance) (x : Vec (Width G)) : Option (Vec (Width G)) :=
  (dependentDirectionWork G x).value

theorem dependentDirection_some {G : Instance} {x w : Vec (Width G)}
    (h : dependentDirection G x = some w) : kernel G w ∧ Included w x ∧ Nonzero w :=
  let ⟨eqs,inc,nz⟩ := findDependency_some h
  ⟨(physicalRowVectors_iff G w).mp eqs,inc,nz⟩

theorem dependentDirection_none {G : Instance} {x : Vec (Width G)}
    (h : dependentDirection G x = none) :
    ∀ w, kernel G w → Included w x → ¬Nonzero w :=
  fun w hw => findDependency_none h w ((physicalRowVectors_iff G w).mpr hw)

theorem dependentDirection_none_iff {G : Instance} (x : Vec (Width G)) :
    dependentDirection G x = none ↔ ∀ w, kernel G w → Included w x → ¬Nonzero w := by
  refine ⟨dependentDirection_none, ?_⟩
  intro trivial
  cases found : dependentDirection G x with
  | none => rfl
  | some w =>
    obtain ⟨hw,inc,nz⟩ := dependentDirection_some found
    exact False.elim (trivial w hw inc nz)

end Multiflow.AlgorithmArithmetic.InitialBox.Physical
