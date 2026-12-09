import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSupport
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialBasis
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjectedBasis
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Finset.Sort

/-! Choose independent original rows for a reduced support by eliminating
the transpose of the supported physical matrix once. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical
open Matrix AlgorithmCertificate.LP Submodule
variable {n k : Nat}

namespace RowSelection

/-- Arithmetic for elimination on the transposed candidate matrix and at most
one final rational zero test per entry. The supplied coordinate function is
evaluated once per entry when the input rows are materialized. -/
def independenceTestWork (v : Fin k → Vec n) : AlgorithmArithmeticCG.Work Bool :=
  let data := Vector.ofFn fun i : Fin k => Vector.ofFn (v i)
  let rows := (List.finRange n).map fun j (i : Fin k) => data[i.val][j.val]
  let work := SupportElimination.tableWork rows
  ⟨decide (∀ i j, work.value i j = 0), work.ops + k^2⟩

def testBudget (k n : Nat) := n * (4*k^2 + 2*k + 1) + k^2

theorem independenceTestWork_le (v : Fin k → Vec n) :
    (independenceTestWork v).ops ≤ testBudget k n := by
  let data := Vector.ofFn fun i : Fin k => Vector.ofFn (v i)
  let rows := (List.finRange n).map fun j (i : Fin k) => data[i.val][j.val]
  change (SupportElimination.tableWork rows).ops + k^2 ≤ _
  apply Nat.add_le_add_right
  simpa only [rows,List.length_map,List.length_finRange] using SupportElimination.tableWork_le rows

/-- The rows indexed by `Fin k` are independent precisely when the kernel
of the transposed system is zero. -/
def independenceTest (v : Fin k → Vec n) := (independenceTestWork v).value

theorem independenceTest_iff (v : Fin k → Vec n) :
    independenceTest v = true ↔ LinearIndependent ℚ v := by
  let constraints : List (Vec k) := (List.finRange n).map fun j i => v i j
  let T := SupportElimination.table constraints
  have ann (w : Vec k) :
      (∀ a ∈ constraints, w ⬝ᵥ a = 0) ↔ ∑ i, w i • v i = 0 := by
    constructor
    · intro h
      funext j
      have := h (fun i => v i j) (List.mem_map.mpr ⟨j,by simp,rfl⟩)
      simpa only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    · intro h a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      simpa only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun h j
  simp only [independenceTest,independenceTestWork,Vector.getElem_ofFn]
  change decide (∀ i j, T i j = 0) = true ↔ _
  rw [decide_eq_true_eq, Fintype.linearIndependent_iff]
  constructor
  · intro zero w heq j
    have fix := SupportElimination.table_fixes constraints w ((ann w).mpr heq)
    have z : T = 0 := by ext i l; exact zero i l
    change w ᵥ* T = w at fix
    rw [z, Matrix.vecMul_zero] at fix
    exact (congrFun fix j).symm
  · intro lin i
    exact lin (T i) ((ann _).mp fun a ha => SupportElimination.table_kills constraints a ha i)

abbrev family {α : Type} (v : α → Vec n) (rs : List α) := fun i => v (rs.get i)

private theorem family_cons {α : Type} (v : α → Vec n) (r : α) (rs : List α) :
    family v (r::rs) = Fin.cons (v r) (family v rs) := by
  funext i
  exact Fin.cases rfl (fun j => rfl) i

/-- A maximal independent subfamily spanning the supplied vectors. -/
structure RowBasis {α : Type} (v : α → Vec n) (rs : List α) where
  selected : List α
  independent : LinearIndependent ℚ (family v selected)
  spans : ∀ r ∈ rs, v r ∈ span ℚ (Set.range (family v selected))
  testOps : Nat
  budget : testOps ≤ rs.length * testBudget (n+1) n

private theorem add_test_le {α : Type} {v : α → Vec n} {rs : List α} (b : RowBasis v rs)
    (r : α) :
    b.testOps + (independenceTestWork (family v (r::b.selected))).ops ≤
      (r::rs).length * testBudget (n+1) n := by
  have rank : b.selected.length ≤ n := by
    simpa only [Fintype.card_fin, Module.finrank_pi] using b.independent.fintype_card_le_finrank
  have smaller : testBudget (r::b.selected).length n ≤ testBudget (n+1) n := by
    simp only [testBudget,List.length_cons]
    gcongr
  calc
    _ ≤ rs.length * testBudget (n+1) n + testBudget (n+1) n :=
      Nat.add_le_add b.budget ((independenceTestWork_le _).trans smaller)
    _ = _ := by rw [List.length_cons, Nat.add_mul, one_mul]

/-- Keep a candidate whenever exact elimination certifies independence. -/
def greedyRows {α : Type} (v : α → Vec n) : (rs : List α) → RowBasis v rs
  | [] => ⟨[], by
      change LinearIndependent ℚ (fun i : Fin 0 => v (([] : List α).get i))
      exact linearIndependent_empty_type, by simp, 0, by simp⟩
  | r::rs => by
    let b := greedyRows v rs
    let test := independenceTestWork (family v (r::b.selected))
    if h : test.value then
      refine ⟨r::b.selected, (independenceTest_iff _).mp h, ?_, b.testOps+test.ops,
        add_test_le b r⟩
      have sub : Set.range (family v b.selected) ⊆ Set.range (family v (r::b.selected)) := by
        rintro _ ⟨j,rfl⟩
        exact ⟨j.succ,rfl⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact subset_span ⟨⟨0,by simp⟩,rfl⟩
      · exact span_mono sub (b.spans a ha)
    else
      refine ⟨b.selected,b.independent,?_, b.testOps+test.ops, add_test_le b r⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · apply Classical.byContradiction
        intro outside
        apply h
        apply (independenceTest_iff _).mpr
        rw [family_cons]
        exact linearIndependent_fin_cons.mpr ⟨b.independent,outside⟩
      · exact b.spans a ha

end RowSelection

open RowSelection

private theorem mem_rows (G : Instance) (r : Row G) : r ∈ rows G := by
  cases r with
  | capacity e => simp [rows]
  | balance k v =>
    have hk : k ∈ Commodity.all := by rcases k with ⟨s,p⟩; cases s <;> cases p <;> decide
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨v,by simp,rfl⟩⟩)

private def supportedColumn {G : Instance} (v : Vec (Width G))
    (j : Fin (activeColumns v).card) :=
  (physicalColumns G).get ((activeColumns v).orderEmbOfFin rfl j)

private def restrictedRow {G : Instance} (v : Vec (Width G))
    (r : Row G) : Vec (activeColumns v).card :=
  fun i => ((supportedColumn v i).entry r : ℚ)

/-- Arithmetic of the row-by-row independence tests on the original list of
row labels. The one-elimination physical entry is `supportMinorWithWork`. -/
def supportRowTestOps (G : Instance) (v : Vec (Width G)) :=
  (greedyRows (restrictedRow v) (relevantRows G)).testOps

theorem supportRowTestOps_le (G : Instance) (v : Vec (Width G)) :
    supportRowTestOps G v ≤ 400000*(G.nE+1)^4 := by
  have cols : (activeColumns v).card ≤ 13 * G.nE := by
    simpa only [Finset.card_univ,Fintype.card_fin,width_eq] using
      Finset.card_le_card (Finset.subset_univ (activeColumns v))
  let p := (activeColumns v).card
  have step : testBudget (p+1) p ≤ testBudget (13*G.nE+1) (13*G.nE) := by
    change (activeColumns v).card ≤ 13 * G.nE at cols
    dsimp only [testBudget,p]
    gcongr
  calc
    _ ≤ (relevantRows G).length * testBudget (p+1) p :=
      (greedyRows (restrictedRow v) (relevantRows G)).budget
    _ ≤ (39*G.nE) * testBudget (13*G.nE+1) (13*G.nE) :=
      Nat.mul_le_mul (relevantRows_length G) step
    _ ≤ _ := by unfold testBudget; ring_nf; omega

private theorem rowCount {G : Instance} {p : Nat} (v : Vec (Width G))
    (ind : ∀ w, kernel G w → Included w v → ¬Nonzero w)
    (pick : Fin p → Row G) (lin : LinearIndependent ℚ (restrictedRow v ∘ pick))
    (spans : ∀ r ∈ relevantRows G, restrictedRow v r ∈ span ℚ (Set.range (restrictedRow v ∘ pick))) :
    p = (activeColumns v).card := by
  classical
  letI : Fintype (Row G) :=
    ⟨(rows G).toFinset,fun r => List.mem_toFinset.mpr (mem_rows G r)⟩
  let A : Matrix (Row G) (Fin (activeColumns v).card) ℚ := restrictedRow v
  have indep : LinearIndependent ℚ Aᵀ.row :=
    (linearIndependent_activeColumns v ind).comp _ ((activeColumns v).orderIsoOfFin rfl).injective
  have colRank : A.rank = (activeColumns v).card := by
    simpa only [Matrix.rank_transpose,Fintype.card_fin] using indep.rank_matrix (M:=Aᵀ)
  have same : span ℚ (Set.range A.row) = span ℚ (Set.range (restrictedRow v ∘ pick)) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨r,rfl⟩
      by_cases hr : r ∈ relevantRows G
      · exact spans r hr
      · have z : restrictedRow v r = 0 := by
          funext i
          change (((physicalColumns G).get _).entry r : ℚ) = 0
          rw [zero_entry_of_not_mem_relevantRows G r hr, Int.cast_zero]
        change restrictedRow v r ∈ _
        rw [z]
        exact zero_mem _
    · apply span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨pick i,rfl⟩
  apply Eq.trans _ colRank
  rw [Matrix.rank_eq_finrank_span_row, same, finrank_span_eq_card lin,
    Fintype.card_fin]

private theorem det_ne_of_independent_rows {p : Nat} (A : Matrix (Fin p) (Fin p) ℚ)
    (lin : LinearIndependent ℚ A.row) : A.det ≠ 0 := by
  intro hz
  have inj : Function.Injective Aᵀ.mulVec := Matrix.mulVec_injective_iff.mpr lin
  have ker : LinearMap.ker (Matrix.toLin' Aᵀ) = ⊥ := LinearMap.ker_eq_bot.mpr inj
  have bad := LinearMap.bot_lt_ker_of_det_eq_zero (f:=Matrix.toLin' Aᵀ)
    (by rw [LinearMap.det_toLin',det_transpose,hz])
  exact bad.ne' ker

private structure SelectedMinor {G : Instance} (v : Vec (Width G)) extends Minor G where
  rank_eq : rank = (activeColumns v).card
  column_eq : ∀ j, column j = supportedColumn v (Fin.cast rank_eq j)
  nonsingular : toMinor.matrix.det ≠ 0

/-- One scan of the physical support and one elimination on its transpose.
The graph indices and reads from stored row and column labels are free. -/
def minorSelectionBudget (m : Nat) := 90000*(m+1)^3

private theorem selected_columns {d a : Nat} (A : Matrix (Fin d) (Fin a) ℚ)
    (sel : ProjectedBasis.Result A (Function.Embedding.refl _)) :
    LinearIndependent ℚ sel.directions.col ∧
      ∀ j, A.col j ∈ span ℚ (Set.range sel.directions.col) := by
  constructor
  · apply Matrix.mulVec_injective_iff.mp
    exact (injective_iff_map_eq_zero sel.directions.mulVecLin).mpr sel.independent
  · intro j
    rw [← Matrix.range_mulVecLin]
    change ∃ z, sel.directions *ᵥ z = A.col j
    refine (sel.spans (A.col j)).mp ⟨Pi.single j 1, ?_⟩
    rw [A.mulVec_single_one]
    rfl

private def selectMinor {G : Instance} (v : Vec (Width G))
    (ind : ∀ w, kernel G w → Included w v → ¬Nonzero w) :
    AlgorithmArithmeticCG.BoundedWork (SelectedMinor v) (minorSelectionBudget G.nE) := by
  let support := activeColumns v
  let cols := (physicalColumns G).toArray
  let colLabels := Vector.ofFn (fun j : Fin support.card =>
    cols[(support.orderEmbOfFin rfl j).val]'(by simpa [cols] using (support.orderEmbOfFin rfl j).isLt))
  let col (j : Fin support.card) := colLabels[j.val]
  have col_eq (i) : col i = supportedColumn v i := by
    simp [col,colLabels,cols,support,supportedColumn]
  let rows := (relevantRows G).dedup
  let labels := rows.toArray
  let row (j : Fin rows.length) := labels[j.val]'(by simp [labels])
  have row_eq (j) : row j = rows.get j := by simp [row,labels]
  let A : Matrix (Fin support.card) (Fin rows.length) ℚ := fun i j => ((col i).entry (row j) : ℚ)
  let keep := Function.Embedding.refl (Fin support.card)
  let work := ProjectedBasis.selectWork A keep
  let D := work.value.directions
  let pick (i : Fin work.value.rank) := row (work.value.selected i)
  have entry (i j) : D i j = restrictedRow v (pick j) i := by
    exact (work.value.entry i j).trans (congrArg (fun c => (c.entry (pick j) : ℚ)) (col_eq i))
  have colfun : D.col = restrictedRow v ∘ pick := funext fun j => funext fun i => entry i j
  have spec := selected_columns A work.value
  have lin : LinearIndependent ℚ (restrictedRow v ∘ pick) := colfun ▸ spec.1
  have spans (r) (hr : r ∈ rows) : restrictedRow v r ∈ span ℚ (Set.range (restrictedRow v ∘ pick)) := by
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
    have hj' : A.col j = restrictedRow v r := by
      funext i
      change ((col i).entry (row j) : ℚ) = _
      rw [row_eq,hj,col_eq]; rfl
    exact hj' ▸ colfun ▸ spec.2 j
  have count := rowCount v ind pick lin (fun r hr => spans r (List.mem_dedup.mpr hr))
  let m : Minor G := ⟨support.card, fun i => pick (Fin.cast count.symm i), col⟩
  have nonsing : m.matrix.det ≠ 0 := by
    let C := m.matrix.map (Int.castRingHom ℚ)
    have rowsEq : C.row = (restrictedRow v ∘ pick) ∘ (finCongr count.symm) := by
      funext i j
      change ((col j).entry _ : ℚ) = _
      rw [col_eq]; rfl
    have full : LinearIndependent ℚ C.row := rowsEq.symm ▸ lin.comp _ (finCongr count.symm).injective
    intro hz
    apply det_ne_of_independent_rows C full
    change ((Int.castRingHom ℚ).mapMatrix m.matrix).det = 0
    rw [←RingHom.map_det,hz,map_zero]
  refine ⟨⟨m,rfl,col_eq,nonsing⟩, Width G + 3*support.card*rows.length + work.ops, ?_⟩
  have hw : support.card ≤ 13*G.nE := by
    simpa only [Finset.card_univ,Fintype.card_fin,width_eq] using
      Finset.card_le_card (Finset.subset_univ support)
  have hr : rows.length ≤ 39*G.nE :=
    (List.dedup_sublist (relevantRows G)).length_le.trans (relevantRows_length G)
  calc
    _ ≤ Width G + 3*support.card*rows.length +
      (support.card*(4*rows.length^2+2*rows.length+1)+rows.length^2) :=
        Nat.add_le_add_left (ProjectedBasis.selectWork_le A keep) _
    _ ≤ 13*G.nE + 3*(13*G.nE)*(39*G.nE) +
      ((13*G.nE)*(4*(39*G.nE)^2+2*(39*G.nE)+1)+(39*G.nE)^2) := by
        have := (width_eq G).le
        gcongr
    _ ≤ _ := by unfold minorSelectionBudget; ring_nf; omega

/-- The nonzero physical columns and a matching family of independent rows. -/
def supportMinorOfIndependent {G : Instance} (v : Vec (Width G))
    (ind : ∀ w, kernel G w → Included w v → ¬Nonzero w) : Minor G :=
  (selectMinor v ind).value.toMinor

theorem supportMinorOfIndependent_det_ne_zero {G : Instance} (v : Vec (Width G))
    (ind : ∀ w, kernel G w → Included w v → ¬Nonzero w) :
    (supportMinorOfIndependent v ind).matrix.det ≠ 0 := (selectMinor v ind).value.nonsingular

def ReducedSupport.supportMinorWithWork {G : Instance} {x : Vec (Width G)} (b : ReducedSupport G x) :
    AlgorithmArithmeticCG.BoundedWork (Minor G) (minorSelectionBudget G.nE) :=
  let run := selectMinor b.point b.independent
  ⟨run.value.toMinor,run.ops,run.ops_le⟩

def ReducedSupport.supportMinor {G : Instance} {x : Vec (Width G)} (b : ReducedSupport G x) :
    Minor G := b.supportMinorWithWork.value

@[simp] theorem ReducedSupport.supportMinor_rank {G : Instance} {x : Vec (Width G)}
    (b : ReducedSupport G x) : b.supportMinor.rank = (activeColumns b.point).card := rfl

theorem ReducedSupport.supportMinor_column {G : Instance} {x : Vec (Width G)}
    (b : ReducedSupport G x) (j : Fin b.supportMinor.rank) :
    b.supportMinor.column j =
      (physicalColumns G).get ((activeColumns b.point).orderEmbOfFin rfl j) :=
  (selectMinor b.point b.independent).value.column_eq j

theorem ReducedSupport.supportMinor_det_ne_zero {G : Instance} {x : Vec (Width G)}
    (b : ReducedSupport G x) : b.supportMinor.matrix.det ≠ 0 :=
  supportMinorOfIndependent_det_ne_zero b.point b.independent

/-- A signed vector whose supported columns have trivial kernel also has a
nonsingular physical minor, with exactly those columns and no positivity assumption. -/
theorem exists_independent_minor (G : Instance) (v : Vec (Width G))
    (indep : ∀ z, Included z v → kernel G z → z = 0) :
    ∃ m : Minor G, ∃ σ : Fin m.rank ↪ Fin (Width G),
      (∀ j, m.column j = (physicalColumns G).get (σ j)) ∧
      (∀ i, v i ≠ 0 → i ∈ Set.range σ) ∧ m.matrix.det ≠ 0 := by
  have ind : ∀ w, kernel G w → Included w v → ¬Nonzero w := by
    rintro w hw inc ⟨i,hi⟩
    exact hi (congrFun (indep w inc hw) i)
  let s := activeColumns v
  refine ⟨supportMinorOfIndependent v ind, (s.orderEmbOfFin rfl).toEmbedding, (selectMinor v ind).value.column_eq, ?_,
    supportMinorOfIndependent_det_ne_zero v ind⟩
  intro i hi
  change i ∈ Set.range (s.orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩

end Multiflow.AlgorithmArithmetic.InitialBox.Physical
