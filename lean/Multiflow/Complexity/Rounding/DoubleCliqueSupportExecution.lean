import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! The compact path encoder calls the direction search once at each
support, including the terminal support where the search returns none.
Record the inputs and results in execution order, using the same callback
and the same pivot as the encoder. -/
namespace Multiflow.DoubleClique.SupportExecution

open Multiflow.AlgorithmArithmetic.InitialBox
open Multiflow.AlgorithmArithmetic.InitialBox.Physical
open Multiflow.AlgorithmArithmeticCG (BoundedWork)
open private unpackAnd from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private sys rows from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisWeights

variable {E n : ℕ}

structure Search (n : ℕ) where
  point : Vec n
  direction : Option (Vec n)

private def calls (S : SupportReduction.System n) (cap : ℕ)
    (find : Vec n → BoundedWork (Option (Vec n)) cap)
    (agree : ∀ x, (find x).value = S.find x)
    (x : Vec n) (hx : S.feasible x) (nn : ∀ i, 0 ≤ x i) : List (Search n) :=
  match found : (find x).value with
  | none => [⟨x, none⟩]
  | some w =>
    let good := S.some_spec ((agree x).symm.trans found)
    let p := (SupportReduction.supportPivotWithWork S x w hx nn good.1 good.2.1 good.2.2).value
    ⟨x, some w⟩ :: calls S cap find agree p.point p.affine p.nonnegative
termination_by (activeColumns x).card
decreasing_by exact p.drop

private def searchCap (E n : ℕ) := n+(E+n)*(4*n^2+2*n+1)+n^2

private def search (C : KernelSnap.ZMatrix E n) (x : Vec n) :
    BoundedWork (Option (Vec n)) (searchCap E n) :=
  let a := SupportElimination.findDependencyWork (rows C) x
  ⟨a.value, a.ops, by simpa [searchCap,rows] using SupportElimination.findDependencyWork_le (rows C) x⟩

private theorem feasible (C : KernelSnap.ZMatrix E n) (b : Fin E → ℕ) (x : Vec n)
    (ok : (KernelSnap.rational C).mulVec x = fun e => (b e : ℚ)) :
    (sys C b).feasible x := by
  intro e
  rw [dotProduct_comm]
  exact congrFun ok e

/-- All the searches inside the support reduction used by the encoder. -/
def encoderCalls (C : KernelSnap.ZMatrix E n) (b : Fin E → ℕ) (x : Vec n)
    (ok : (KernelSnap.rational C).mulVec x = fun e => (b e : ℚ)) (nn : ∀ i, 0 ≤ x i) :
    List (Search n) :=
  calls (sys C b) _ (search C) (fun _ => rfl) x (feasible C b x ok) nn

private theorem follow (C : KernelSnap.ZMatrix E n) (b : Fin E → ℕ) (cap : ℕ)
    (find : Vec n → BoundedWork (Option (Vec n)) cap)
    (agree : ∀ x, (find x).value = (sys C b).find x)
    (start : Vec n) (t : ℕ) (x : Vec n) (hx : (sys C b).feasible x) (nn : ∀ i, 0 ≤ x i)
    (visit : SupportPivotBits.Visits C b start t x) :
    let events := calls (sys C b) cap find agree x hx nn
    let result := (SupportReduction.reduceWithWork (sys C b) cap find agree x hx nn).value
    events.length = result.pivots + 1 ∧
    events.getLast? = some ⟨result.point, none⟩ ∧
    ∀ (k : ℕ) (a : Search n), events[k]? = some a →
      SupportPivotBits.Visits C b start (t+k) a.point ∧ (sys C b).find a.point = a.direction := by
  rw [calls, SupportReduction.reduceWithWork]
  dsimp only
  split
  · rename_i eq
    split
    case h_2 => rename_i v hv; cases eq.symm.trans hv
    refine ⟨rfl, rfl, ?_⟩
    intro k a atK
    cases k with
    | zero =>
      have same : (⟨x, none⟩ : Search n) = a := Option.some.inj atK
      subst a
      exact ⟨by simpa using visit, (agree x).symm.trans eq⟩
    | succ k => simp at atK
  · rename_i w eq
    split
    case h_1 => rename_i hv; cases eq.symm.trans hv
    rename_i v hv
    have vw : v = w := Option.some.inj (hv.symm.trans eq)
    subst v
    let S := sys C b
    have found := (agree x).symm.trans eq
    have good := S.some_spec found
    let p := (SupportReduction.supportPivotWithWork S x w hx nn good.1 good.2.1 good.2.2).value
    let rest := calls S cap find agree p.point p.affine p.nonnegative
    let run := (SupportReduction.reduceWithWork S cap find agree p.point p.affine p.nonnegative).value
    have h := follow C b cap find agree start (t+1) p.point p.affine p.nonnegative
      (SupportPivotBits.Visits.next visit hx nn found)
    change rest.length = run.pivots+1 ∧ rest.getLast? = some ⟨run.point, none⟩ ∧ _ at h
    refine ⟨congrArg Nat.succ h.1, ?_, ?_⟩
    · change (_ :: rest).getLast? = some ⟨run.point, none⟩
      cases hr : rest with
      | nil => have := h.1; rw [hr] at this; simp at this
      | cons y ys => simpa only [hr, List.getLast?_cons_cons] using h.2.1
    · intro k a atK
      cases k with
      | zero =>
        have same : (⟨x, some w⟩ : Search n) = a := Option.some.inj atK
        subst a
        exact ⟨by simpa using visit, found⟩
      | succ k =>
        obtain ⟨prev, dir⟩ := h.2.2 k a atK
        exact ⟨(by simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1] using prev), dir⟩
termination_by (activeColumns x).card
decreasing_by exact p.drop

/-- The encoder lists the active columns of this point in increasing order. -/
def Columns {C : KernelSnap.ZMatrix E n} {b : Fin E → ℕ} (y : Vec n) (basis : CompactBasisWeights.Basis C b) : Prop :=
  ∃ card : (activeColumns y).card = basis.rank, ∀ j, basis.col j = (activeColumns y).orderEmbOfFin card j

/-- The record includes the failed search at the end. Its last point
has exactly the number of active columns serialized as the returned rank. -/
theorem encoder_calls (C : KernelSnap.ZMatrix E n) (b : Fin E → ℕ) (x : Vec n)
    (ok : (KernelSnap.rational C).mulVec x = fun e => (b e : ℚ)) (nn : ∀ i, 0 ≤ x i) :
    let events := encoderCalls C b x ok nn
    let encoded := (CompactBasisWeights.encode C b x ok nn).val.value
    (∃ y, events.getLast? = some ⟨y,none⟩ ∧ Columns y encoded) ∧
    events.length ≤ (activeColumns x).card+1 ∧
    ∀ (k : ℕ) (a : Search n), events[k]? = some a →
      SupportPivotBits.Visits C b x k a.point ∧ (sys C b).find a.point = a.direction := by
  let S := sys C b
  let run := (SupportReduction.reduceWithWork S _ (search C) (fun _ => rfl) x (feasible C b x ok) nn).value
  have h := follow C b _ (search C) (fun _ => rfl) x 0 x (feasible C b x ok) nn .start
  change (encoderCalls C b x ok nn).length = run.pivots+1 ∧ _ at h
  refine ⟨⟨run.point,h.2.1,?_⟩,?_,?_⟩
  · unfold CompactBasisWeights.encode
    simp only [unpackAnd]
    refine ⟨rfl,fun j => ?_⟩
    simpa only [Fin.getElem_fin] using Vector.getElem_ofFn (f := (activeColumns run.point).orderEmbOfFin rfl) j.isLt
  · have bound := run.budget
    rw [h.1]
    omega
  · intro k a atK
    simpa only [Nat.zero_add] using h.2.2 k a atK

open private augZ from Multiflow.Complexity.Rounding.DoubleCliqueSupportPivotBits
open private Minimum minimumWork from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialRatio
open InputPolynomial (numdenWidth pivotValues)

private def scanMinimum (x v : Vec n) (indices : List (Fin n)) : Option ℚ :=
  match (minimumWork x v indices).value with
  | .empty _ => none
  | .found q _ _ => some q

private theorem scanMinimum_attained (x v : Vec n) (is : List (Fin n)) (q : ℚ)
    (h : scanMinimum x v is = some q) : ∃ p ∈ is, 0 < v p ∧ x p/v p = q := by
  unfold scanMinimum at h
  split at h
  · contradiction
  · rename_i z source least eq
    exact (Option.some.inj h) ▸ source

/-- If the search direction has no positive entry, the pivot negates it. -/
private def oriented (w : Vec n) : Vec n :=
  if ∃ i, 0 < w i then w else fun i => -w i

open private positivePivot from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSupport

/-- The orientation and ratio used in the bounds give the actual next vector
returned by the metered pivot, including the case of a reversed direction. -/
theorem pivot_uses_minimum (S : SupportReduction.System n) (x w : Vec n)
    (hx : S.feasible x) (nn : ∀ i, 0≤x i) (ker : S.null w)
    (inc : Included w x) (nz : Nonzero w) :
    ∃ pos : ∃ i, 0 < oriented w i,
      (SupportReduction.supportPivotWithWork S x w hx nn ker inc nz).value.point =
        fun i => x i - (SupportReduction.ratioWork x (oriented w) pos).value * oriented w i := by
  unfold SupportReduction.supportPivotWithWork
  dsimp only
  split
  · rename_i positive
    have h : ∃ i, 0 < w i := by simpa using positive
    have eq : oriented w = w := if_pos h
    rw [eq]
    refine ⟨h,?_⟩
    funext i
    simp [positivePivot,AlgorithmArithmeticCG.coordinates]
  · rename_i negative
    have h : ¬ ∃ i, 0 < w i := by simpa using negative
    have eq : oriented w = fun i => -w i := if_neg h
    rw [eq]
    have coords : AlgorithmArithmeticCG.coordinates (Vector.ofFn fun i => -w i) = fun i => -w i := by
      funext i
      simp [AlgorithmArithmeticCG.coordinates]
    obtain ⟨j,nj⟩ := nz
    have pos : ∃ i, 0 < -w i :=
      ⟨j,neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (fun p => h ⟨j,p⟩)) nj)⟩
    refine ⟨pos,?_⟩
    funext i
    simp only [positivePivot,AlgorithmArithmeticCG.coordinates,Fin.getElem_fin,Vector.getElem_ofFn]
    apply congrArg (fun q : ℚ => x i - q * (-w i))
    have ext (u v : Vec n) (e : u = v) (hu : ∃ j, 0 < u j) (hv : ∃ j, 0 < v j) :
        (SupportReduction.ratioWork x u hu).value = (SupportReduction.ratioWork x v hv).value := by
      subst v
      rfl
    exact ext _ _ coords _ pos

/-- The least candidate retained after scanning any suffix, the ratio chosen
by the whole scan, and the product and subtraction for each output entry. -/
def pivotRegisters (x w : Vec n) (W : ℕ) : Prop :=
  let v := oriented w
  (∀ is q, scanMinimum x v is = some q → numdenWidth q ≤ W) ∧
  ∀ pos : ∃ i, 0 < v i,
    let q := (SupportReduction.ratioWork x v pos).value
    numdenWidth q ≤ W ∧ ∀ i, numdenWidth (q*v i) ≤ W ∧ numdenWidth (x i-q*v i) ≤ W

private theorem pivot_registers (x w : Vec n) (W : ℕ)
    (bound : ∀ p i q, q ∈ pivotValues x w p i → numdenWidth q ≤ W) : pivotRegisters x w W := by
  let v := oriented w
  have entries (p i) : numdenWidth (x p/v p) ≤ W ∧
      numdenWidth ((x p/v p)*v i) ≤ W ∧ numdenWidth (x i-(x p/v p)*v i) ≤ W := by
    by_cases pos : ∃ j, 0 < w j
    · simp only [v,oriented,if_pos pos]
      exact ⟨bound p i _ (by simp [pivotValues]),bound p i _ (by simp [pivotValues]),
        bound p i _ (by simp [pivotValues])⟩
    · simp only [v,oriented,if_neg pos]
      exact ⟨bound p i _ (by simp [pivotValues]),bound p i _ (by simp [pivotValues]),
        bound p i _ (by simp [pivotValues])⟩
  constructor
  · intro is q h
    obtain ⟨p,_,_,eq⟩ := scanMinimum_attained x v is q h
    exact eq ▸ (entries p p).1
  · intro pos
    obtain ⟨p,_,eq⟩ := (SupportReduction.ratioWork x v pos).attained
    exact eq ▸ ⟨(entries p p).1,fun i => (entries p i).2⟩

open CompactTightSystem OriginalRecoveryBits

variable {g h : ℕ} {G : Network g h}

private abbrev table (hg : 0<g) (hh : 0<h) (c : Fin G.nE → ℕ) :=
  (SparseCoefficients.compactMeasured hg (OptimizedPricing.RoundedGridReply.original hg hh c).1.val).value

private theorem ready (hg : 0<g) (hh : 0<h) (c : Fin G.nE → ℕ) :
    let z := RoundedOriginalSolver.repairedPoint hg hh c
    (KernelSnap.rational (table hg hh c).coeff).mulVec z = (fun i => (rhsTable G c i : ℚ)) ∧
      ∀ i, 0 ≤ z i := by
  obtain ⟨ok,nn,_,_,_⟩ := @actual_recovery g h G hg hh c
  exact ⟨ok,nn⟩

/-- The input capacities determine the pricing answer, the repaired point
and then every direction search in the support encoder. -/
def physicalCalls (hg : 0<g) (hh : 0<h) (c : Fin G.nE → ℕ) : List (Search (colCount G)) :=
  encoderCalls (table hg hh c).coeff (rhsTable G c) (RoundedOriginalSolver.repairedPoint hg hh c)
    (ready hg hh c).1 (ready hg hh c).2

def physicalRegisters (hg : 0<g) (hh : 0<h) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let T := (table hg hh c).coeff
  let events := physicalCalls hg hh c
  events.length ≤ colCount G + 1 ∧
  ∀ (k : ℕ) (a : Search (colCount G)), events[k]? = some a →
    (∀ i, numdenWidth (a.point i) ≤ W) ∧
    (SupportTableBits.During (augZ T a.point) (SupportTableBits.stepBits (rowCount G+colCount G) (colCount G)) ∧
      SupportTableBits.stepBits (rowCount G+colCount G) (colCount G)+1 ≤ W) ∧
    (∀ w, a.direction = some w → pivotRegisters a.point w W ∧
      ∀ p i q, q ∈ pivotValues a.point w p i → numdenWidth q ≤ W)

private theorem physical_registers (hg : 0<g) (hh : 0<h) (c : Fin G.nE → ℕ) (W : ℕ)
    (bounded : InputPolynomial.certificateSupport hg hh c W) : physicalRegisters hg hh c W := by
  let z := RoundedOriginalSolver.repairedPoint hg hh c
  have trace := encoder_calls (table hg hh c).coeff (rhsTable G c) z (ready hg hh c).1 (ready hg hh c).2
  have count : (activeColumns z).card ≤ colCount G := by simpa using (activeColumns z).card_le_univ
  refine ⟨trace.2.1.trans (Nat.succ_le_succ count),?_⟩
  intro k a atK
  obtain ⟨visit,found⟩ := trace.2.2 k a atK
  obtain ⟨coordinates,searchTable,pivot⟩ := bounded visit
  exact ⟨coordinates,searchTable,fun w hw => ⟨pivot_registers a.point w W (pivot (found.trans hw)),pivot (found.trans hw)⟩⟩

/-- Each actually indexed search is bounded on both capacity inputs by the
same original-input polynomial. The caller supplies no pivot trace. -/
theorem physical_call_bits :
    ∃ C k : ℕ, ∀ {g h : ℕ} (hg : 0<g) (hh : 0<h) (G : Network g h) (c : Fin G.nE → ℕ),
      let W := C*(InputPolynomial.input G c)^k
      physicalRegisters hg hh c W ∧
        physicalRegisters hg hh (StrongSparseSpectrum.doubledTable (G:=G) c) W ∧
        PolynomialWidths.priceWidth (GeneratorRootBits.rootSize G) ≤ W := by
  obtain ⟨C,k,poly⟩ := InputPolynomial.certificate_supports
  refine ⟨C,k,?_⟩
  intro g h hg hh G c
  obtain ⟨half,quarter,price⟩ := poly hg hh G c
  exact ⟨physical_registers hg hh c _ half,physical_registers hg hh _ _ quarter,price⟩

end Multiflow.DoubleClique.SupportExecution
