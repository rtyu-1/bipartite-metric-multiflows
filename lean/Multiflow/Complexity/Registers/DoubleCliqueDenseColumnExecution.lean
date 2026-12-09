import Multiflow.Complexity.Pricing.DoubleCliqueCGWrites
import Multiflow.Complexity.Registers.DoubleCliqueEliminationInputBounds

/-! Both exact adjugate routines solve one dense rational system for each
column. Record the live CG steps, each row product and sum, and the final
determinant scaling whose numerator is written into the cofactor table. -/
namespace Multiflow.DoubleClique.DenseColumnExecution

open Matrix InputPolynomial GramInputRegisters
open Multiflow.AlgorithmArithmeticCG Multiflow.AlgorithmArithmetic
open private CGWrites.allWrites CGWrites.all_length CGWrites.reads from Multiflow.Complexity.Pricing.DoubleCliqueCGWrites
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private RecursiveInputRegisters.dot_fit RecursiveInputRegisters.step_fit from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
open private multiply unitSolve store store_eq from Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer
open private selected frameCost compactCost from Multiflow.Complexity.Pricing.DoubleCliqueGramInputRegisters
open private table from Multiflow.Complexity.Rounding.DoubleCliqueSupportExecution
open private frozen active from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private int_fits power_le from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
open private result_fits from Multiflow.Complexity.Registers.DoubleCliqueEliminationExecution
open private entries eliminateRows_value from Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorDet
open private solveColumn fastAdj from Multiflow.Optimization.IntegerArithmetic.DoubleCliqueFastFrame

variable {p n m : ℕ} {G : Network n m}

private def rowOps (term : Fin p → ℚ) : List (Fin p) → List ℚ
  | [] => []
  | j::js => rowOps term js ++ [term j,((j::js).map term).sum]

theorem unit_rhs (j k : Fin p) : numdenWidth ((Pi.single j (1:ℚ) : Fin p → ℚ) k) ≤ 1 := by
  by_cases eq : k=j
  · subst k; simp [numdenWidth]
  · simp [Pi.single_eq_of_ne eq,numdenWidth]

private theorem row_length (f : Fin p → ℚ) (js : List (Fin p)) :
    (rowOps f js).length = 2*js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [rowOps,ih]; omega

/-- This works for every possible traversal order of the finite matrix row. -/
theorem row_bounded {f : Fin p → ℚ} {W : ℕ} (each : ∀i,numdenWidth (f i)≤W)
    (partialSum : ∀ xs : List (Fin p),xs.length≤p → numdenWidth ((xs.map f).sum)≤W)
    (js : List (Fin p)) (len : js.length≤p) : ∀q∈rowOps f js, numdenWidth q≤W := by
  induction js with
  | nil => simp [rowOps]
  | cons j js ih =>
    intro q mem
    rcases List.mem_append.mp mem with old|new
    · exact ih (by simpa using (Nat.le_succ _).trans len) q old
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at new
      rcases new with rfl|rfl
      · exact each j
      · exact partialSum _ len

private def term (A : Matrix (Fin p) (Fin p) ℤ) (v : Vec p) (i j : Fin p) :=
  (A i j:ℚ)*coordinates v j

/-- An ordering for the commutative sum in each physical matrix row. -/
structure RowOrder (p : ℕ) where
  indices : Fin p → List (Fin p)
  complete : ∀i, (indices i).Perm (List.finRange p)

def RowOrder.natural (p : ℕ) : RowOrder p :=
  ⟨fun _ => List.finRange p, fun _ => .refl _⟩

def productWrites (A : Matrix (Fin p) (Fin p) ℤ) (order : RowOrder p) (v : Vec p) :=
  (List.finRange p).flatMap fun i => rowOps (term A v i) (order.indices i)

/-- The full row sum is the coordinate actually returned by the dense product. -/
theorem row_value (A : Matrix (Fin p) (Fin p) ℤ) (order : RowOrder p) (v : Vec p) (i : Fin p) :
    ((order.indices i).map (term A v i)).sum = (multiply A v).value[i] := by
  rw [((order.complete i).map (term A v i)).sum_eq]
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp [multiply, Matrix.mulVec, dotProduct, term]

private theorem product_length (A : Matrix (Fin p) (Fin p) ℤ) (order : RowOrder p) (v : Vec p) :
    (productWrites A order v).length=(multiply A v).ops := by
  have len (j) : (order.indices j).length=p := (order.complete j).length_eq.trans List.length_finRange
  have aux (js : List (Fin p)) :
      (js.flatMap fun i => rowOps (term A v i) (order.indices i)).length=(2*p)*js.length := by
    induction js with
    | nil => simp
    | cons j js ih => simp only [List.flatMap_cons,List.length_append,row_length,len,ih,List.length_cons,Nat.mul_succ]; omega
  simpa [productWrites,multiply] using aux (List.finRange p)

def writes (A : Matrix (Fin p) (Fin p) ℤ) (order : RowOrder p) (v : Vec p) :=
  CGWrites.allWrites (multiply A) (productWrites A order) v

theorem writes_length (A : Matrix (Fin p) (Fin p) ℤ) (order : RowOrder p) (v : Vec p) :
    (writes A order v).length = (solve (multiply A) v).ops :=
  CGWrites.all_length _ _ (product_length A order) _

private theorem bound (A : Matrix (Fin p) (Fin p) ℤ) (order : RowOrder p) (v : Vec p) {M D R W : ℕ}
    (room : budget p M D R ≤ W)
    (init : TraceBits.DotTrace v v ((3*M+1)*(p+1)))
    (step : ∀ k, k+1≤p → let s := TraceBits.run (multiply A) v k
      s.rho≠0 → TraceBits.StepTrace (multiply A) s (TraceBits.traceBits p p M))
    (rows : ∀ k, k≤p → ∀ i : Fin p, ∀ xs : List (Fin p), xs.length≤p →
      let t := term A (TraceBits.run (multiply A) v k).p i
      let B := M+TraceBits.searchBits p p M
      (∀j,Fits B (t j)) ∧ Fits ((B+1)*p) ((xs.map t).sum)) :
    ∀q∈writes A order v, numdenWidth q≤W := by
  obtain ⟨_,st,each,sums,ini,_,_⟩ := budget_covers p M D R
  apply CGWrites.reads
  · intro q h
    exact (fits_length (RecursiveInputRegisters.dot_fit init h)).trans (ini.trans room)
  · intro i hi
    dsimp only
    intro going q h
    rcases h with mat|scalar
    · obtain ⟨j,_,hq⟩ := List.mem_flatMap.mp mat
      apply row_bounded (fun a => (fits_length ((rows i (by omega) j [] (by simp)).1 a)).trans (each.trans room)) _ _ (by rw [(order.complete j).length_eq,List.length_finRange]) q hq
      intro xs h
      exact (fits_length (rows i (by omega) j xs h).2).trans (sums.trans room)
    · exact (fits_length (RecursiveInputRegisters.step_fit (step i hi going) scalar)).trans (st.trans room)

/-- Every charged CG comparison, row operation and state update, and every
cofactor scaling and stored numerator, on the actual input columns. -/
def Checked (A : Matrix (Fin p) (Fin p) ℤ) (rhs : Fin p → Vec p) (d : ℤ)
    (out : Matrix (Fin p) (Fin p) ℤ) (W : ℕ) : Prop :=
  ∀j (order : RowOrder p), let v := rhs j
    (writes A order v).length=(solve (multiply A) v).ops ∧
    (∀q∈writes A order v, numdenWidth q≤W) ∧
    ∀i : Fin p, let q := (d:ℚ)*(solve (multiply A) v).value[i]
      numdenWidth (d:ℚ)≤W ∧ numdenWidth (solve (multiply A) v).value[i]≤W ∧
      numdenWidth q≤W ∧ q.num=out i j

private def certificateInput (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    Matrix (Fin (CompactTightSystem.rowCount G)) (Fin (selected hn hm c).rank) ℤ :=
  let b := selected hn hm c
  fun i (j : Fin b.rank) => (table hn hm c).coeff i (b.col j)

def Certificate (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let A := certificateInput hn hm c
  let H := store (A.transpose*A)
  Checked H (fun j => Vector.ofFn (Pi.single j (1:ℚ))) (MinorDet.integer H).value
    (GramAnswer.cofactors A).value.adj W

def Frame (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) (W : ℕ) : Prop :=
  let A := EliminationExecution.frameMatrix hn hm c even
  let d := (MinorDet.integer A).value
  Checked (FastFrameBits.gram A) (FastFrameBits.column A) d (fastAdj A d).value W

private theorem scalingRoom (p M D R : ℕ) :
    D+TraceBits.solutionBits p p M+1 ≤ budget p M D R :=
  (Nat.add_le_add_left (by decide : 1≤3) _).trans (budget_covers p M D R).2.2.2.2.2.1

private theorem determinant_width (A : Matrix (Fin p) (Fin p) ℤ) {B : ℕ}
    (elim : CompactRecoveryBits.EliminationFits B p
      (Vector.ofFn fun i => Vector.ofFn fun j => (A i j:ℚ))) :
    numdenWidth ((MinorDet.integer A).value:ℚ) ≤ B+1 := by
  let t := Vector.ofFn (fun i => Vector.ofFn fun j => (A i j:ℚ))
  have result := result_fits t elim
  have same : entries t=A.map (Int.castRingHom ℚ) := by ext a b; simp [t,entries]
  rw [eliminateRows_value,same] at result
  have cast : (A.det : ℚ)=(A.map (Int.castRingHom ℚ)).det := (Int.castRingHom ℚ).map_det A
  rw [MinorDet.integer_value,cast]
  exact fits_length result

private theorem solution_width (op : Product p) (v : Vec p) {B W : ℕ} (room : B+1≤W)
    (trace : ∀k, k+1≤p → let s := TraceBits.run op v k
      s.rho≠0 → TraceBits.StepTrace op s B) (j : Fin p) :
    numdenWidth (solve op v).value[j]≤W := by
  have all (k : ℕ) (lim : k≤p) : numdenWidth (coordinates (TraceBits.run op v k).x j)≤W := by
    induction k with
    | zero =>
      have one : 1≤W := by omega
      simpa [TraceBits.run,iterate,initial,coordinates,numdenWidth] using one
    | succ k ih =>
      by_cases zero : (TraceBits.run op v k).rho=0
      · rw [frozen k zero]; exact ih (by omega)
      · rw [active k zero]
        exact (fits_length (RecursiveInputRegisters.step_fit (trace k lim zero) (.nextX j))).trans room
  exact all p le_rfl

private theorem compact_checked {E r L W : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (b : Fin E → ℕ)
    (tr : UnitTraces A b L) (room : compactCost E r L ≤ W) :
    let H := store (A.transpose*A)
    Checked H (fun j => Vector.ofFn (Pi.single j (1:ℚ)))
      (MinorDet.integer H).value (GramAnswer.cofactors A).value.adj W := by
  let M := E+r+1
  let D := CompactRecoveryBits.determinantBits r (E+1)
  let R := CompactRecoveryBits.weightBits E r L
  dsimp only
  intro j order
  obtain ⟨init,step,rows⟩ := tr.iterations j
  have size : budget r M D R ≤ W := room
  refine ⟨writes_length ..,bound _ order _ size init step rows,?_⟩
  intro i
  obtain ⟨fits,same⟩ := tr.cofactor i j
  have det := determinant_width _ tr.elimination
  have covers := budget_covers r M D R
  exact ⟨det.trans ((by have x := covers.1; omega : D+1≤budget r M D R).trans size),
    solution_width _ _ (covers.2.1.trans size) step i,
    (fits_length fits).trans ((scalingRoom r M D R).trans size),same⟩

private theorem frame_checked (A : Matrix (Fin p) (Fin p) ℤ) {L W : ℕ}
    (tr : FastFrameBits.SetupTrace A L)
    (room : budget p (FastFrameBits.gramBits p L) (CompactRecoveryBits.determinantBits p L) 0 ≤ W) :
    let d := (MinorDet.integer A).value
    Checked (FastFrameBits.gram A) (FastFrameBits.column A) d (fastAdj A d).value W := by
  dsimp only
  intro j order
  have pos : 0+1≤p := Nat.zero_lt_of_lt j.isLt
  refine ⟨writes_length ..,bound _ order _ room (tr.cg j 0 pos).1 (fun k hk => (tr.cg j k hk).2)
    (fun k hk i xs len => tr.rowTerms j i k hk xs len),?_⟩
  intro i
  obtain ⟨fits,same,_⟩ := tr.readout i j
  let D := CompactRecoveryBits.determinantBits p L
  let M := FastFrameBits.gramBits p L
  have covers := budget_covers p M D 0
  have det := determinant_width _ tr.elimination
  exact ⟨det.trans ((by have x := covers.1; omega : D+1≤budget p M D 0).trans room),
    solution_width _ _ (covers.2.1.trans room) (fun k hk => (tr.cg j k hk).2) i,
    (fits_length fits).trans ((scalingRoom ..).trans room),same⟩

private theorem certificate {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (h : GramInputRegisters.Certificate hn hm c W) : Certificate hn hm c W :=
  compact_checked (certificateInput hn hm c) (OriginalRecoveryBits.rhsTable G c) h.2.1 h.1

private theorem frame {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ} {even : InnerEuler G c}
    (h : GramInputRegisters.Frame hn hm c even W) : Frame hn hm c even W :=
  frame_checked (EliminationExecution.frameMatrix hn hm c even) h.2.1 h.1

/-- Rational casts of every stored Gram entry and every starting right-hand
side belong to the same input budget as the intermediate CG operations. -/
def Inputs (A : Matrix (Fin p) (Fin p) ℤ) (rows : Fin p → Vec p) (W : ℕ) : Prop :=
  (∀i j, numdenWidth (A i j:ℚ)≤W) ∧ ∀j i : Fin p, numdenWidth (rows j)[i]≤W

def CertificateInputs (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let A := certificateInput hn hm c
  Inputs (store (A.transpose*A)) (fun j => Vector.ofFn (Pi.single j (1:ℚ))) W

def FrameInputs (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (even : InnerEuler G c) (W : ℕ) : Prop :=
  let A := EliminationExecution.frameMatrix hn hm c even
  Inputs (FastFrameBits.gram A) (FastFrameBits.column A) W

private theorem compact_inputs {E r L W : ℕ} (A : Matrix (Fin E) (Fin r) ℤ) (b : Fin E → ℕ)
    (tr : UnitTraces A b L) (room : compactCost E r L ≤ W) :
    Inputs (store (A.transpose*A)) (fun j => Vector.ofFn (Pi.single j (1:ℚ))) W := by
  let M := E+r+1
  let D := CompactRecoveryBits.determinantBits r (E+1)
  let R := CompactRecoveryBits.weightBits E r L
  have sum : M+TraceBits.searchBits r r M+1 ≤ W := (budget_covers r M D R).2.2.1.trans room
  constructor
  · intro i j
    have bound := tr.formation i j Finset.univ
    have height : |store (A.transpose*A) i j|≤(E:ℤ) := by
      simpa [store_eq, Matrix.mul_apply,Matrix.transpose_apply] using bound
    have bits : (E:ℤ)≤2^M := by exact_mod_cast power_le (by dsimp [M]; omega : E≤M)
    exact (fits_length (int_fits _ M (height.trans bits))).trans (by omega)
  · intro j i
    simpa only [Fin.getElem_fin,Vector.getElem_ofFn] using (unit_rhs j i).trans (by omega : 1≤W)

private theorem frame_inputs (A : Matrix (Fin p) (Fin p) ℤ) {L W : ℕ}
    (tr : FastFrameBits.SetupTrace A L)
    (room : budget p (FastFrameBits.gramBits p L) (CompactRecoveryBits.determinantBits p L) 0 ≤ W) :
    Inputs (FastFrameBits.gram A) (FastFrameBits.column A) W := by
  let M := FastFrameBits.gramBits p L
  have sum : M+TraceBits.searchBits p p M+1≤W :=
    (budget_covers p M (CompactRecoveryBits.determinantBits p L) 0).2.2.1.trans room
  constructor
  · intro i j
    exact (fits_length (tr.gramEntries i j [] (by simp)).2.2).trans (by change M+1≤W; omega)
  · intro j i
    have le : L≤M := by dsimp [M,FastFrameBits.gramBits];omega
    simpa only [FastFrameBits.column,Fin.getElem_fin,Vector.getElem_ofFn] using
      (fits_length (int_fits _ L (tr.entries j i))).trans (by omega : L+1≤W)

theorem original_with_inputs :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE → ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      let W := C*(input G c)^k
      Certificate hn hm t W ∧ CertificateInputs hn hm t W ∧ ∀ even : InnerEuler G t,
        Frame hn hm t even W ∧ FrameInputs hn hm t even W := by
  obtain ⟨C,k,both⟩ := GramInputRegisters.both
  refine ⟨C,k,?_⟩
  intro n m hn hm G c t mode
  obtain ⟨orig,dbl,fo,fd⟩ := both hn hm G c
  have build (d : Fin G.nE→ℕ) {W} (ct : GramInputRegisters.Certificate hn hm d W)
      (fr : ∀even : InnerEuler G d, GramInputRegisters.Frame hn hm d even W) :
      Certificate hn hm d W ∧ CertificateInputs hn hm d W ∧ ∀even, Frame hn hm d even W ∧ FrameInputs hn hm d even W :=
    ⟨certificate ct,compact_inputs (certificateInput hn hm d) (OriginalRecoveryBits.rhsTable G d) ct.2.1 ct.1,
     fun even => ⟨frame (fr even),frame_inputs (EliminationExecution.frameMatrix hn hm d even) (fr even).2.1 (fr even).1⟩⟩
  rcases mode with rfl|rfl
  · exact build _ orig fo
  · exact build _ dbl fd

theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE → ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      let W := C*(input G c)^k
      Certificate hn hm t W ∧ ∀even : InnerEuler G t, Frame hn hm t even W := by
  obtain ⟨C,k,all⟩ := original_with_inputs
  exact ⟨C,k,fun hn hm G c t mode =>
    ⟨(all hn hm G c t mode).1,fun even => ((all hn hm G c t mode).2.2 even).1⟩⟩

end Multiflow.DoubleClique.DenseColumnExecution
