import Multiflow.Optimization.SupportReduction.DoubleCliqueBasisAnswer
import Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGCorrect
import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorDet
import Mathlib.Data.Matrix.Rank

/-! Serialize an independent physical basis using integer cofactors computed
from the support alone. Original capacities are used only in integer
matrix-vector products and the pinned objective. -/
namespace Multiflow.DoubleClique.GramAnswer
open Matrix Multiflow.AlgorithmArithmeticCG Multiflow.AlgorithmArithmetic
open CapacityRays TightBasisSolve Island Island.EdgePriceQuery GeneratorAssembly
variable {E r n m : ℕ} {G : Network n m}

private abbrev IMat (a b : ℕ) := Matrix (Fin a) (Fin b) ℤ
private abbrev f := Int.castRingHom ℚ

private def store {a b : ℕ} (A : IMat a b) : IMat a b :=
  let t := Vector.ofFn fun i => Vector.ofFn (A i)
  fun i j => t[i][j]

private theorem store_eq {a b : ℕ} (A : IMat a b) : store A = A := by
  ext i j
  simp [store]

private def multiply (H : IMat r r) (v : Vec r) : Work (Vec r) :=
  ⟨Vector.ofFn ((H.map f).mulVec (coordinates v)),2*r*r⟩

private theorem gram_spd (A : IMat E r) (ind : LinearIndependent ℚ (A.map f).col) :
    SPD (((A.transpose*A).map f).mulVecLin) := by
  let B := A.map f
  have eq : (A.transpose*A).map f = B.transpose * B := Matrix.ext fun i j =>
    f.map_matrix_mul A.transpose A i j
  have adj (x y : Fin r → ℚ) :
      dotProduct x ((B.transpose*B).mulVec y) = dotProduct (B.mulVec x) (B.mulVec y) := by
    rw [←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  rw [eq]
  constructor
  · intro x y
    change dotProduct ((B.transpose*B).mulVec x) y = dotProduct x ((B.transpose*B).mulVec y)
    rw [dotProduct_comm _ y,adj,adj,dotProduct_comm]
  · intro x nz
    change 0 < dotProduct x ((B.transpose*B).mulVec x)
    rw [adj]
    have ne : B.mulVec x ≠ 0 := by
      intro z
      exact nz (mulVec_injective_iff.mpr ind (z.trans (mulVec_zero _).symm))
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg ((B.mulVec x) i)))
      (Ne.symm (mt (norm_zero _).mp ne))

private def unitSolve (H : IMat r r) (j : Fin r) :=
  Multiflow.AlgorithmArithmeticCG.solve (multiply H) (Vector.ofFn (Pi.single j 1))

private theorem unit_exact (H : IMat r r) (pd : SPD ((H.map f).mulVecLin)) (j : Fin r) :
    (H.map f).mulVec (coordinates (unitSolve H j).value) = Pi.single j 1 := by
  have eq := solve_exact (multiply H) (H.map f).mulVecLin (fun v => by
    funext i; simp [multiply,coordinates]) pd (Vector.ofFn (Pi.single j 1))
  have rhs : coordinates (Vector.ofFn (Pi.single j (1:ℚ))) = Pi.single j 1 := by
    funext i; simp [coordinates]
  exact eq.trans rhs

private theorem unit_work (H : IMat r r) (j : Fin r) :
    (unitSolve H j).ops ≤ 2*r+r*(2*r*r+10*r+3) :=
  solve_within (multiply H) (fun _ => le_rfl) _

structure Cofactors (r : ℕ) where
  det : ℤ
  adj : IMat r r

/-- Store the integer Gram matrix and solve it on the coordinate unit vectors.
The rational-to-integer projections here depend only on the physical columns. -/
def cofactors (A : IMat E r) : Work (Cofactors r) :=
  let H := store (A.transpose*A)
  let det := MinorDet.integer H
  let solves := Vector.ofFn (unitSolve H)
  let Z := store fun i j => ((det.value : ℚ)*(solves[j].value)[i]).num
  ⟨⟨det.value,Z⟩,2*E*r*r+det.ops+(∑ j : Fin r,solves[j].ops)+r*r⟩

theorem cofactors_spec (A : IMat E r) (ind : LinearIndependent ℚ (A.map f).col) :
    let H := A.transpose*A
    (cofactors A).value.det = H.det ∧ (cofactors A).value.adj = H.adjugate ∧ H.det ≠ 0 := by
  let H := A.transpose*A
  have pd := gram_spd A ind
  change SPD ((H.map f).mulVecLin) at pd
  have hinj : Function.Injective (H.map f).mulVec := by
    change Function.Injective (H.map f).mulVecLin
    rw [←LinearMap.ker_eq_bot]
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    change (H.map f).mulVec x = 0 at hx
    by_contra ne
    have pos := pd.positive x ne
    change 0 < dotProduct x ((H.map f).mulVec x) at pos
    rw [hx,dotProduct_zero] at pos
    exact (lt_irrefl _ pos)
  have cast : (H.det:ℚ) = (H.map f).det := f.map_det H
  have nz : H.det ≠ 0 := by
    have unit := Matrix.mulVec_injective_iff_isUnit.mp hinj
    have nonzero := ((H.map f).isUnit_iff_isUnit_det.mp unit).ne_zero
    rw [←cast] at nonzero
    exact fun eq => nonzero (by simp [eq])
  simp only [cofactors,store_eq,MinorDet.integer_value,Fin.getElem_fin,Vector.getElem_ofFn]
  refine ⟨trivial,?_,nz⟩
  ext i j
  let u := coordinates (unitSolve H j).value
  have eq := unit_exact H pd j
  change (H.map f).mulVec u = Pi.single j 1 at eq
  have mat : H.adjugate.map f * H.map f = (H.map f).det • (1 : Matrix (Fin r) (Fin r) ℚ) := by
    have eq : H.adjugate.map f = (H.map f).adjugate := f.map_adjugate H
    rw [eq,Matrix.adjugate_mul]
  have mul := congrArg (H.adjugate.map f).mulVec eq
  rw [mulVec_mulVec,mat,smul_mulVec_assoc,one_mulVec,mulVec_single_one] at mul
  have coeff := congrFun mul i
  change (H.map f).det * u i = (H.adjugate i j : ℚ) at coeff
  rw [←cast] at coeff
  exact (congrArg Rat.num coeff).trans (Rat.num_intCast _)

theorem cofactors_work (A : IMat E r) (dim : r ≤ E) : (cofactors A).ops ≤ 32*(E+1)^4 := by
  let H := store (A.transpose*A)
  let U := 2*r+r*(2*r*r+10*r+3)
  have each := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin r) _ => unit_work H j)
  have sum : (∑ j, (unitSolve H j).ops) ≤ r * U := by simpa [U] using each
  have w := MinorDet.integer_ops H
  simp only [cofactors,Fin.getElem_fin,Vector.getElem_ofFn]
  change 2*E*r*r+(MinorDet.integer H).ops+(∑ j, (unitSolve H j).ops)+r*r ≤ _
  calc
    _ ≤ 2*E*r*r+3*r^3+r*U+r*r := by omega
    _ ≤ 2*E*E*E+3*E^3+E*(2*E+E*(2*E*E+10*E+3))+E*E := by dsimp [U]; gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le E,Nat.zero_le (E^2),Nat.zero_le (E^3),Nat.zero_le (E^4)]


structure Weights (r : ℕ) where
  den : ℕ
  units : Vector ℕ r

/-- The right-hand side is first multiplied by the transposed support,
then by its stored integer adjugate. Absolute values account for the common
determinant sign and are just integer sign tests. -/
def weights (A : IMat E r) (c : Fin E → ℕ) : Work (Weights r) :=
  let cf := cofactors A
  let b := Vector.ofFn (A.transpose.mulVec (fun e => (c e:ℤ)))
  let out := Vector.ofFn fun i : Fin r => ((cf.value.adj.mulVec (fun j => b[j])) i).natAbs
  ⟨⟨cf.value.det.natAbs,out⟩,cf.ops+2*E*r+2*r*r+r+1⟩

theorem weights_spec (A : IMat E r) (c : Fin E → ℕ) (x : Fin r → ℚ)
    (ind : LinearIndependent ℚ (A.map f).col) (nn : ∀ i, 0 ≤ x i)
    (rep : (A.map f).mulVec x = fun e => (c e : ℚ)) :
    0 < (weights A c).value.den ∧ ∀ i : Fin r,
      (((weights A c).value.units[i] : ℕ) : ℚ) = x i * (weights A c).value.den := by
  let H := A.transpose*A
  obtain ⟨det,adj,nz⟩ := cofactors_spec A ind
  have den : (weights A c).value.den = H.det.natAbs := congrArg Int.natAbs det
  refine ⟨den ▸ Int.natAbs_pos.mpr nz,fun i => ?_⟩
  let b := A.transpose.mulVec fun e => (c e : ℤ)
  let u := H.adjugate.mulVec b
  have hem : H.map f = (A.map f).transpose * (A.map f) :=
    Matrix.ext (fun i j => f.map_matrix_mul A.transpose A i j)
  have rhs : (H.map f).mulVec x = f ∘ b := by
    rw [hem,←mulVec_mulVec,rep]
    exact funext fun i => (f.map_mulVec A.transpose (fun e => (c e:ℤ)) i).symm
  have ident : H.adjugate.map f * H.map f = (H.det : ℚ) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
    have eq : H.adjugate.map f = (H.map f).adjugate := f.map_adjugate H
    rw [eq,Matrix.adjugate_mul,show (H.det:ℚ) = (H.map f).det from f.map_det H]
  have signed := congrArg (H.adjugate.map f).mulVec rhs
  rw [mulVec_mulVec,ident,smul_mulVec_assoc,one_mulVec] at signed
  have coord : (H.det:ℚ) * x i = (u i : ℚ) :=
    (congrFun signed i).trans (f.map_mulVec H.adjugate b i).symm
  have unit : (weights A c).value.units[i] = (u i).natAbs := by
    simp only [weights,Fin.getElem_fin,Vector.getElem_ofFn,adj,u,b,H]
  rw [unit,den,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,←coord,abs_mul,abs_of_nonneg (nn i),mul_comm]

theorem weights_work (A : IMat E r) (c : Fin E → ℕ) (dim : r ≤ E) :
    (weights A c).ops ≤ 40*(E+1)^4 := by
  have h := cofactors_work A dim
  change (cofactors A).ops+2*E*r+2*r*r+r+1 ≤ _
  calc
    _ ≤ 32*(E+1)^4+2*E*E+2*E*E+E+1 := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le E,Nat.zero_le (E^2),Nat.zero_le (E^3),Nat.zero_le (E^4)]

open private entry entry_spec rows from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection

/-- Materialize each physical integer column and its edge-ID comparison count. -/
private def physical (rs : List (Ray G)) : Work (IMat G.nE rs.length) :=
  let cols := Vector.ofFn fun i : Fin rs.length => Vector.ofFn (entry (rs.get i))
  ⟨store (fun e i => (cols[i][e].1).num),∑ i : Fin rs.length, ∑ e : Fin G.nE, cols[i][e].2⟩

private theorem physical_spec (rs : List (Ray G)) :
    (∀ e i, (physical rs).value e i = ((rs.get i).column e : ℤ)) ∧
    (physical rs).ops ≤ rs.length*G.nE*(G.nE+1) := by
  constructor
  · intro e i
    simp only [physical,store_eq,Fin.getElem_fin,Vector.getElem_ofFn,(entry_spec _ _).1,
      RawPriceProgress.column,Rat.num_natCast]
  · have row i := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => (entry_spec (rs.get i) e).2)
    have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
    simpa [physical,Finset.sum_const,mul_assoc] using all

private def readRow (r : Ray G) (u : ℕ) : Option (Route G × ℕ) :=
  match r with
  | .path p => some (p,u)
  | .slack _ => none

private def routes (rs : List (Ray G)) (u : Vector ℕ rs.length) : Counts G :=
  (List.finRange rs.length).filterMap fun i => readRow (rs.get i) u[i]

private theorem routes_eq (rs : List (Ray G)) (u : Vector ℕ rs.length) (a : Fin rs.length → ℚ)
    (d : ℕ) (eq : ∀ i : Fin rs.length, (u[i] : ℝ)/d = (a i:ℝ)) :
    interpret d (routes rs u) = stock (rows rs a) := by
  rw [rows,List.ofFn_eq_map]
  unfold routes
  generalize List.finRange rs.length = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases h : rs.get i with
    | path p =>
      simp only [List.filterMap_cons,List.map_cons,h,readRow,interpret,stock,rationalStock,List.cons.injEq,
        Prod.mk.injEq,true_and,eq]
      exact ih
    | slack e =>
      simp only [List.filterMap_cons,List.map_cons,h,readRow,rationalStock,stock]
      exact ih

private def outputWork (ps : Counts G) : ℕ :=
  (ps.map fun row => row.1.steps.length+1).sum

private theorem output_work (ps : Counts G) : outputWork ps ≤ ps.length*(G.nE+1) := by
  induction ps with
  | nil => simp [outputWork]
  | cons z ps ih =>
    have len := (edges_nodup _ z.1.walksTo z.1.simple).length_le_card
    simp only [List.length_map,Fintype.card_fin] at len
    change (z.1.steps.length+1)+outputWork ps ≤ (ps.length+1)*(G.nE+1)
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- Account for the full physical matrix, both integer products, rendering
the physical edge IDs, checking each path multiplicity, and evaluating the
pinned objective. The unit-cost model charges arithmetic and comparisons. -/
def answerWithWork (rs : List (Ray G)) (c : Fin G.nE → ℕ) (label : Pinned G) : Work (Answer G) :=
  let columns := physical rs
  let w := weights columns.value c
  let ps := routes rs w.value.units
  ⟨BasisAnswer.ofCounts c label w.value.den ps,
    columns.ops+w.ops+rs.length+outputWork ps+8*G.nE⟩

/-- The returned numerators, denominator and all original edge IDs are computed
from the support and capacities. Exact rational coefficients appear only in
the correctness proof. -/
def answer (rs : List (Ray G)) (c : Fin G.nE → ℕ) (label : Pinned G) : Answer G :=
  (answerWithWork rs c label).value

theorem answer_work (rs : List (Ray G)) (c : Fin G.nE → ℕ) (label : Pinned G)
    (dim : rs.length ≤ G.nE) : (answerWithWork rs c label).ops ≤ 64*(G.nE+1)^4 := by
  let columns := physical rs
  let w := weights columns.value c
  let ps := routes rs w.value.units
  have size : ps.length ≤ rs.length := by
    simpa [ps,routes] using List.length_filterMap_le
      (fun i : Fin rs.length => readRow (rs.get i) w.value.units[i]) (List.finRange rs.length)
  have h₁ := (physical_spec rs).2
  have h₂ := weights_work columns.value c dim
  have h₃ := (output_work ps).trans (Nat.mul_le_mul_right _ (size.trans dim))
  change columns.ops+w.ops+rs.length+outputWork ps+8*G.nE ≤ _
  change columns.ops ≤ _ at h₁
  change w.ops ≤ _ at h₂
  have h₀ : rs.length*G.nE*(G.nE+1) ≤ G.nE*G.nE*(G.nE+1) := by gcongr
  nlinarith only [h₀,h₁,h₂,h₃,dim,Nat.zero_le G.nE,Nat.zero_le (G.nE^2),Nat.zero_le (G.nE^3),
    Nat.zero_le (G.nE^4)]

theorem answer_check {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c)
    (label : Pinned G) (tight : ∀ r ∈ rs, r.Tight (lengthOf (G := G) label.val))
    (ind : LinearIndependent ℚ fun i : Fin rs.length => RawPriceProgress.column (rs.get i)) :
    (answer rs c label).check c = true := by
  let A := (physical rs).value
  let w := (weights A c).value
  have col : (A.map f).col = fun i : Fin rs.length => RawPriceProgress.column (rs.get i) := by
    funext i e
    change (A e i:ℚ) = _
    simp [A,(physical_spec rs).1,RawPriceProgress.column]
  have eq : (A.map f).mulVec (fun i => s.coeff[i]) = fun e => (c e : ℚ) := by
    funext e
    change (∑ i, (A e i:ℚ)*s.coeff[i]) = _
    simp only [A,(physical_spec rs).1,Int.cast_natCast]
    simpa only [combination,RawPriceProgress.column,mul_comm] using s.represents e
  have spec := weights_spec A c (fun i => s.coeff[i]) (col ▸ ind) s.nonnegative eq
  have same : interpret w.den (routes rs w.units) = stock s.pool := by
    apply routes_eq rs w.units (fun i => s.coeff[i])
    intro i
    apply (div_eq_iff (by exact_mod_cast spec.1.ne' : (w.den:ℝ) ≠ 0)).mpr
    exact_mod_cast spec.2 i
  have h := s.physical _ (pinned_admissible label.val label.property) tight
  rw [←same] at h
  exact BasisAnswer.ofCounts_check c label w.den (routes rs w.units) spec.1 h.2.1.1 h.2.2

private def basisRays (B : SupportPivot.Basis G) := List.ofFn B.ray

private def basisIndex (B : SupportPivot.Basis G) : Fin (basisRays B).length ≃ Fin B.size :=
  finCongr List.length_ofFn

private theorem basisGet (B : SupportPivot.Basis G) (i : Fin (basisRays B).length) :
    (basisRays B).get i = B.ray (basisIndex B i) := by
  simp [basisRays,basisIndex,List.get_eq_getElem]
  rfl

private def fromBasis (B : SupportPivot.Basis G) (c : Fin G.nE → ℕ) (rep : ∀ e, B.rep e = c e) :
    Solution (basisRays B) c where
  coeff := Vector.ofFn (fun i => B.weight (basisIndex B i))
  nonnegative i := by
    simpa only [Fin.getElem_fin,Vector.getElem_ofFn] using B.nonnegative (basisIndex B i)
  represents e := by
    simp only [combination,Fin.getElem_fin,Vector.getElem_ofFn,basisGet]
    exact ((basisIndex B).sum_comp (fun i => B.weight i*RawPriceProgress.column (B.ray i) e)).trans (rep e)

/-- Reduce a supplied nonnegative tight solution to independent columns before
integer serialization. A support certificate for the input is unnecessary. -/
def certifiedWithWork {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c) (label : Pinned G) :
    Work (Answer G) :=
  let reduced := SupportPivot.solve s.pool s.pool_spec.2.1
  let out := answerWithWork (basisRays reduced.basis) c label
  ⟨out.value,reduced.ops+out.ops⟩

theorem certified_check {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c)
    (label : Pinned G) (tight : ∀ r ∈ rs, r.Tight (lengthOf (G := G) label.val)) :
    (certifiedWithWork s label).value.check c = true := by
  let reduced := SupportPivot.solve s.pool s.pool_spec.2.1
  let B := reduced.basis
  let sol := fromBasis B c (fun e => (reduced.rep e).trans (s.pool_spec.2.2 e))
  have ht : ∀ r ∈ basisRays B, r.Tight (lengthOf (G := G) label.val) := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact tight _ (s.pool_spec.1 ▸ reduced.source i)
  have ind : LinearIndependent ℚ (fun i => RawPriceProgress.column ((basisRays B).get i)) := by
    simpa only [basisGet] using B.independent.comp (basisIndex B) (basisIndex B).injective
  exact answer_check sol label ht ind

theorem certified_work {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c) (label : Pinned G)
    (size : rs.length ≤ G.nE) : (certifiedWithWork s label).ops ≤ 128*(G.nE+1)^4 := by
  let reduced := SupportPivot.solve s.pool s.pool_spec.2.1
  have len : s.pool.length ≤ G.nE := by simpa [←s.pool_spec.1] using size
  have pivot := (SupportPivot.solve_work s.pool s.pool_spec.2.1).trans (Nat.mul_le_mul_right _ len)
  have output := answer_work (basisRays reduced.basis) c label (by
    simpa [basisRays] using reduced.basis.bound)
  change reduced.ops ≤ _ at pivot
  change reduced.ops+(answerWithWork _ _ _).ops ≤ _
  nlinarith only [pivot,output,Nat.zero_le G.nE,Nat.zero_le (G.nE^2),Nat.zero_le (G.nE^3)]

end Multiflow.DoubleClique.GramAnswer
