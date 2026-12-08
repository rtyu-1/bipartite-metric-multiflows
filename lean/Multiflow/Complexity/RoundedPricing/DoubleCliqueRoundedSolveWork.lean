import Multiflow.Optimization.FlowRecovery.DoubleCliqueGridFinishWork
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOriginalSolver
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedSignWork
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceLedger

/-! Arithmetic charged on the same rounded original-input calculation that
returns the physical paths. The ledger records the price and its mesh on each visited query, the
sparse system and complete rounded sign solve on the selected label, basis
encoding, physical decoding, and the grid or cone branch consuming those rows. -/
namespace Multiflow.DoubleClique.RoundedSolveWork

open Island Island.EdgePriceQuery GeneratorAssembly GeneratorChannels ClassifiedOriginal
open CompactTightSystem OptimizedPricing
open private cast_rhs from Multiflow.Algorithm.Recursion.DoubleCliqueStrongOriginalBackend
variable {n m : ℕ} {G : Network n m}

def basisBudget (G : Network n m) :=
  SparseCoefficients.compactSetupBudget G +
    64*(1+rowCount G+colCount G)^4 + CompactBasisRead.decodeBudget G

structure Recovery (G : Network n m) (c : Fin G.nE → ℕ) where
  result : {a : Answer G // a.check c = true}
  signOps : ℕ
  basisOps : ℕ
  basis_le : basisOps ≤ basisBudget G
  sign_le : let s := 1+G.nV+G.nE
    signOps ≤ 3160000000000000000000*s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^7

/-- Materialize the price label's sparse table. Its signed right-hand-side
solve supplies the point used by the basis encoder and the physical decoder. -/
def atLabel (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (label : {f : Pinned G // f ∈ minimizers G c}) :
    {r : Recovery G c // r.result = RoundedOriginalSolver.atLabel hn hm c label} := by
  let setup := SparseCoefficients.compactMeasured hn label.val
  let t := setup.value
  let C := t.coeff
  have same : C=matrix hn label.val := SparseCoefficients.compact_coeff hn label.val
  have sparse : KernelSnap.rational C=AlgorithmArithmetic.InitialCentral.SparseNewton.matrix t.cells := by
    rw [same]; exact (SparseCoefficients.compact_matrix hn label.val).symm
  have small (i j) : |C i j| ≤ 1 := same ▸ entry_bound hn label.val _ _
  let b := Vector.ofFn (CompactTightRead.rhs G c)
  have read (i : Fin (rowCount G)) : b[i] = CompactTightRead.rhs G c i := Vector.getElem_ofFn i.isLt
  have possible : ∃ z, (KernelSnap.rational C).mulVec z=(fun i : Fin (rowCount G) => (b[i]:ℚ)) ∧ ∀ i, 0≤z i := by
    obtain ⟨z,nn,eqn⟩ := feasible hn hm c label.val label.property
    refine ⟨z,?_,nn⟩
    rw [same]; simpa only [read,cast_rhs] using eqn
  let trace := RoundedSignWork.solveRhs C t.cells sparse 1 small
    (fun i : Fin (rowCount G) => (b[i]:ℚ)) possible
  let z := trace.val.value
  let enc := CompactBasisWeights.encode C (fun i : Fin (rowCount G) => b[i])
    z.point z.affine z.nonnegative
  have fixed : (fun i : Fin (rowCount G) => b[i]) = CompactTightRead.rhs G c := funext read
  let dec := CompactBasisRead.certified C same (fixed ▸ enc.val.value)
  refine ⟨⟨dec.value,trace.val.ops,setup.ops+enc.val.ops+dec.ops,
    Nat.add_le_add (Nat.add_le_add (SparseCoefficients.compact_ops hn label.val) enc.property) dec.ops_le,
    trace.val.ops_le.trans (RoundedSignWork.physical G hn label.val)⟩,?_⟩
  dsimp only [dec,enc,z]
  rw [trace.property]
  rfl

theorem certificate_length (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (RoundedOriginalSolver.certificate hn hm c).val.paths.length ≤ LaneClass.count n m * G.nE := by
  unfold RoundedOriginalSolver.certificate RoundedOriginalSolver.atLabel RoundedOriginalSolver.atStoredLabelWith
  dsimp only
  apply CompactBasisRead.certified_length

theorem finish_value (solve : UnitMethod n m) (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (cert : {a : Answer G // a.check c = true}) :
    (GridFinishWork.run solve c even cert).answer = RoundedOriginalSolver.finish solve G c even cert := by
  unfold GridFinishWork.run RoundedOriginalSolver.finish
  dsimp only
  split <;> rename_i h <;> rw [h]

structure Receipt (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) extends Report G c k where
  priceOps : ℕ
  signOps : ℕ
  basisOps : ℕ

def Receipt.recorded {c : Fin G.nE → ℕ} {k : ℕ} (r : Receipt G c k) :=
  r.priceOps+r.signOps+r.basisOps+r.toCharges.ops

def euler (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) : Receipt G c 2 :=
  let price := RoundedPriceLedger.solve hn hm c
  let basis := (atLabel hn hm c price.label).val
  let path := GridFinishWork.run solve c even basis.result
  ⟨path, price.oracleOps+price.projectionOps+price.stepOps,
    basis.signOps,basis.basisOps⟩

private def fromDoubled (c d : Fin G.nE → ℕ) (eq : d=doubleCapacity (G:=G) c)
    (r : Receipt G d 2) : Receipt G c 4 := by
  let ans := r.answer
  exact ⟨⟨{r.toCharges with doublingOps:=G.nE},⟨ans.val,
    from_doubled 2 (by decide) c ans.val (eq ▸ ans.property.1)⟩⟩,
    r.priceOps,r.signOps,r.basisOps⟩

def general (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) (c : Fin G.nE → ℕ) : Receipt G c 4 :=
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have eq : d=doubleCapacity (G:=G) c := StrongSparseSpectrum.doubledTable_eq c
  fromDoubled c d eq (euler hn hm solve d (eq.symm ▸ innerEuler_doubleCapacity c))

theorem price_label (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (RoundedPriceLedger.solve hn hm c).label = (RoundedGridReply.original hn hm c).1 :=
  congrArg Prod.fst (RoundedPriceLedger.view hn hm c)

theorem euler_value (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) :
    (euler hn hm solve c even).answer = RoundedOriginalSolver.eulerWith hn hm solve G c even := by
  change (GridFinishWork.run solve c even _).answer = _
  rw [finish_value,(atLabel ..).property,price_label]
  rfl

theorem general_value (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) (c : Fin G.nE → ℕ) :
    (general hn hm solve c).answer = RoundedOriginalSolver.generalWith hn hm solve G c := by
  apply Subtype.ext
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have eq : d=doubleCapacity (G:=G) c := StrongSparseSpectrum.doubledTable_eq c
  let even : InnerEuler G d := eq.symm ▸ innerEuler_doubleCapacity c
  exact congrArg (fun r : GridReweight.Output G d 2 => r.val) (euler_value hn hm solve d even)

def coefficient := 3160002000006442030621 + switchCoefficient 2 + prepCoefficient

private theorem basis_rate (G : Network n m) :
    let s := 1+G.nV+G.nE
    basisBudget G ≤ 6401029000*(s^4*(1+Nat.clog 2 s)^4) := by
  let s := 1+G.nV+G.nE
  let l := 1+Nat.clog 2 s
  have sp : 0<s := by dsimp [s]; omega
  have lp : 0<l := by dsimp [l]; omega
  have low : s^3*l^3 ≤ s^4*l^4 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right sp (by decide)) (Nat.pow_le_pow_right lp (by decide))
  have setup := SparseCoefficients.compactSetupBudget_poly G
  have basis := CompactRepairBudget.encoding G
  have read := CompactBasisRead.decodeBudget_graph G
  change SparseCoefficients.compactSetupBudget G ≤ 5000*s^4*l^4 at setup
  change 64*(1+rowCount G+colCount G)^4 ≤ 6400000000*s^4*l^4 at basis
  change CompactBasisRead.decodeBudget G ≤ 1024000*s^3*l^3 at read
  change SparseCoefficients.compactSetupBudget G + _ + _ ≤ 6401029000*(s^4*l^4)
  nlinarith only [setup,basis,read,low]

/-- Capacity-independent bound on the listed nonrecursive components. The
recursive unit charge is the observed sum from the selected cone branches. -/
theorem euler_recorded (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) :
    let r := euler hn hm solve c even
    let N := inputSize G
    r.recorded ≤ r.unitOps + coefficient*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^10) := by
  let s := 1+G.nV+G.nE
  let N := inputSize G
  let l := 1+Nat.clog 2 s
  let L := 1+Nat.clog 2 N
  let X := N^4*(N.sqrt+1)*L^10
  have sn : s≤N := by dsimp [s,N,inputSize]; omega
  have ll : l≤L := Nat.add_le_add_left (Nat.clog_mono_right 2 sn) 1
  have lp : 0<L := by dsimp [L]; omega
  have logGrow (i : ℕ) (hi : i≤10) : l^i≤L^10 :=
    (Nat.pow_le_pow_left ll i).trans (Nat.pow_le_pow_right lp hi)
  have axis : N^4*L^10 ≤ X := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
  have small (i : ℕ) (hi : i≤10) : s^4*l^i≤X :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left sn 4) (logGrow i hi)).trans axis
  have large : s^4*(s.sqrt+1)*l^7≤X :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left sn 4) (Nat.add_le_add_right (Nat.sqrt_le_sqrt sn) 1))
      (logGrow 7 (by decide))
  let price := RoundedPriceLedger.solve hn hm c
  let basis := (atLabel hn hm c price.label).val
  let path := GridFinishWork.run solve c even basis.result
  have cert : basis.result = RoundedOriginalSolver.certificate hn hm c := by
    change (atLabel hn hm c _).val.result = _
    rw [(atLabel ..).property,price_label]
    rfl
  have pay := RoundedPriceLedger.work hn hm c
  change price.oracleOps+price.projectionOps+price.stepOps ≤ 2000000000000000*s^4*l^6 at pay
  have p := pay.trans ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (small 6 (by decide))))
  have ph := basis.sign_le
  change basis.signOps ≤ 3160000000000000000000*s^4*(s.sqrt+1)*l^7 at ph
  have aligned := ph.trans ((by ring : 3160000000000000000000*s^4*(s.sqrt+1)*l^7 =
    3160000000000000000000*(s^4*(s.sqrt+1)*l^7)).le.trans (Nat.mul_le_mul_left _ large))
  have b := (basis.basis_le.trans (basis_rate G)).trans (Nat.mul_le_mul_left _ (small 4 (by decide)))
  have size : basis.result.val.paths.length ≤ LaneClass.count n m*G.nE := cert ▸ certificate_length hn hm c
  have finish := GridFinishWork.overhead solve c even basis.result size
  change path.toCharges.ops ≤ path.unitOps+(41001621+switchCoefficient 2+prepCoefficient)*(N^4*L^10) at finish
  have fin := finish.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ axis) path.unitOps)
  change (price.oracleOps+price.projectionOps+price.stepOps)+basis.signOps+basis.basisOps+path.toCharges.ops ≤ path.unitOps+coefficient*X
  simp only [coefficient,Nat.add_mul] at fin ⊢
  omega

private theorem fromDoubled_work (c d : Fin G.nE → ℕ) (eq : d=doubleCapacity (G:=G) c)
    (r : Receipt G d 2) {budget : ℕ} (paid : r.recorded≤r.unitOps+budget) :
    (fromDoubled c d eq r).recorded ≤ (fromDoubled c d eq r).unitOps+budget+G.nE := by
  change r.priceOps+r.signOps+r.basisOps+({r.toCharges with doublingOps := G.nE} : Charges).ops ≤ _
  change r.priceOps+r.signOps+r.basisOps+r.toCharges.ops≤r.unitOps+budget at paid
  dsimp only [Charges.ops] at paid ⊢
  change _ ≤ r.unitOps+budget+G.nE
  omega

/-- The general wrapper uses the same rows and charges one doubling per physical edge. -/
theorem general_recorded (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) (c : Fin G.nE → ℕ) :
    let r := general hn hm solve c
    let N := inputSize G
    r.recorded ≤ r.unitOps + coefficient*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^10) + G.nE := by
  unfold general
  apply fromDoubled_work
  exact euler_recorded ..

/-- Rate on both grids once the supplied recursive unit solver is bounded. -/
def totalBudget (G : Network n m) (C e : ℕ) :=
  let N := inputSize G
  (GeneratorUnitRate.coefficient C e + coefficient + 1) *
    (N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^(max 10 (7+e)))

private theorem collect (G : Network n m) (C e : ℕ) {ops unit : ℕ}
    (recorded : let N := inputSize G
      ops ≤ unit + coefficient*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^10) + G.nE)
    (paid : let N := inputSize G
      unit ≤ GeneratorUnitRate.coefficient C e*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^(7+e)) :
    ops ≤ totalBudget G C e := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let W := N^4*(N.sqrt+1)*L^(max 10 (7+e))
  have lp : 0<L := by dsimp [L]; omega
  have low : N^4*(N.sqrt+1)*L^10≤W :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (Nat.le_max_left ..))
  have high : N^4*(N.sqrt+1)*L^(7+e)≤W :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (Nat.le_max_right ..))
  have edges : G.nE≤N := by dsimp [N,inputSize]; omega
  have edge : G.nE≤W := calc
    G.nE ≤ N := edges
    _ ≤ N^4 := Nat.le_self_pow (by decide : 4≠0) N
    _ ≤ N^4*(N.sqrt+1) := Nat.le_mul_of_pos_right (N^4) (Nat.succ_pos N.sqrt)
    _ ≤ N^4*(N.sqrt+1)*L^(max 10 (7+e)) :=
      Nat.le_mul_of_pos_right (N^4*(N.sqrt+1)) (pow_pos lp (max 10 (7+e)))
  change unit ≤ GeneratorUnitRate.coefficient C e*N^4*(N.sqrt+1)*L^(7+e) at paid
  have a : unit≤GeneratorUnitRate.coefficient C e*W := paid.trans
    ((by ring : GeneratorUnitRate.coefficient C e*N^4*(N.sqrt+1)*L^(7+e) =
      GeneratorUnitRate.coefficient C e*(N^4*(N.sqrt+1)*L^(7+e))).le.trans (Nat.mul_le_mul_left _ high))
  have b := Nat.mul_le_mul_left coefficient low
  change ops≤unit+coefficient*(N^4*(N.sqrt+1)*L^10)+G.nE at recorded
  change ops≤(GeneratorUnitRate.coefficient C e+coefficient+1)*W
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem euler_total (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) {C e : ℕ}
    (bound : UnitBound solve C e) (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    (euler hn hm solve c even).recorded ≤ totalBudget G C e :=
  collect G C e ((euler_recorded hn hm solve c even).trans (Nat.le_add_right _ G.nE))
    (GridFinishWork.unit_work solve bound c even _)

theorem general_total (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) {C e : ℕ}
    (bound : UnitBound solve C e) (c : Fin G.nE → ℕ) :
    (general hn hm solve c).recorded ≤ totalBudget G C e := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have eq : d=doubleCapacity (G:=G) c := StrongSparseSpectrum.doubledTable_eq c
  let even : InnerEuler G d := eq.symm ▸ innerEuler_doubleCapacity c
  let cert := (atLabel hn hm d (RoundedPriceLedger.solve hn hm d).label).val.result
  have payment := GridFinishWork.unit_work solve bound d even cert
  exact collect G C e (general_recorded hn hm solve c) payment

end Multiflow.DoubleClique.RoundedSolveWork
