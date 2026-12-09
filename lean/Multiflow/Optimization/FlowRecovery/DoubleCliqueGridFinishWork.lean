import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalUnitRate

/-! Postprocessing a checked rational certificate. The grid hit and the cone
fallback keep the physical paths and the charges of the same computation.
The cost bound separates the recursive unit calls, independently of which
certified pricing and recovery algorithm supplied the initial paths. -/
namespace Multiflow.DoubleClique.GridFinishWork

open Island Island.EdgePriceQuery CapacityReduction SparseCapacityReduction
open ClassifiedOriginal GeneratorChannels
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
open private ClassifiedOriginal.assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal

variable {n m : ℕ} {G : Network n m}

/-- Charges start at the grid test, after the input certificate has been computed. -/
def run (solve : UnitMethod n m) (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (cert : {a : Answer G // a.check c = true}) : Report G c 2 :=
  let test := GridReweight.attempt (by decide : 0 < 2) c cert.val cert.property
  match test.value with
  | some answer => { answer, initialOps := test.ops }
  | none =>
    let a := initial G cert.val
    let valid := check_initial G c _ cert.property
    let P := prepareCone c even a valid
    let assembled := ClassifiedOriginal.assembleWith (S := P.setup.value) solve
      P.generators (admissible a valid)
    { assembled with initialOps := test.ops, prepareOps := P.ops }

private theorem test_cost (c : Fin G.nE → ℕ) (cert : {a : Answer G // a.check c = true})
    (size : cert.val.paths.length ≤ LaneClass.count n m * G.nE) :
    (GridReweight.attempt (by decide : 0 < 2) c cert.val cert.property).ops ≤
      210 * (inputSize G)^4 := by
  let N := inputSize G
  have terms : n+m ≤ G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have classes : LaneClass.count n m ≤ 6*N := by
    have hn := Nat.log2_le_self n
    have hm := Nat.log2_le_self m
    dsimp [LaneClass.count, OptimizedPricing.SparseNewton.k, N, inputSize]
    omega
  have edges : G.nE ≤ N := by dsimp [N,inputSize]; omega
  have vertices : G.nV+1 ≤ N := by dsimp [N,inputSize]; omega
  have pos : 0 < N := by dsimp [N,inputSize]; omega
  have rows : cert.val.paths.length ≤ 6*N^2 :=
    size.trans ((Nat.mul_le_mul classes edges).trans_eq (by ring))
  have two := Nat.pow_le_pow_right pos (by decide : 2 ≤ 4)
  have four : N ≤ N^4 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 4)
  have one : 1 ≤ N^4 := Nat.pow_pos pos
  have parse := Nat.mul_le_mul rows (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left vertices 2))
  have bound := GridReweight.attempt_work (by decide : 0 < 2) c cert.val cert.property
  change _ ≤ 210*N^4
  nlinarith only [bound, parse, rows, two, four, one, vertices]

private theorem mono_rate {s N l L i j : ℕ} (sn : s ≤ N) (lL : l ≤ L)
    (np : 0 < N) (lp : 0 < L) (hi : i ≤ 4) (hj : j ≤ 10) :
    s^i*l^j ≤ N^4*L^10 :=
  Nat.mul_le_mul ((Nat.pow_le_pow_left sn _).trans (Nat.pow_le_pow_right np hi))
    ((Nat.pow_le_pow_left lL _).trans (Nat.pow_le_pow_right lp hj))

/-- All nonrecursive arithmetic on the original input after receiving the
certificate, including the test, the entire cone, the physical path reads
on its pieces and the final writes. -/
theorem overhead (solve : UnitMethod n m) (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (cert : {a : Answer G // a.check c = true})
    (size : cert.val.paths.length ≤ LaneClass.count n m * G.nE) :
    let N := inputSize G
    let out := run solve c even cert
    out.toCharges.ops ≤ out.unitOps +
      (41001621 + switchCoefficient 2 + prepCoefficient) * (N^4*(1+Nat.clog 2 N)^10) := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let X := N^4*L^10
  let s := 1+G.nV+G.nE
  let l := 1+Nat.clog 2 s
  have sn : s ≤ N := by dsimp [s,N,inputSize]; omega
  have lL : l ≤ L := Nat.add_le_add_left (Nat.clog_mono_right 2 sn) 1
  have np : 0 < N := by dsimp [N,inputSize]; omega
  have lp : 0 < L := by dsimp [L]; omega
  have base : N^4 ≤ X := Nat.le_mul_of_pos_right _ (Nat.pow_pos lp)
  have cube : N^3 ≤ X := (Nat.pow_le_pow_right np (by decide : 3 ≤ 4)).trans base
  have ok := check_initial G c cert.val cert.property
  let P := prepareCone c even (initial G cert.val) ok
  let t := ClassifiedOriginal.assembleWith (S := P.setup.value) solve P.generators
    (admissible (initial G cert.val) ok)
  let test := GridReweight.attempt (by decide : 0 < 2) c cert.val cert.property
  have checkCost : test.ops ≤ 210*X :=
    (test_cost c cert size).trans (Nat.mul_le_mul_left 210 base)
  have con := frame_and_cone_work c even (initial G cert.val) ok size
  have steps : P.setup.ops+P.generators.descentOps ≤ 41001209*(N^4*L^4) := by
    rw [P.generators.descent_eq]; simpa only [Nat.mul_assoc] using con
  have em : G.nE+1 ≤ N := by dsimp [N,inputSize]; omega
  have scan : P.generators.readOps ≤ 4*X :=
    (P.generators.read_bound P.setup.value).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left em 3).trans cube))
  have coneRate : N^4*L^4 ≤ X := mono_rate le_rfl le_rfl np lp (by decide) (by decide)
  have setupCost : P.ops ≤ 41001213*X := by
    have tr := steps.trans (Nat.mul_le_mul_left 41001209 coneRate)
    change P.setup.ops + P.generators.descentOps + P.generators.readOps ≤ _
    omega
  obtain ⟨read, out, sw⟩ := assembleWith_external (S := P.setup.value) solve P.generators
    (admissible (initial G cert.val) ok)
  have readFee : t.originalReadOps ≤ 192 * X := by
    have small : s^3*l ≤ X := by
      simpa only [pow_one] using (mono_rate (i:=3) (j:=1) sn lL np lp (by decide) (by decide))
    change t.originalReadOps ≤ 192*s^3*l at read
    exact read.trans ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ small))
  have ee : G.nE ≤ N := by omega
  have sqr : G.nE*(G.nE+1) ≤ N^2 := (Nat.mul_le_mul ee em).trans_eq (by ring)
  have rows : ConeTagGrid.outputBudget G 2 ≤ 3*N^2 := by
    unfold ConeTagGrid.outputBudget
    have := ee.trans (Nat.le_self_pow (by decide : 2≠0) N)
    omega
  have outFee : t.outputOps ≤ 6*X :=
    out.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 ee) rows).trans
      ((show (2*N)*(3*N^2) = 6*N^3 by ring).le.trans (Nat.mul_le_mul_left 6 cube)))
  have swFee : t.switchOps ≤ switchCoefficient 2*X := by
    change t.switchOps ≤ switchCoefficient 2*N^4*L^10 at sw
    simpa only [X,Nat.mul_assoc] using sw
  have gen := assembleWith_generator_prep (S := P.setup.value) solve P.generators
    (admissible (initial G cert.val) ok) (frameReport_modulus c even (initial G cert.val) ok)
  have genFee : t.generatorPrepOps ≤ prepCoefficient*X := by
    change t.generatorPrepOps ≤ prepCoefficient*N^4*L^3 at gen
    have z : N^4*L^3 ≤ X := mono_rate le_rfl le_rfl np lp (by decide) (by decide)
    exact gen.trans ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ z))
  change _ ≤ _ + (41001621 + switchCoefficient 2 + prepCoefficient)*X
  rw [Nat.add_mul,Nat.add_mul]
  unfold run
  dsimp only
  split
  · change test.ops+0+0+0+0+0+0+0 ≤ 0+_
    omega
  · change test.ops+P.ops+t.generatorPrepOps+t.unitOps+t.originalReadOps+t.switchOps+t.outputOps+0 ≤ t.unitOps+_
    omega

/-- The charged calls occur precisely in the cone branch. A bound for the
supplied unit method therefore composes with the generator size account. -/
theorem unit_work (solve : UnitMethod n m) {C e : ℕ} (bound : UnitBound solve C e)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) (cert : {a : Answer G // a.check c = true}) :
    let N := inputSize G
    (run solve c even cert).unitOps ≤
      GeneratorUnitRate.coefficient C e*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^(7+e) := by
  unfold run
  dsimp only
  split
  · exact Nat.zero_le _
  · apply assembleWith_unit_work solve bound

end Multiflow.DoubleClique.GridFinishWork
