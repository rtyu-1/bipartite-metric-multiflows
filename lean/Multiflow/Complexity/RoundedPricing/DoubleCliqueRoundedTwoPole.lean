import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPoleCone

/-! An arbitrary-capacity two-pole input uses the rounded price and sparse
sign recovery only once. Its checked certificate initializes a measured cone.
Each retained unit residual has a path-producing integral-grid solution. -/
namespace Multiflow.DoubleClique.RoundedTwoPole
open Island Island.EdgePriceQuery OptimizedPricing GeneratorAssembly GeneratorChannels
open CapacityRays CapacityReduction SparseCapacityReduction
open AlgorithmArithmeticSparse (Work)
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
open private basis_rate from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedSolveWork
open private amount from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPoleCone
variable {r : ℕ} [NeZero r]

private def certificate (G : Network 2 r) (c : Fin G.nE → ℕ) : Work {a : Answer G // a.check c=true} :=
  let price := RoundedPriceLedger.solve (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c
  let recover := (RoundedSolveWork.atLabel (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c price.label).val
  ⟨recover.result,price.oracleOps+price.projectionOps+price.stepOps+recover.signOps+recover.basisOps⟩

theorem certificate_value (G : Network 2 r) (c : Fin G.nE→ℕ) :
    (certificate G c).value=RoundedOriginalSolver.certificate (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c := by
  dsimp only [certificate]
  rw [(RoundedSolveWork.atLabel ..).property,RoundedSolveWork.price_label]
  rfl

private def openingCoefficient := 2000000000000000+3160000000000000000000+6401029000

private theorem opening_cost (G : Network 2 r) (c : Fin G.nE→ℕ) :
    (certificate G c).ops ≤ openingCoefficient*scale G := by
  let hn : 0<2 := by decide
  let hm := Nat.pos_of_ne_zero (NeZero.ne r)
  let N := inputSize G
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 N
  let l := 1+Nat.clog 2 s
  have sn : s≤N := by dsimp [s,N,inputSize];omega
  have ll : l≤L := Nat.add_le_add_left (Nat.clog_mono_right 2 sn) 1
  have lp : 0<L := by dsimp [L];omega
  have logGrow (i : ℕ) (h : i≤13) : l^i≤L^13 :=
    (Nat.pow_le_pow_left ll _).trans (Nat.pow_le_pow_right lp h)
  have small (i : ℕ) (hi : i≤13) : s^4*l^i≤scale G :=
    Nat.mul_le_mul ((Nat.pow_le_pow_left sn 4).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) (logGrow _ hi)
  have large : s^4*(s.sqrt+1)*l^7≤scale G :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left sn 4) (Nat.add_le_add_right (Nat.sqrt_le_sqrt sn) 1))
      (logGrow _ (by decide))
  let price := RoundedPriceLedger.solve hn hm c
  let basis := (RoundedSolveWork.atLabel hn hm c price.label).val
  have pay := RoundedPriceLedger.work hn hm c
  change price.oracleOps+price.projectionOps+price.stepOps≤2000000000000000*s^4*l^6 at pay
  have first := pay.trans ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (small 6 (by decide))))
  have ph := basis.sign_le
  change basis.signOps≤3160000000000000000000*s^4*(s.sqrt+1)*l^7 at ph
  have sign := ph.trans ((by ring : 3160000000000000000000*s^4*(s.sqrt+1)*l^7=
    3160000000000000000000*(s^4*(s.sqrt+1)*l^7)).le.trans (Nat.mul_le_mul_left _ large))
  have last := (basis.basis_le.trans (basis_rate G)).trans (Nat.mul_le_mul_left _ (small 4 (by decide)))
  change _+basis.signOps+basis.basisOps≤_
  simp only [openingCoefficient,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add first sign) last

def finish (G : Network 2 r) (c : Fin G.nE→ℕ) (even : InnerEuler G c)
    (cert : {a : Answer G // a.check c=true}) : Work (GridReweight.Output G c 1) :=
  let a := initial G cert.val
  let valid := check_initial G c _ cert.property
  let P := prepareCone c even a valid
  let out := assemble (S:=P.setup.value) P.generators (admissible a valid)
  ⟨out.answer,P.ops+out.toCharges.ops⟩

private theorem finish_work (G : Network 2 r) (c : Fin G.nE→ℕ) (even : InnerEuler G c)
    (cert : {a : Answer G // a.check c=true}) (size : cert.val.paths.length ≤ LaneClass.count 2 r*G.nE) :
    (finish G c even cert).ops≤(41001209+4+coneCoefficient)*scale G := by
  let a := initial G cert.val
  let ok := check_initial G c _ cert.property
  let P := prepareCone c even a ok
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  have pos : 0<N := by dsimp [N,inputSize];omega
  have lp : 0<L := by dsimp [L];omega
  have ep : G.nE+1≤N := by dsimp [N,inputSize];omega
  have grow {i j : ℕ} (hi : i≤4) (hj : j≤13) : N^i*L^j≤scale G :=
    Nat.mul_le_mul ((Nat.pow_le_pow_right pos hi).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      (Nat.pow_le_pow_right lp hj)
  have setup := frame_and_cone_work c even a ok size
  change P.setup.ops+P.setup.value.run.work≤41001209*N^4*L^4 at setup
  have scan := P.generators.read_bound P.setup.value
  have read : P.generators.readOps≤4*scale G :=
    scan.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ep 3).trans (by simpa using grow (i:=3) (j:=0) (by decide) (by decide))))
  have base : P.setup.ops+P.generators.descentOps≤41001209*scale G := by
    rw [P.generators.descent_eq]
    exact setup.trans ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (grow (by decide) (by decide))))
  have run := amount P.generators (admissible a ok) (frameReport_modulus c even a ok)
  change P.setup.ops+P.generators.descentOps+P.generators.readOps+_≤_
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add base read) run

def euler (G : Network 2 r) (c : Fin G.nE→ℕ) (even : InnerEuler G c) : Work (GridReweight.Output G c 1) :=
  let first := certificate G c
  let finish := finish G c even first.value
  ⟨finish.value,first.ops+finish.ops⟩

def general (G : Network 2 r) (c : Fin G.nE→ℕ) : Work (GridReweight.Output G c 2) := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have eq : d=doubleCapacity (G:=G) c := StrongSparseSpectrum.doubledTable_eq c
  let out := euler G d (eq.symm ▸ innerEuler_doubleCapacity c)
  exact ⟨⟨out.value.val,from_doubled 1 (by decide) c out.value.val (eq ▸ out.value.property.1)⟩,G.nE+out.ops⟩

def coefficient := 1+openingCoefficient+(41001209+4+coneCoefficient)

def budget (G : Network 2 r) := coefficient*scale G

theorem euler_rows (G : Network 2 r) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    (euler G c even).value.val.length≤3*G.nE^2 := by
  apply assemble_rows

theorem general_rows (G : Network 2 r) (c : Fin G.nE→ℕ) :
    (general G c).value.val.length≤3*G.nE^2 := by
  apply euler_rows

private theorem initial_total (G : Network 2 r) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    (euler G c even).ops≤(openingCoefficient+(41001209+4+coneCoefficient))*scale G := by
  have len : (certificate G c).value.val.paths.length≤LaneClass.count 2 r*G.nE := by
    rw [certificate_value]
    apply RoundedSolveWork.certificate_length
  simpa only [euler,Nat.add_mul] using Nat.add_le_add (opening_cost G c) (finish_work G c even _ len)

theorem euler_work (G : Network 2 r) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    (euler G c even).ops≤budget G := by
  have fee := initial_total G c even
  dsimp only [budget,coefficient]
  simp only [Nat.add_mul,Nat.one_mul] at fee ⊢
  omega

theorem general_work (G : Network 2 r) (c : Fin G.nE→ℕ) :
    (general G c).ops≤budget G := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have eq : d=doubleCapacity (G:=G) c := StrongSparseSpectrum.doubledTable_eq c
  let eu := eq.symm ▸ innerEuler_doubleCapacity c
  have child := initial_total G d eu
  let N := inputSize G
  have e : G.nE≤N := by dsimp [N,inputSize];omega
  have first : N≤N^4 := Nat.le_self_pow (by decide) _
  have log : 0<(1+Nat.clog 2 N)^13 := pow_pos (by omega) _
  have width : G.nE≤scale G := (e.trans first).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ log))
  change G.nE+(euler G d eu).ops≤coefficient*scale G
  simp only [coefficient,Nat.add_mul,Nat.one_mul] at child ⊢
  omega

end Multiflow.DoubleClique.RoundedTwoPole
