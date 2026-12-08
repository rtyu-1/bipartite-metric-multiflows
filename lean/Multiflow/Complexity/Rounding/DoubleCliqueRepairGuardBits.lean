import Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters

/-! Before entering Newton iteration, sign repair compares the negative mass
of its input with a multiple of its one-norm. Both sums are evaluated even
when the test accepts the query and the iteration is skipped. A rejected
query computes a target tolerance and its reciprocal scale before choosing
the rounding mesh and the number of steps. -/
namespace Multiflow.DoubleClique.RepairGuardBits

open Multiflow.AlgorithmArithmetic.InitialBox (negative mass l1)
open Multiflow.AlgorithmArithmeticCG (Fits)
open Multiflow.AlgorithmArithmetic.InitialCentral (symDim)
open CompactTightSystem
open private Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits
  Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private Multiflow.DoubleClique.RepairNewtonBits.signBase_bits from Multiflow.Complexity.Rounding.DoubleCliqueRepairPhaseTrace
open private Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate.naturalFits
  from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
open private Multiflow.DoubleClique.RepairTrial.tol from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private Multiflow.DoubleClique.InputPolynomial.repair_shape from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private Multiflow.DoubleClique.RepairInputRegisters.precision_width from Multiflow.Complexity.Rounding.DoubleCliqueRepairInputRegisters

/-- The first comparison in `RepairComparisonGrid.feasibleAnswer`, including
all partial sums in any enumeration of the query coordinates. -/
structure Registers {m : ℕ} (p : Fin m → ℚ) (δ : ℚ) (W : ℕ) : Prop where
  prefixSums : ∀ is : List (Fin m), is.length ≤ m →
    Fits W ((is.map (fun i => negative (p i))).sum) ∧ Fits W ((is.map (fun i => |p i|)).sum)
  negativeMass : Fits W (mass p)
  norm : Fits W (l1 p)
  tolerance : Fits W δ
  threshold : Fits W (δ*l1 p)
  phaseScale :
    Fits W ((symDim m:ℚ)+1) ∧ Fits W (4*(16:ℚ)*((symDim m:ℚ)+1)) ∧
    Fits W (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.tolerance m 16 δ) ∧
      Fits W ((4/9)/Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.tolerance m 16 δ)

theorem Registers.mono {m U W : ℕ} {p : Fin m → ℚ} {δ : ℚ}
    (r : Registers p δ U) (cap : U≤W) : Registers p δ W where
  prefixSums is len := ⟨(r.prefixSums is len).1.widen cap,(r.prefixSums is len).2.widen cap⟩
  negativeMass := r.negativeMass.widen cap
  norm := r.norm.widen cap
  tolerance := r.tolerance.widen cap
  threshold := r.threshold.widen cap
  phaseScale := ⟨r.phaseScale.1.widen cap,r.phaseScale.2.1.widen cap,
    r.phaseScale.2.2.1.widen cap,r.phaseScale.2.2.2.widen cap⟩

private theorem guard {m P T W : ℕ} {p : Fin m → ℚ} {δ : ℚ}
    (hp : ∀ i, Fits P (p i)) (ht : Fits T δ) (cap : T+(P+1)*m+3*m+14 ≤ W) : Registers p δ W := by
  have zero := (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le P)
  have neg (i) : Fits P (negative (p i)) := by
    rcases le_total (-(p i)) 0 with h|h
    · simpa only [negative,max_eq_right h] using zero
    · simpa only [negative,max_eq_left h] using (hp i).opposite
  have ab (i) : Fits P |p i| := by
    rcases le_total 0 (p i) with h|h
    · simpa only [abs_of_nonneg h] using hp i
    · simpa only [abs_of_nonpos h] using (hp i).opposite
  have sum := Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ neg
  have norm := Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ ab
  have hs : (symDim m).size ≤ 3*m := by
    have h : (symDim m).size ≤ symDim m := Nat.size_le.mpr Nat.lt_two_pow_self
    change _ ≤ m+(m+m) at h
    omega
  have dimFit := (Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate.naturalFits (symDim m)).widen hs
  have incr := dimFit.addends (show Fits 0 (1:ℚ) by norm_num [Fits])
  have den := (show Fits 6 (4*(16:ℚ)) by norm_num [Fits]).product incr
  have eta : Fits (T+(6+(3*m+0+1))) (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.tolerance m 16 δ) :=
    ht.quotient den
  have ratio := (show Fits 4 ((4:ℚ)/9) by norm_num [Fits]).quotient eta
  refine ⟨?_,sum.widen (by omega),norm.widen (by omega),ht.widen (by omega),(ht.product norm).widen (by omega),
    incr.widen (by omega),den.widen (by omega),eta.widen (by omega),ratio.widen (by omega)⟩
  intro is len
  have room := Nat.mul_le_mul_left (P+1) len
  exact ⟨(Fits.listSum is _ P (fun i _ => neg i)).widen (by omega),
    (Fits.listSum is _ P (fun i _ => ab i)).widen (by omega)⟩

/-- One original-input bound covers every pre-iteration comparison made
while repairing the sign of coefficients on the given original capacities. -/
theorem reached {n m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (q) (mem : q ∈ (PhysicalRepairExecutionWork.run hn hm c).val.queries) :
    let E := rowCount G
    let d := colCount G
    let Q := RepairSchedule.precision E d 2
    Registers (RepairWithAuxiliary.base E q) (RepairWithAuxiliary.tolerance E d Q)
      (250000000*(InputPolynomial.input G c)^5) := by
  let N := InputPolynomial.input G c
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let M := RepairTrial.count E d
  let P := 800003*N^3
  have bound (i) : Fits P (q i) := by
    have h := (RepairInputRegisters.query_registers hn hm c q mem i).2
    exact Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes ((le_max_left ..).trans h) ((le_max_right ..).trans h)
  have size : M ≤ 303*N^2 := by
    have h := Multiflow.DoubleClique.InputPolynomial.repair_shape G c 0 0 (Nat.zero_le _) (Nat.zero_le _)
    change 1+E+d+0 ≤ 101*N^2 at h
    dsimp only [M,RepairTrial.count]
    omega
  have mSize : M.size ≤ M := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=M))
  have qSize : Q.size ≤ P := by
    have h := Multiflow.DoubleClique.RepairInputRegisters.precision_width G c
    change 2*Q.size+1 ≤ P at h
    omega
  have one : Fits 0 (1:ℚ) := by norm_num [Fits]
  have two : Fits 1 (2:ℚ) := by norm_num [Fits]
  have qFit := Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate.naturalFits Q
  have mFit := Multiflow.DoubleClique.OptimizedPricing.RoundedPriceCertificate.naturalFits M
  have den := (two.product qFit).product (mFit.addends one)
  have tolFit : Fits (0+(1+Q.size+(M.size+0+1))) (RepairWithAuxiliary.tolerance E d Q) := one.quotient den
  apply guard (Multiflow.DoubleClique.RepairNewtonBits.signBase_bits q bound) tolFit
  change 0+(1+Q.size+(M.size+0+1))+(P+1)*M+3*M+14 ≤ 250000000*N^5
  have pos : 0<N := by unfold N InputPolynomial.input; omega
  have large : 1 ≤ N^5 := one_le_pow₀ pos
  have sq : N^2 ≤ N^5 := Nat.pow_le_pow_right pos (by decide)
  have cube : N^3 ≤ N^5 := Nat.pow_le_pow_right pos (by decide)
  have mult : (P+1)*M ≤ 242400909*N^5+303*N^2 := calc
    _ ≤ (800003*N^3+1)*(303*N^2) := Nat.mul_le_mul_left _ size
    _ = _ := by ring
  dsimp only [P] at qSize
  omega

/-- General capacities are doubled before sign repair. Its threshold
comparison is still bounded in terms of the original capacities. -/
theorem reached_general {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m)
    (c : Fin G.nE → ℕ) :
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let E := rowCount G
    let k := colCount G
    let Q := RepairSchedule.precision E k 2
    ∀ q ∈ (PhysicalRepairExecutionWork.run hn hm d).val.queries,
      Registers (RepairWithAuxiliary.base E q) (RepairWithAuxiliary.tolerance E k Q)
        (8000000000*(InputPolynomial.input G c)^5) := by
  dsimp only
  intro q mem
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have cap : InputPolynomial.input G d ≤ 2*InputPolynomial.input G c := by
    have h := InputPolynomial.doubled_bits (G:=G) c
    change (Finset.univ.sup d).size ≤ (Finset.univ.sup c).size+1 at h
    unfold InputPolynomial.input
    omega
  apply (reached hn hm d q mem).mono
  calc
    _ ≤ 250000000*(2*InputPolynomial.input G c)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 5)
    _ = _ := by ring

end Multiflow.DoubleClique.RepairGuardBits
