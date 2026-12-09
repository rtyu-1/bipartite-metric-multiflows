import Multiflow.Complexity.Rounding.DoubleCliqueSignReader
import Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial

/-! Dimension and coefficient-height bounds for the sign-repair precision
and the number of symmetric Phase I Newton iterations. -/
namespace Multiflow.DoubleClique.RepairSchedule
open Multiflow.AlgorithmArithmetic
open Multiflow.AlgorithmArithmeticSparse.Newton
open InitialCentral
open private tol from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private cofactorBound from Multiflow.Optimization.SupportReduction.DoubleCliqueKernelSnap

def size (E d : ℕ) := 2+E+d
def logarithm (E d M : ℕ) := 1+Nat.clog 2 (size E d+M)
def scale (E d M : ℕ) := 1+d*SignReader.height E d M+
  d*((E+1).factorial*((E+1)*M^2+1)^(E+1))+KernelSnap.factor E M
def precision (E d M : ℕ) :=
  let K := scale E d M
  64*(d+1)^2*K^3*(32*(d+1)*K^3+1)

theorem scale_pos (E d M : ℕ) : 0<scale E d M := by unfold scale; omega
theorem precision_pos (E d M : ℕ) : 0<precision E d M := by
  have := scale_pos E d M
  unfold precision; positivity

private abbrev lg := Nat.clog 2
private theorem prod_log (a b : ℕ) : lg (a*b) ≤ lg a+lg b := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

private theorem sum_log (a b : ℕ) : lg (a+b) ≤ 1+lg a+lg b := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
  have ha := Nat.le_pow_clog (by decide : 1<2) a
  have hb := Nat.le_pow_clog (by decide : 1<2) b
  have pa := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right (lg a) (lg b))
  have pb := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left (lg b) (lg a))
  change a ≤ 2^lg a at ha
  change b ≤ 2^lg b at hb
  change a+b ≤ 2^(1+lg a+lg b)
  rw [Nat.add_assoc,pow_add,pow_one]
  omega

private theorem power_log (a k : ℕ) : lg (a^k) ≤ k*lg a := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
  rw [Nat.mul_comm k _,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) a) k

private theorem fac_log (a : ℕ) : lg a.factorial ≤ a*lg a :=
  (Nat.clog_mono_right 2 a.factorial_le_pow).trans (power_log ..)

private theorem uniform_log (E d M : ℕ) {a : ℕ} (h : a ≤ size E d+M) :
    lg a ≤ logarithm E d M := (Nat.clog_mono_right 2 h).trans (Nat.le_add_left ..)

private theorem base_log (v M L : ℕ) (hv : lg v ≤ L) (hm : lg M ≤ L) (lp : 1≤L) :
    lg (v*M^2+1) ≤ 4*L := by
  have a := sum_log (v*M^2) 1
  have b := prod_log v (M^2)
  have c := power_log M 2
  have z : lg 1 = 0 := Nat.clog_one_right _
  omega

/-- The coefficient-bound factorial is absorbed into the dimension
multiplying the single graph-height logarithm. -/
theorem scale_log (E d M : ℕ) :
    lg (scale E d M) ≤ 60*(size E d)*logarithm E d M := by
  let s := size E d
  let L := logarithm E d M
  let t := s*L
  have sp : 1≤s := by dsimp [s,size];omega
  have lp : 1≤L := by dsimp [L,logarithm];omega
  have st : L≤t := Nat.le_mul_of_pos_left _ sp
  have ep : E+1≤s := by dsimp [s,size];omega
  have es : E≤s := by omega
  have a := uniform_log E d M (a:=E) (by dsimp [size];omega)
  have b := uniform_log E d M (a:=E+1) (by dsimp [size];omega)
  have c := uniform_log E d M (a:=d) (by dsimp [size];omega)
  have m := uniform_log E d M (a:=M) (by omega)
  change lg E ≤ L at a
  change lg (E+1) ≤ L at b
  change lg d ≤ L at c
  change lg M ≤ L at m
  have norm (v : ℕ) (vs : v≤s) (vl : lg v≤L) :
      lg (v.factorial*(v*M^2+1)^v) ≤ 5*t := by
    have f := (fac_log v).trans (Nat.mul_le_mul vs vl)
    have pw := (power_log (v*M^2+1) v).trans (Nat.mul_le_mul vs (base_log v M L vl m lp))
    have z := prod_log v.factorial ((v*M^2+1)^v)
    change _ ≤ 5*(s*L)
    nlinarith only [f,pw,z]
  have hn := norm E es a
  change lg (cofactorBound E M) ≤ 5*t at hn
  have hf := norm (E+1) ep b
  let F := KernelSnap.factor E M
  have fl : lg F ≤ 8*t := by
    have l0 := prod_log E M
    have l1 := prod_log (cofactorBound E M) (E*M)
    have l2 := prod_log E (cofactorBound E M*(E*M))
    change lg (E*(cofactorBound E M*(E*M))) ≤ 8*t
    omega
  have ht : 1≤t := lp.trans st
  have h : lg (SignReader.height E d M) ≤ 36*t := by
    have z0 := prod_log F M
    have z1 := prod_log M (F*M)
    have z2 := prod_log d (M*(F*M))
    have z3 := sum_log M (d*(M*(F*M)))
    have z4 := prod_log F (M+d*(M*(F*M)))
    have z5 := sum_log (F*M) (F*(M+d*(M*(F*M))))
    change lg (F*M+F*(M+d*(M*(F*M)))) ≤ _
    omega
  let H := SignReader.height E d M
  let J := (E+1).factorial*((E+1)*M^2+1)^(E+1)
  have p0 := prod_log d H
  have p1 := prod_log d J
  have s0 := sum_log 1 (d*H)
  have s1 := sum_log (1+d*H) (d*J)
  have s2 := sum_log (1+d*H+d*J) F
  change lg H ≤ _ at h
  change lg J ≤ _ at hf
  have z : lg 1=0 := Nat.clog_one_right _
  change lg (1+d*H+d*J+F) ≤ 60*s*L
  rw [Nat.mul_assoc]; change _ ≤ 60*t
  omega

theorem precision_log (E d M : ℕ) :
    lg (precision E d M) ≤ 400*size E d*logarithm E d M := by
  let s := size E d
  let L := logarithm E d M
  let t := s*L
  let K := scale E d M
  have Lpos : 1 ≤ L := by dsimp [L,logarithm];omega
  have Lt : L≤t := Nat.le_mul_of_pos_left _ (by dsimp [s,size];omega)
  have tpos := Lpos.trans Lt
  have klog := scale_log E d M
  rw [Nat.mul_assoc] at klog
  change lg K ≤ 60*t at klog
  have dl : lg (d+1) ≤ L := uniform_log E d M (by dsimp [size]; omega)
  have p3 := power_log K 3
  have p2 := power_log (d+1) 2
  have a := prod_log 64 ((d+1)^2)
  have b := prod_log (64*(d+1)^2) (K^3)
  have c := prod_log 32 (d+1)
  have f := prod_log (32*(d+1)) (K^3)
  have g := sum_log (32*(d+1)*K^3) 1
  have h := prod_log (64*(d+1)^2*K^3) (32*(d+1)*K^3+1)
  have x : lg 64=6 := Nat.clog_pow 2 6 (by decide)
  have y : lg 32=5 := Nat.clog_pow 2 5 (by decide)
  have z : lg 1=0 := Nat.clog_one_right _
  change lg (64*(d+1)^2*K^3*(32*(d+1)*K^3+1)) ≤ 400*s*L
  rw [Nat.mul_assoc 400]; change _ ≤ 400*t
  omega

/-- The integer ceiling in the actual short-step schedule only contributes
one graph-height logarithm, even for arbitrary input capacities. -/
theorem schedule_log (E d M : ℕ) :
    let n := RepairTrial.count E d
    let Q := precision E d M
    lg ⌈(4/9) / PhaseOne.tolerance n 16 (tol E d Q)⌉₊ ≤
      420*size E d*logarithm E d M := by
  let s := size E d
  let L := logarithm E d M
  let t := s*L
  let n := RepairTrial.count E d
  let k := symDim n
  let Q := precision E d M
  have hp : (0:ℚ)<(Q:ℚ) := by exact_mod_cast precision_pos E d M
  have npos : 0 < (n:ℚ)+1 := by positivity
  have kpos : 0 < (k:ℚ)+1 := by positivity
  have hi : ⌈(4/9) / PhaseOne.tolerance n 16 (tol E d Q)⌉₊ ≤ 64*Q*(n+1)*(k+1) := by
    apply Nat.ceil_le.mpr
    change (4/9)/( (1/(2*(Q:ℚ)*((n:ℚ)+1))) /(4*16*((k:ℚ)+1))) ≤ _
    push_cast
    field_simp [hp.ne',npos.ne',kpos.ne']
    nlinarith [mul_nonneg (mul_nonneg hp.le npos.le) kpos.le]
  have ns : n+1 ≤ 4*s := by dsimp [n,s,size,RepairTrial.count];omega
  have ks : k+1 ≤ 16*s := by dsimp [k,n,s,size,RepairTrial.count,symDim];omega
  have lpos : 1≤L := by dsimp [L,logarithm];omega
  have lt' : L≤t := Nat.le_mul_of_pos_left _ (by dsimp [s,size];omega)
  have ls : lg s ≤ L := uniform_log E d M (by omega)
  have nl := (Nat.clog_mono_right 2 ns).trans (prod_log 4 s)
  have kl := (Nat.clog_mono_right 2 ks).trans (prod_log 16 s)
  have l4 : lg 4=2 := Nat.clog_pow 2 2 (by decide)
  have l16 : lg 16=4 := Nat.clog_pow 2 4 (by decide)
  have l64 : lg 64=6 := Nat.clog_pow 2 6 (by decide)
  have ql := precision_log E d M
  rw [Nat.mul_assoc 400] at ql
  change lg Q ≤ 400*t at ql
  have a := prod_log 64 Q
  have b := prod_log (64*Q) (n+1)
  have c := (Nat.clog_mono_right 2 hi).trans (prod_log (64*Q*(n+1)) (k+1))
  change lg (n+1) ≤ _ at nl
  change lg (k+1) ≤ _ at kl
  change lg ⌈(4/9) / PhaseOne.tolerance n 16 (tol E d Q)⌉₊ ≤ _ at c
  dsimp only
  rw [Nat.mul_assoc 420]
  change lg ⌈(4/9) / PhaseOne.tolerance n 16 (tol E d Q)⌉₊ ≤ 420*t
  omega

/-- Actual scheduled Newton iterations for the repair kernel. -/
theorem steps_bound (E d M : ℕ) :
    let n := RepairTrial.count E d
    let k := symDim n
    let Q := precision E d M
    Schedule.steps k ((4/9) / PhaseOne.tolerance n 16 (tol E d Q)) ≤
      126000*size E d*((size E d).sqrt+1)*logarithm E d M := by
  let s := size E d
  let L := logarithm E d M
  let n := RepairTrial.count E d
  let k := symDim n
  let Q := precision E d M
  have ks : k ≤ 9*s := by dsimp [k,n,s,size,RepairTrial.count,symDim];omega
  have rad : k.sqrt+1 ≤ 3*(s.sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    have hs := Nat.lt_succ_sqrt' s
    nlinarith
  have meter := Nat.mul_le_mul (Nat.mul_le_mul_left 100 rad) (schedule_log E d M)
  change 100*(k.sqrt+1)*lg ⌈(4/9)/PhaseOne.tolerance n 16 (tol E d Q)⌉₊ ≤ 126000*s*(s.sqrt+1)*L
  apply meter.trans_eq
  change (100*(3*(s.sqrt+1)))*(420*s*L) = _
  ring

theorem mesh_log (E d M : ℕ) :
    Nat.clog 2 (2*precision E d M+1) ≤ 402*size E d*logarithm E d M := by
  let Q := precision E d M
  let t := size E d*logarithm E d M
  have q := precision_log E d M
  rw [Nat.mul_assoc 400] at q
  change lg Q ≤ 400*t at q
  have one : 1≤t := Nat.mul_pos (by dsimp [size];omega) (by dsimp [logarithm];omega)
  have p := prod_log 2 Q
  have a := sum_log (2*Q) 1
  have x : lg 2=1 := Nat.clog_pow 2 1 (by decide)
  have y : lg 1=0 := Nat.clog_one_right _
  rw [Nat.mul_assoc 402]
  change lg (2*Q+1) ≤ 402*t
  omega

end Multiflow.DoubleClique.RepairSchedule
