import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialRun

/-! The symmetric normalized initial pair for a nonzero projected anchor.
Its deviation from the positive constant start has three blocks (p,0,-p);
the threshold K≥16 suffices for the 1/8 central neighbourhood. -/
namespace Multiflow.AlgorithmArithmetic.InitialCentral
open Matrix Finset AlgorithmArithmeticCG
open AlgorithmArithmetic.InitialBox (l1)
open AlgorithmArithmetic.InitialBox.Projection (Columns independent)
variable {n r : Nat}

abbrev symDim (n : Nat) := n+(n+n)

def deviation (p : Fin n → ℚ) : Fin (symDim n) → ℚ :=
  Fin.addCases p (Fin.addCases (fun _=>0) (fun j=> -p j))

private theorem dev_coord (p : Fin n→ℚ) (j : Fin (symDim n)) : |deviation p j|≤l1 p := by
  have one (i : Fin n) : |p i|≤l1 p := single_le_sum (fun j _=>abs_nonneg (p j)) (mem_univ i)
  refine Fin.addCases (fun i=>?_) (Fin.addCases (fun i=>?_) (fun i=>?_)) j
  · simpa only [deviation,Fin.addCases_left,Fin.addCases_right,abs_neg] using one i
  · simpa [deviation,l1] using (sum_nonneg (s:=univ) fun i _=>abs_nonneg (p i))
  · simpa only [deviation,Fin.addCases_left,Fin.addCases_right,abs_neg] using one i

private theorem dev_squares (p : Fin n→ℚ) :
    (∑ j,(deviation p j)^2)≤2*(l1 p)^2 := by
  have h := sum_sq_le_sq_sum_of_nonneg (f:=fun i=>|p i|) (s:=univ) (fun _ _=>abs_nonneg _)
  simp only [sq_abs] at h
  simp only [symDim,Fin.sum_univ_add,deviation,Fin.addCases_left,Fin.addCases_right,
    zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sum_const_zero,zero_add,neg_sq]
  norm_num [l1] at *
  linarith

def start (p : Fin n→ℚ) (K : ℚ) : Point (symDim n) :=
  let md := 2*K*l1 p
  ⟨Vector.ofFn (fun i=>2/3+deviation p i/md),Vector.replicate _ (2/3),4/9⟩

theorem start_near (p : Fin n→ℚ) (K : ℚ) (large : 16≤K) (nonzero : 0<l1 p) : Near (start p K) := by
  let md := 2*K*l1 p
  have mdpos : 0<md := by dsimp [md];positivity
  have big : 32*l1 p≤md := by dsimp [md];nlinarith [mul_nonneg (show 0≤K-16 by linarith) nonzero.le]
  constructor
  · norm_num [start]
  constructor
  · intro i
    simp only [start,Vector.getElem_ofFn,Vector.getElem_replicate]
    change 0<2/3+deviation p i/md ∧ 0<(2/3:ℚ)
    have lo := (abs_le.mp (dev_coord p i)).1
    have pos : -(1/16:ℚ)<deviation p i/md := (lt_div_iff₀ mdpos).mpr (by linarith)
    constructor <;> linarith
  · let f := fun j : Fin (symDim n)=>((start p K).x[j.val]*(start p K).s[j.val]-(start p K).μ)/(start p K).μ
    have term (j : Fin (symDim n)) : (f j)^2=(3/(2*md))^2*(deviation p j)^2 := by
      simp only [f,start,Vector.getElem_ofFn,Vector.getElem_replicate]
      change (( (2/3+deviation p j/md)*(2/3)-4/9)/(4/9))^2=_
      field_simp [mdpos.ne']
      ring
    change (∑ j,(f j)^2) ≤ _
    simp_rw [term]
    rw [←mul_sum]
    have lim := mul_le_mul_of_nonneg_left (dev_squares p) (sq_nonneg (3/(2*md):ℚ))
    apply lim.trans
    have b2 := (sq_le_sq₀ (by positivity : (0:ℚ)≤32*l1 p) mdpos.le).mpr big
    rw [div_pow,div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : 0<(64:ℚ))).mpr
    nlinarith [sq_nonneg (l1 p)]

/-- From the explicit normalized start, drive the actual unrounded affine
primal/dual solve below the supplied average-complementarity tolerance. -/
theorem start_gap (p : Fin n→ℚ) (K : ℚ) (large : 16≤K) (nonzero : 0<l1 p)
    (C : Columns (Fin (symDim n)) r) (full : independent C) (η : ℚ) (pos : 0<η) :
    let q := (toTolerance C (start p K) η).value
    dotProduct (coordinates q.x) (coordinates q.s)≤(9/8)*(symDim n)*η :=
  gap_le _ full _ (start_near p K large nonzero) _ pos

end Multiflow.AlgorithmArithmetic.InitialCentral
