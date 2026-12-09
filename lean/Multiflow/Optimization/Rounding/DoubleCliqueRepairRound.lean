import Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
import Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh
import Multiflow.Optimization.SupportReduction.DoubleCliqueKernelSnap
import Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection

/-! One executable affine sign-repair step. The outward mesh bounds feed
the bounded feasibility LP. Exact correction of the equation residual then
gives the contraction and movement estimates needed by sign protection. -/
namespace Multiflow.DoubleClique.RepairRound
open Multiflow.AlgorithmArithmeticSparse (Work)
open SignProtection
open private clipped from Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh
variable {E d : ℕ}

def grid (d K : ℕ) := 64*(d+1)^2*K^3*(32*(d+1)*K^3+1)

private theorem grid_cast (d K : ℕ) :
    (grid d K : ℚ) = mesh d (K:ℚ) := by
  simp [grid,mesh,margin]

def budgetWith (E d K : ℕ) (charge : ℕ → ℕ) :=
  let Q := grid d K
  let bits := Nat.clog 2 (2*Q+1)
  (7+4*bits+d*(3*bits+7)) + charge Q + 40*(1+E+d)^3 + 8*(d+1)^2+18

def budget (E d K : ℕ) := budgetWith E d K (RepairTrial.budget E d)

/-- Only existence of a sign-feasible point in the same affine fiber is
used in proofs. All numerical data are computed from the current iterate. -/
def runWith (C : KernelSnap.ZMatrix E d) (charge : ℕ → ℕ)
    (test : ∀ (q : Vec d) (Q : ℕ), 0<Q → (∀ i, |q i|≤1) →
      (∃ v : Vec d, (KernelSnap.rational C).mulVec v = 0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i ≤ q i) →
      {t : RepairTrial.Trial (KernelSnap.rational C) q Q // t.ops ≤ charge Q}) (M K : ℕ) (one : 1≤M) (small : ∀ e i, |C e i| ≤ M)
    (positive : 0<K) (hoff : d*((E+1).factorial*((E+1)*M^2+1)^(E+1)) ≤ K)
    (kernel : KernelSnap.factor E M ≤ K) (I : Finset (Fin d)) (a : Vec d) (hp : 0<error I a)
    (feasible : ∃ y : Vec d, (KernelSnap.rational C).mulVec a = (KernelSnap.rational C).mulVec y ∧
      ∀ i ∈ I, 0 ≤ y i) :
    {r : Work (Repair (KernelSnap.rational C) I a K (margin d K)) // r.ops ≤ budgetWith E d K charge} := by
  let Q := grid d K
  have qpos : 0<Q := by dsimp [Q,grid]; positivity
  have pq : 0 < (Q : ℚ) := by exact_mod_cast qpos
  have k1 : (1 : ℚ) ≤ K := by exact_mod_cast positive
  let h := error I a
  have defect (i) (hi : i ∈ I) : -h ≤ a i := by
    have p := le_peak (fun i => -a i) hi
    change -a i ≤ h at p
    linarith
  let scale := (K : ℚ)*h
  let bounds := RepairMesh.prepare Q scale a
  let cells := Vector.ofFn fun i : Fin d => if i ∈ I then bounds.bound Q i else 1
  let q := fun i : Fin d => cells[i.val]
  have cell (i) : q i = if i ∈ I then bounds.bound Q i else 1 := Vector.getElem_ofFn i.isLt
  have qb (i) : |q i| ≤ 1 := by
    rw [cell]
    split
    · have spec := RepairMesh.prepare_spec Q qpos scale a i
      exact abs_le.mpr ⟨(clipped _).1.trans spec.1,spec.2.2⟩
    · norm_num
  have existsTrial : ∃ v : Vec d, (KernelSnap.rational C).mulVec v = 0 ∧
      (∀ i, |v i| ≤ 1) ∧ ∀ i, -v i ≤ q i := by
    obtain ⟨y,eq,nn⟩ := feasible
    have hcast : (d:ℚ)*((E+1).factorial*((E+1)*M^2+1)^(E+1) : ℕ) ≤ K := by exact_mod_cast hoff
    obtain ⟨v,ker,box,act⟩ := RepairMesh.zero_feasible C M one small (·∈I) a y eq nn h K hp
      (by linarith) hcast defect Q qpos
    refine ⟨v,ker,box,fun i => ?_⟩
    rw [cell]; split
    · exact act _ ‹_›
    · have lo := (abs_le.mp (box i)).1; linarith
  let trial := test q Q qpos qb existsTrial
  let v := fun i : Fin d => trial.val.point[i]
  let snap := KernelSnap.solve C v
  let u := fun i : Fin d => snap.point[i]
  have clos (i) : |u i-v i| ≤ (K:ℚ)*(1/(Q:ℚ)) := (snap.close M small (1/(Q:ℚ))
    (by positivity) trial.val.residual i).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast kernel) (by positivity))
  have fine : 8*margin d (K:ℚ)*K*((K:ℚ)*(K+2)) ≤ Q :=
    (mesh_fine d k1).trans_eq (grid_cast d K).symm
  have m1 : (1 : ℚ) ≤ margin d K := by
    have kp : (1:ℚ) ≤ (K:ℚ)^3 := one_le_pow₀ k1
    have dp : (1:ℚ) ≤ d+1 := by linarith only [Nat.cast_nonneg (α:=ℚ) d]
    unfold margin
    nlinarith only [mul_le_mul dp kp (by norm_num : (0:ℚ)≤1) (by positivity)]
  have kq : (K:ℚ) ≤ Q := by
    apply le_trans _ fine
    have twice : (1 : ℚ) ≤ (K:ℚ)*(K+2) := by
      simpa using mul_le_mul k1 (by linarith : (1:ℚ) ≤ K+2) (by norm_num) (Nat.cast_nonneg K)
    calc
      _ ≤ 8*margin d (K:ℚ)*K := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) twice
  have tiny : (K:ℚ)*(1/(Q:ℚ)) ≤ 1 := by
    rw [←mul_div_assoc,mul_one,div_le_one pq]; exact kq
  have signs (i) (hi : i∈I) : -v i ≤ bounds.bound Q i + 1/(Q:ℚ) := by
    simpa only [cell i,if_pos hi] using trial.val.sign i
  have good := RepairMesh.repaired (KernelSnap.rational C) a v u (·∈I) Q qpos K h K k1 hp
    defect snap.kernel trial.val.box signs clos tiny
  let ztab := Vector.ofFn (fun i : Fin d => a i + scale*u i)
  let z := fun i : Fin d => ztab[i.val]
  have zeq : z = a+scale • u := funext fun i => Vector.getElem_ofFn i.isLt
  have poor : error I z ≤ (K:ℚ)*(K+2)*(1/(Q:ℚ))*h := by
    apply peak_le (by positivity)
    intro i hi
    have low := good.2.2 i hi
    rw [zeq]
    change -(a i + scale*u i) ≤ _
    change -((K:ℚ)*h)*(((K:ℚ)+2)*(1/(Q:ℚ))) ≤ a i + scale*u i at low
    linarith only [low]
  let repaired : Repair (KernelSnap.rational C) I a K (margin d K) :=
    ⟨z,zeq ▸ good.1,fun i => zeq ▸ good.2.1 i,mesh_defect _ _ _ _ _ k1 (zero_le_one.trans m1) hp.le pq fine poor⟩
  refine ⟨⟨repaired,bounds.ops+trial.val.ops+snap.ops+8*(d+1)^2+18⟩,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (RepairMesh.prepare_work Q scale a) trial.property)
      (KernelSnap.solve_work C v)) _) _

def run (C : KernelSnap.ZMatrix E d) (M K : ℕ) (one : 1≤M) (small : ∀ e i, |C e i| ≤ M)
    (positive : 0<K) (hoff : d*((E+1).factorial*((E+1)*M^2+1)^(E+1)) ≤ K)
    (kernel : KernelSnap.factor E M ≤ K) (I : Finset (Fin d)) (a : Vec d) (hp : 0<error I a)
    (feasible : ∃ y : Vec d, (KernelSnap.rational C).mulVec a = (KernelSnap.rational C).mulVec y ∧
      ∀ i ∈ I, 0 ≤ y i) :
    Work (Repair (KernelSnap.rational C) I a K (margin d K)) :=
  (runWith C (RepairTrial.budget E d) (RepairTrial.trial (KernelSnap.rational C))
    M K one small positive hoff kernel I a hp feasible).val

theorem run_work (C : KernelSnap.ZMatrix E d) (M K : ℕ) (one : 1≤M) (small : ∀ e i, |C e i| ≤ M)
    (positive : 0<K) (hoff : d*((E+1).factorial*((E+1)*M^2+1)^(E+1)) ≤ K)
    (kernel : KernelSnap.factor E M ≤ K) (I : Finset (Fin d)) (a : Vec d) (hp : 0<error I a)
    (feasible : ∃ y : Vec d, (KernelSnap.rational C).mulVec a = (KernelSnap.rational C).mulVec y ∧
      ∀ i ∈ I, 0 ≤ y i) :
    (run C M K one small positive hoff kernel I a hp feasible).ops ≤ budget E d K :=
  (runWith C (RepairTrial.budget E d) (RepairTrial.trial (KernelSnap.rational C))
    M K one small positive hoff kernel I a hp feasible).property

end Multiflow.DoubleClique.RepairRound
