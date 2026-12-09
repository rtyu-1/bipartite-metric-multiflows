import Multiflow.Algorithm.Certificates.DoubleCliqueStrongSparseFeasibility

/-! A sign-repair call asks for an approximately nonnegative point of an
explicit affine system. Its caller needs the affine identity and the bound on
negative mass. This module consumes those two properties from a sparse Phase I
solver, then projects back to the exact equality system and protects signs
until it has a nonnegative solution for the original right-hand side. -/
namespace Multiflow.DoubleClique.RepairWithAuxiliary

open Matrix Finset Multiflow.AlgorithmArithmetic
open InitialBox (AuxiliaryAnswer mass l1)
open InitialCentral SignProtection
open private Row A b tol ord slack eval_row base_l1 from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private clipped from Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh
open private grid_cast from Multiflow.Optimization.Rounding.DoubleCliqueRepairRound

variable {E d : ℕ}

abbrev base (E : ℕ) (q : Fin d → ℚ) := b (E:=E) q
abbrev tolerance (E d Q : ℕ) := tol E d Q

/-- The semantic call on the actual sparse rows. `feasible` supplies the
existence argument used to rule out the infeasible branch of Phase I. -/
abbrev Oracle (cells : SparseNewton.Entries E d) :=
  ∀ (q : Fin d → ℚ) (Q : ℕ), 0<Q → (∀ i, |q i|≤1) →
    (∃ v, (SparseNewton.matrix cells).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i) →
    AuxiliaryAnswer (SparseNewton.matrix (RepairTrial.inequalities cells)) (base E q) (tolerance E d Q)

/-- The correction vector obtained from the auxiliary answer. -/
structure TrialPoint (C : Matrix (Fin E) (Fin d) ℚ) (q : Fin d → ℚ) (Q : ℕ) where
  point : Vector ℚ d
  box : ∀ i : Fin d, |point[i]| ≤ 1
  sign : ∀ i : Fin d, -point[i] ≤ q i + 1/(Q:ℚ)
  residual : ∀ e, |C.mulVec (fun i : Fin d => point[i]) e| ≤ 1/(Q:ℚ)

/-- The repair affine system satisfies the bounded-feasibility condition
required for normalization by the Phase I solver at scale 16. -/
theorem bounded_base (C : Matrix (Fin E) (Fin d) ℚ) (q : Fin d → ℚ)
    (hr : ∀ i, |q i|≤1)
    (feasible : ∃ v, C.mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i) :
    ∃ v, ∀ i, 0 ≤ (base E q+(A C).mulVec v) i ∧ (base E q+(A C).mulVec v) i ≤ 2*16*l1 (base E q) := by
  have size := base_l1 (E:=E) q hr
  obtain ⟨v,ker,box,low⟩ := feasible
  refine ⟨v,fun i => ?_⟩
  obtain ⟨r,rfl⟩ := (ord E d).surjective i
  rw [eval_row]
  have lo := size.1
  rcases r with j | j | j | j | e | e
  · change 0 ≤ (1:ℚ) ∧ 1 ≤ _; constructor <;> linarith
  · change 0 ≤ 1+v j ∧ 1+v j ≤ _; have h := abs_le.mp (box j); constructor <;> linarith
  · change 0 ≤ 1-v j ∧ 1-v j ≤ _; have h := abs_le.mp (box j); constructor <;> linarith
  · change 0 ≤ q j+v j ∧ q j+v j ≤ _; have h := abs_le.mp (box j); have y := abs_le.mp (hr j)
    constructor <;> linarith [low j]
  · simp [slack,ker]; linarith
  · simp [slack,ker]; linarith

/-- Recover the trial directly from its affine identity and negative-mass
certificate; the coordinates in the first identity block determine `z`. -/
def trialFrom (C : Matrix (Fin E) (Fin d) ℚ) (q : Fin d → ℚ) (Q : ℕ) (pos : 0<Q)
    (hr : ∀ i, |q i|≤1)
    (feasible : ∃ v, C.mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i)
    (answer : AuxiliaryAnswer (A C) (base E q) (tolerance E d Q)) : TrialPoint C q Q := by
  let n := RepairTrial.count E d
  let η := 1/(2*(Q:ℚ))
  have half : 0 < η := by dsimp [η]; positivity
  have twice : 2*η = 1/(Q:ℚ) := by dsimp [η]; ring
  have size := base_l1 (E:=E) q hr
  have bounded := bounded_base C q hr feasible
  match answer with
  | .infeasible no => exact False.elim (no (by obtain ⟨z,h⟩ := bounded; exact ⟨z,fun i => (h i).1⟩))
  | .point y aff err =>
    let z (i : Fin d) := y (ord E d (.inr (.inl i)))-1
    have aligned (r : Row E d) : y (ord E d r) = slack C q z r := by
      obtain ⟨v,hv⟩ := aff
      have eq (s : Row E d) := (congrFun hv (ord E d s)).trans (eval_row C q v s)
      have same : z=v := by
        funext i
        change y _-1=v i
        rw [eq (.inr (.inl i))]
        change 1+v i-1=v i
        ring
      rw [same]; exact eq r
    have mass_small : mass y ≤ η := by
      apply err.trans
      change (1/(2*(Q:ℚ)*(n+1)))*l1 (b (E:=E) q) ≤ 1/(2*(Q:ℚ))
      have den : (0:ℚ)<2*(Q:ℚ) := by positivity
      have dn : 0<(n:ℚ)+1 := by positivity
      have room : l1 (b (E:=E) q) ≤ (n:ℚ)+1 := size.2.trans (by linarith)
      calc
        _ ≤ (1/(2*(Q:ℚ)*(n+1)))*((n:ℚ)+1) := mul_le_mul_of_nonneg_left room (by positivity)
        _ = _ := by field_simp [den.ne',dn.ne']; ring
    have per (r : Row E d) : -η ≤ slack C q z r := by
      rw [←aligned]
      exact (neg_le_neg mass_small).trans (InitialBox.coord_ge ..)
    let u := Vector.ofFn fun j => z j/(1+η)
    have pp : 0 < 1+η := by linarith
    have get (i : Fin d) : u[i]=z i/(1+η) := Vector.getElem_ofFn i.isLt
    refine ⟨u,?_,?_,?_⟩
    · intro i; rw [get,abs_div,abs_of_pos pp,div_le_one pp,abs_le]
      have lo := per (.inr (.inl i))
      have hi := per (.inr (.inr (.inl i)))
      change -η ≤ 1+z i at lo
      change -η ≤ 1-z i at hi
      constructor <;> linarith
    · intro i; rw [get,←neg_div,div_le_iff₀ pp,←twice]
      have low := per (.inr (.inr (.inr (.inl i))))
      change -η ≤ q i+z i at low
      nlinarith [mul_nonneg (show 0≤q i+1 by linarith [(abs_le.mp (hr i)).1]) half.le,sq_nonneg η]
    · intro e
      have lo := per (.inr (.inr (.inr (.inr (.inl e)))))
      have hi := per (.inr (.inr (.inr (.inr (.inr e)))))
      change -η ≤ C.mulVec z e at lo
      change -η ≤ -C.mulVec z e at hi
      have eq : C.mulVec (fun i : Fin d => u[i]) e = C.mulVec z e/(1+η) := by
        simp only [get,Matrix.mulVec,dotProduct,mul_div_assoc,Finset.sum_div]
      rw [eq,abs_div,abs_of_pos pp,div_le_iff₀ pp,←twice]
      have h : |C.mulVec z e| ≤ η := abs_le.mpr ⟨lo,by linarith⟩
      nlinarith [sq_nonneg η]

private def sparseTrial (C : KernelSnap.ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : KernelSnap.rational C = SparseNewton.matrix cells) (oracle : Oracle cells)
    (q : Fin d → ℚ) (Q : ℕ) (pos : 0<Q) (hr : ∀ i, |q i|≤1)
    (feasible : ∃ v, (KernelSnap.rational C).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i) :
    TrialPoint (KernelSnap.rational C) q Q := by
  rw [same] at feasible ⊢
  let out := oracle q Q pos hr feasible
  exact trialFrom _ q Q pos hr feasible ((RepairTrial.inequalities_matrix cells) ▸ out)

/-- Outward mesh bounds and exact kernel correction applied to a trial
returned by the semantic oracle for this same coefficient matrix. -/
def runWith (C : KernelSnap.ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : KernelSnap.rational C = SparseNewton.matrix cells) (oracle : Oracle cells)
    (M K : ℕ) (one : 1≤M) (small : ∀ e i, |C e i| ≤ M)
    (positive : 0<K) (hoff : d*((E+1).factorial*((E+1)*M^2+1)^(E+1)) ≤ K)
    (kernel : KernelSnap.factor E M ≤ K) (I : Finset (Fin d)) (a : Vec d) (hp : 0<error I a)
    (feasible : ∃ y : Vec d, (KernelSnap.rational C).mulVec a = (KernelSnap.rational C).mulVec y ∧
      ∀ i ∈ I, 0 ≤ y i) : Repair (KernelSnap.rational C) I a K (margin d K) := by
  let Q := RepairRound.grid d K
  have qpos : 0<Q := by dsimp [Q,RepairRound.grid]; positivity
  have pq : 0 < (Q : ℚ) := by exact_mod_cast qpos
  have k1 : (1 : ℚ) ≤ K := by exact_mod_cast positive
  let h := error I a
  have defect (i) (hi : i ∈ I) : -h ≤ a i := by
    have p := le_peak (fun i => -a i) hi
    change -a i ≤ h at p
    linarith
  let scale := (K : ℚ)*h
  let bounds := RepairMesh.prepare Q scale a
  let table := Vector.ofFn fun i : Fin d => if i ∈ I then bounds.bound Q i else 1
  let q := fun i : Fin d => table[i.val]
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
  let trial := sparseTrial C cells same oracle q Q qpos qb existsTrial
  let v := fun i : Fin d => trial.point[i]
  let snap := KernelSnap.solve C v
  let u := fun i : Fin d => snap.point[i]
  have clos (i) : |u i-v i| ≤ (K:ℚ)*(1/(Q:ℚ)) := (snap.close M small (1/(Q:ℚ))
    (by positivity) trial.residual i).trans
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
    simpa only [cell i,if_pos hi] using trial.sign i
  have good := RepairMesh.repaired (KernelSnap.rational C) a v u (·∈I) Q qpos K h K k1 hp
    defect snap.kernel trial.box signs clos tiny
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
  exact ⟨z,zeq ▸ good.1,fun i => zeq ▸ good.2.1 i,
    mesh_defect _ _ _ _ _ k1 (zero_le_one.trans m1) hp.le pq fine poor⟩

open KernelSnap
open AlgorithmArithmeticCG (coordinates)

/-- Sign protection with the semantic auxiliary solver for each rounded
mesh query. Every crossing from an approximate trial to a repair step
uses `KernelSnap.solve` before the outer recursion continues. -/
def solve (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : rational C = SparseNewton.matrix cells) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (x : Fin d → ℚ)
    (feasible : ∃ z, (rational C).mulVec x = (rational C).mulVec z ∧ ∀ i, 0 ≤ z i)
    (oracle : Oracle cells) : Answer (rational C) ((rational C).mulVec x) d := by
  let B := M+1
  let K := StrongFeasibility.scale E d M
  let H := SignReader.height E d B
  have bounded (e j) : |C e j| ≤ B := (small e j).trans (by exact_mod_cast Nat.le_succ M)
  have positive : 0<K := by dsimp [K,StrongFeasibility.scale]; omega
  have rebase : 1+d*H ≤ K := by dsimp [K,StrongFeasibility.scale,H,B]; omega
  have hoff : d*((E+1).factorial*((E+1)*B^2+1)^(E+1)) ≤ K := by dsimp [K,StrongFeasibility.scale,B]; omega
  have snap : KernelSnap.factor E B ≤ K := by dsimp [K,StrongFeasibility.scale,B]; omega
  refine SignProtection.solve (rational C) K H (Nat.cast_nonneg _)
    (by exact_mod_cast rebase) (fun I => SignReader.build C I B bounded) x (fun I a aff err =>
      runWith C cells same oracle B K (by dsimp [B]; omega) bounded positive hoff snap I a err ?_)
  obtain ⟨z,eq,nn⟩ := feasible
  exact ⟨z,aff.trans eq,fun i _ => nn i⟩

/-- Start with the signed anchor for the actual right-hand side and
return a nonnegative vector satisfying all its equations. -/
def solveRhs (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : rational C = SparseNewton.matrix cells) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (b : Fin E → ℚ)
    (feasible : ∃ z, (rational C).mulVec z=b ∧ ∀ i, 0≤z i)
    (oracle : Oracle cells) : Answer (rational C) b d := by
  let input := Vector.ofFn b
  let anchor := SignReader.signedAnchor C (coordinates input)
  let x := coordinates anchor.value
  have read : coordinates input = b := funext fun i => Vector.getElem_ofFn i.isLt
  have image : ∃ z, (rational C).mulVec z = coordinates input := by
    obtain ⟨z,h,_⟩ := feasible
    exact ⟨z,h.trans read.symm⟩
  have exactX : (rational C).mulVec x = b := (SignReader.signedAnchor_spec C M small _ image).trans read
  let out := solve C cells same M small x (by
    obtain ⟨z,h,nn⟩ := feasible
    exact ⟨z,exactX.trans h.symm,nn⟩) oracle
  exact ⟨out.point,out.affine.trans exactX,out.nonnegative,out.rounds,out.rounds_le⟩

theorem solveRhs_spec (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : rational C = SparseNewton.matrix cells) (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (b : Fin E → ℚ)
    (feasible : ∃ z, (rational C).mulVec z=b ∧ ∀ i, 0≤z i) (oracle : Oracle cells) :
    let out := solveRhs C cells same M small b feasible oracle
    (rational C).mulVec out.point = b ∧ (∀ i, 0≤out.point i) ∧ out.rounds ≤ d := by
  exact ⟨(solveRhs C cells same M small b feasible oracle).affine,
    (solveRhs C cells same M small b feasible oracle).nonnegative,
    (solveRhs C cells same M small b feasible oracle).rounds_le⟩

end Multiflow.DoubleClique.RepairWithAuxiliary
