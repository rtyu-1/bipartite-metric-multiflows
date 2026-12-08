import Multiflow.Optimization.Rounding.DoubleCliqueCachedRepairProjection

/-! A signed dyadic grid for the compact phase. The same descending powers
of two serve every coordinate at every iteration. The implementation uses
rational field operations and comparisons to round within the affine box. -/
namespace Multiflow.DoubleClique.RepairComparisonGrid

open Matrix Finset Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmetic InitialCentral
open InitialBox.Projection (Table independent tableProduct)
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate steps)
open private powers powers_val descend descend_spec from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private advanceSparse advance_value advance_cost from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne
open private swapped swapped_near extended_independent from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne
open private advance_from_anchor parameter_small from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRepairPhase

variable {m r : ℕ}

/-- The shift is independent of the precision. All displacements with
absolute value at most 6m+1 fall strictly inside the lookup interval. -/
def width (m : ℕ) := (6*m+2).size

structure Grid where
  shift : ℕ
  scale : ℕ
  digits : List ℕ

/-- Building a table of length w doubles once per slot. -/
def setup (m k : ℕ) : Work Grid :=
  let w := width m
  let offset := powers w
  let scale := powers k
  let table := powers (k+w+1)
  ⟨⟨offset.1,scale.1,table.2⟩,w+k+(k+w+1)⟩

def roundCell (g : Grid) (x : ℚ) : Work ℚ :=
  let shifted := (x + (g.shift:ℚ))*(g.scale:ℚ)
  let f := descend g.digits shifted
  ⟨(f.1:ℚ)/g.scale - g.shift,f.2+4⟩

theorem cell_work (m k : ℕ) (x : ℚ) :
    (roundCell (setup m k).value x).ops ≤ 3*(k+width m+1)+4 := by
  dsimp only [roundCell,setup]
  apply Nat.add_le_add_right
  exact (descend_spec _ _).2

theorem cell_value (m k : ℕ) (x : ℚ) (hx : |x|≤6*(m:ℚ)+1) :
    (roundCell (setup m k).value x).value = BitRounding.roundDown k x := by
  let w := width m
  let M : ℕ := 2^w
  let D : ℕ := 2^k
  let j := k+w+1
  let y := (x+(M:ℚ))*(D:ℚ)
  have offset : 6*(m:ℚ)+1 < M := by
    have h : 6*m+2 < M := Nat.lt_size_self _
    exact_mod_cast (show 6*m+1 < M by omega)
  have xb := abs_le.mp hx
  have dp : (0:ℚ)<D := by dsimp [D]; positivity
  have lo : 0≤y := mul_nonneg (by linarith) dp.le
  have hi : y < (2:ℚ)^j := by
    have h := mul_lt_mul_of_pos_right (show x+(M:ℚ)<2*M by linarith) dp
    apply h.trans_eq
    simp only [M,D,j,Nat.cast_pow,Nat.cast_ofNat,pow_succ,pow_add]
    ring
  let f := RawPriceProgress.floorBits j y
  have hb := RawPriceProgress.floorBits_spec j y lo hi
  have eq : BitRounding.index k x = (f.1:ℤ)-(M:ℤ)*D := by
    apply Int.floor_eq_iff.mpr
    change (↑((f.1:ℤ)-(M:ℤ)*D):ℚ) ≤ x*(D:ℚ) ∧ x*(D:ℚ) < ↑((f.1:ℤ)-(M:ℤ)*D)+1
    push_cast
    change (f.1:ℚ) ≤ (x+M)*D ∧ (x+M)*D < f.1+1 ∧ _ at hb
    constructor <;> linarith only [hb.1,hb.2.1]
  have out : (roundCell (setup m k).value x).value = (f.1:ℚ)/D-M := by
    simp only [roundCell,setup,powers_val,(descend_spec ..).1]
    rfl
  rw [out,BitRounding.roundDown_eq_div,eq]
  change (f.1:ℚ)/D-M = (↑((f.1:ℤ)-(M:ℤ)*D):ℚ)/D
  push_cast
  field_simp
  ring

/-- Both dyadic displacements are materialized once. One dense product
projects each, and the complementary projection is obtained by subtraction. -/
def reset (g : Grid) (T : Table m) (base z : Point m) : Work (Point m) :=
  let dx := Vector.ofFn fun i : Fin m => roundCell g (z.x[i]-base.x[i])
  let ds := Vector.ofFn fun i : Fin m => roundCell g (z.s[i]-base.s[i])
  let x := Vector.ofFn fun i : Fin m => dx[i].value
  let s := Vector.ofFn fun i : Fin m => ds[i].value
  let px := tableProduct T x
  let ps := tableProduct T s
  let costs := ∑ i : Fin m, (dx[i].ops+ds[i].ops)
  ⟨⟨Vector.ofFn (fun i : Fin m => base.x[i]+(x[i]-px.value[i])),
    Vector.ofFn (fun i : Fin m => base.s[i]+ps.value[i]),z.μ⟩,costs+px.ops+ps.ops+5*m⟩

private def inBox (base z : Point m) := ∀ i : Fin m,
  |z.x[i]-base.x[i]| ≤ 6*(m:ℚ)+1 ∧ |z.s[i]-base.s[i]| ≤ 6*(m:ℚ)+1

open private roundScaled roundScaled_eq from Multiflow.Optimization.Rounding.DoubleCliqueCachedRepairProjection

theorem reset_value (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (k : ℕ) (base z : Point m) (bound : inBox base z) :
    (reset (setup m k).value (CachedRepairProjection.prepare A).value base z).value =
      RepairAffineRounding.reset (SparseNewton.matrix A) base z k := by
  rw [←CachedRepairProjection.reset_eq A full]
  have coord (a b : Vec m) (h : ∀ i : Fin m, |a[i]-b[i]|≤6*(m:ℚ)+1) :
      (Vector.ofFn (fun i : Fin m => ((Vector.ofFn (fun j : Fin m =>
        roundCell (setup m k).value (a[j]-b[j])))[i]).value)) =
        Vector.ofFn (fun j : Fin m => roundScaled (BitRounding.scale k) (a[j]-b[j])) := by
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn,Fin.getElem_fin,roundScaled_eq]
    exact cell_value m k _ (h ⟨j,hj⟩)
  simp only [reset,CachedRepairProjection.resetWith,coord z.x base.x (fun i => (bound i).1),
    coord z.s base.s (fun i => (bound i).2)]

def resetBudget (m k : ℕ) := 4*m*m+5*m+2*m*(3*(k+width m+1)+4)

theorem reset_work (T : Table m) (k : ℕ) (base z : Point m) :
    (reset (setup m k).value T base z).ops ≤ resetBudget m k := by
  let B := 3*(k+width m+1)+4
  have cost := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin m) _ =>
    Nat.add_le_add (cell_work m k (z.x[i]-base.x[i])) (cell_work m k (z.s[i]-base.s[i])))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cost
  simp only [reset,tableProduct,Vector.getElem_ofFn,Fin.getElem_fin]
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right cost _) _) _).trans_eq
  unfold resetBudget
  simp only [Nat.cast_id]
  ring

/-- Iterate using only the cached table, stored powers, arithmetic and
comparisons. No floor instruction is needed on any legal prefix. -/
def runWith (A : SparseNewton.Entries m r) (T : Table m) (g : Grid)
    (base : Point m) (h : ℚ) : ℕ → Work (Point m)
  | 0 => ⟨base,0⟩
  | j+1 =>
    let prev := runWith A T g base h j
    let q := advanceSparse A h prev.value
    let z := reset g T base q.value
    ⟨z.value,prev.ops+q.ops+z.ops⟩

private theorem bounded_advance (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (base : Point m) (central : Near base) (anchor : RepairRounding.AnchorBox base) (mu : base.μ=4/9)
    (ratio : ℚ) (j : ℕ) (within : j ≤ steps m ratio) :
    let z := RoundedRepairPhase.pointAt A base (RepairRounding.gridBits m ratio) j
    inBox base (advanceSparse A (rate m) z).value := by
  let C := SparseNewton.matrix A
  let k := RepairRounding.gridBits m ratio
  let z := RoundedRepairPhase.pointAt A base k j
  let q := (advance C z).value
  change inBox base (advanceSparse A (rate m) z).value
  rw [advance_value]
  change inBox base q
  obtain ⟨aff,nz⟩ := RoundedRepairPhase.point_invariants A full base central anchor mu ratio j within
  have aq := advance_from_anchor C full base z aff nz
  have small : q.μ≤1 := by
    change (1-rate m)*(RoundedRepairPhase.pointAt A base k j).μ ≤ 1
    rw [RoundedRepairPhase.point_parameter,mu,←mul_assoc,←pow_succ']
    exact parameter_small m (j+1)
  intro i
  have a := RepairRounding.affine_coordinate_bound C base q anchor (advance_near C full z nz)
    small aq.primal aq.dual i
  have b := anchor i
  change 1/2≤base.x[i] ∧ base.x[i]≤1 ∧ 1/2≤base.s[i] ∧ base.s[i]≤1 at b
  exact ⟨(abs_sub _ _).trans (add_le_add a.1 (by rw [abs_of_nonneg (by linarith only [b.1])]; exact b.2.1)),
    (abs_sub _ _).trans (add_le_add a.2 (by rw [abs_of_nonneg (by linarith only [b.2.2.1])]; exact b.2.2.2))⟩

theorem run_value (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (base : Point m) (central : Near base) (anchor : RepairRounding.AnchorBox base) (mu : base.μ=4/9)
    (ratio : ℚ) (j : ℕ) (within : j ≤ steps m ratio) :
    let k := RepairRounding.gridBits m ratio
    (runWith A (CachedRepairProjection.prepare A).value (setup m k).value base (rate m) j).value =
      RoundedRepairPhase.pointAt A base k j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have pre : j≤steps m ratio := by omega
    dsimp only [runWith,RoundedRepairPhase.pointAt]
    rw [ih pre]
    exact reset_value A full _ _ _ (bounded_advance A full base central anchor mu ratio j pre)

theorem run_work (A : SparseNewton.Entries m r) (T : Table m) (base : Point m) (k j : ℕ) (h : ℚ) :
    (runWith A T (setup m k).value base h j).ops ≤
      j*(36*(1+m+r+A.length)^2+resetBudget m k) := by
  induction j with
  | zero => simp [runWith]
  | succ j ih =>
    let prev := runWith A T (setup m k).value base h j
    let q := advanceSparse A h prev.value
    have budget := advance_cost A h prev.value
    have rc := reset_work T k base q.value
    change prev.ops+q.ops+(reset _ T base q.value).ops ≤ _
    rw [Nat.succ_mul j]
    change q.ops≤_ at budget
    change prev.ops≤_ at ih
    omega

/-- Total work of cache preparation, signed grid setup, and the complete
short-step loop. Symmetric-extension construction, anchor creation and
stopping-index computation are performed before this kernel. -/
def phase (A : SparseNewton.Entries m r) (p : Fin m → ℚ) (K δ : ℚ) : Work (Point (symDim m)) :=
  let cells := SparseNewton.extendEntries A
  let base := swapped p K
  let ratio := base.μ/PhaseOne.tolerance m K δ
  let k := RepairRounding.gridBits (symDim m) ratio
  let T := CachedRepairProjection.prepare cells
  let g := setup (symDim m) k
  let z := runWith cells T.value g.value base (rate (symDim m)) (steps (symDim m) ratio)
  ⟨z.value,T.ops+g.ops+z.ops⟩

theorem phase_value (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (p : Fin m → ℚ) (K δ : ℚ) (large : 16≤K) (positive : 0<InitialBox.l1 p) :
    (phase A p K δ).value = RoundedRepairPhase.phase A p K δ := by
  apply run_value
  · rw [SparseNewton.extend_matrix]; exact extended_independent _ full
  · exact swapped_near p K large positive
  · exact RepairRounding.swapped_box p K large positive
  · rfl
  · exact le_rfl

theorem phase_work (A : SparseNewton.Entries m r) (p : Fin m → ℚ) (K δ : ℚ) :
    let M := symDim m
    let R := r+m
    let nz := 2*A.length+3*m
    let ratio := (4/9)/PhaseOne.tolerance m K δ
    let k := RepairRounding.gridBits M ratio
    (phase A p K δ).ops ≤ R*(2*nz+4*M*M+4*M)+(width M+k+(k+width M+1))+
      steps M ratio*(36*(1+M+R+nz)^2+resetBudget M k) := by
  dsimp only [phase]
  rw [CachedRepairProjection.prepare_ops,SparseNewton.extend_length]
  apply Nat.add_le_add_left
  simpa only [SparseNewton.extend_length] using run_work (SparseNewton.extendEntries A)
    (CachedRepairProjection.prepare (SparseNewton.extendEntries A)).value (swapped p K) _ _ _

open InitialBox (l1 mass AuxiliaryAnswer)
open private recovered recovered_affine benchmark mass_le_middle middle_le_gap
  from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

private theorem decoded (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (p : Fin m → ℚ) (K δ : ℚ) (large : 16≤K) (tol : 0<δ) (nz : 0<l1 p)
    (bounded : ∃v, ∀ i, 0 ≤ (p+(SparseNewton.matrix A) *ᵥ v) i ∧
      (p+(SparseNewton.matrix A) *ᵥ v) i ≤ 2*K*l1 p) :
    let y := recovered p K (phase A p K δ).value
    (∃v,y=p+(SparseNewton.matrix A) *ᵥ v) ∧ mass y ≤ δ*l1 p := by
  let B := SparseNewton.matrix A
  let q := RoundedRepairPhase.phase A p K δ
  rw [phase_value A full p K δ large nz]
  have kp : 0<K := by linarith
  have sp : 0<2*K*l1 p := by positivity
  obtain ⟨aff,near,_,gap⟩ := RoundedRepairPhase.phase_spec A full p K δ large tol nz
  refine ⟨recovered_affine B p K sp q aff.dual,?_⟩
  obtain ⟨v,hv⟩ := bounded
  obtain ⟨h,hn,h0,hu⟩ := benchmark B p K sp v hv
  have mid := (middle_le_gap B p K q near aff.primal aff.dual h hn h0 hu).trans gap
  apply ((mass_le_middle p K sp.le q near).trans (mul_le_mul_of_nonneg_left mid sp.le)).trans
  calc
    (2*K*l1 p) * ((9/8:ℚ)*(symDim m)*PhaseOne.tolerance m K δ) =
        (δ*l1 p) * ((9/16:ℚ)*(symDim m)/((symDim m:ℚ)+1)) := by
          unfold PhaseOne.tolerance
          field_simp [kp.ne',show (symDim m:ℚ)+1≠0 by positivity]
          ring
    _ ≤ (δ*l1 p)*1 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg tol.le nz.le)
      apply (div_le_one₀ (by positivity)).mpr
      linarith [show 0≤(symDim m:ℚ) by positivity]
    _ = _ := mul_one _

/-- The sign-repair problem is known to be feasible. It returns the anchor on
immediate acceptance and otherwise decodes the endpoint of the cached
comparison-only kernel. -/
def feasibleAnswer (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (p : Fin m → ℚ) (K δ : ℚ) (large : 16≤K) (tol : 0<δ) (nz : 0<l1 p)
    (bounded : ∃v, ∀ i, 0 ≤ (p+(SparseNewton.matrix A) *ᵥ v) i ∧
      (p+(SparseNewton.matrix A) *ᵥ v) i ≤ 2*K*l1 p) :
    AuxiliaryAnswer (SparseNewton.matrix A) p δ :=
  if accepted : mass p≤δ*l1 p then .point p ⟨0,by simp⟩ accepted
  else
    let z := (phase A p K δ).value
    let y := recovered p K z
    let valid := decoded A full p K δ large tol nz bounded
    .point y valid.1 valid.2

theorem feasibleAnswer_eq (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (p : Fin m → ℚ) (K δ : ℚ) (large : 16≤K) (tol : 0<δ) (nz : 0<l1 p) (bounded) :
    feasibleAnswer A full p K δ large tol nz bounded =
      RoundedRepairPhase.auxiliary A full p K δ large tol (fun _ => bounded) := by
  by_cases accept : mass p≤δ*l1 p
  · simp only [feasibleAnswer,RoundedRepairPhase.auxiliary,dif_pos accept]
  · have answer := (decoded A full p K δ large tol nz bounded).2
    rw [phase_value A full p K δ large nz] at answer
    unfold feasibleAnswer RoundedRepairPhase.auxiliary
    simp only [dif_neg accept]
    generalize RoundedRepairPhase.phase_spec A full p K δ large tol nz = cert
    rcases cert with ⟨aff,a,b,c⟩
    simp only [phase_value A full p K δ large nz,dif_pos answer]

open private RepairTrial.tol RepairTrial.independent RepairTrial.base_l1 from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial

/-- Concrete backend with sparse Newton, cached orthogonal projections
and signed comparison rounding. Its result is identical to the certified
sign-repair backend on every supplied compact system. -/
def repairAuxiliary {E d : ℕ} (cells : SparseNewton.Entries E d) : RepairWithAuxiliary.Oracle cells := by
  intro q Q pos hr feasible
  let A := RepairTrial.inequalities cells
  let p := RepairWithAuxiliary.base E q
  have eq := RepairTrial.inequalities_matrix cells
  have full : independent (SparseNewton.matrix A) := by rw [eq]; exact RepairTrial.independent _
  have tol : 0<RepairWithAuxiliary.tolerance E d Q := by unfold RepairWithAuxiliary.tolerance RepairTrial.tol; positivity
  have nz : 0<l1 p := lt_of_lt_of_le (by norm_num) (RepairTrial.base_l1 (E:=E) q hr).1
  apply feasibleAnswer A full p 16 _ (by norm_num) tol nz
  rw [eq]
  exact RepairWithAuxiliary.bounded_base _ q hr feasible

theorem repairAuxiliary_eq {E d : ℕ} (cells : SparseNewton.Entries E d) :
    repairAuxiliary cells = RoundedRepairPhase.repairAuxiliary cells := by
  funext q Q pos hr feasible
  unfold repairAuxiliary RoundedRepairPhase.repairAuxiliary
  apply feasibleAnswer_eq

end Multiflow.DoubleClique.RepairComparisonGrid
