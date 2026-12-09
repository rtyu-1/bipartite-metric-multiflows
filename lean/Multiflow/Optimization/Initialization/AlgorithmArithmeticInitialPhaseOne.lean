import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialOracle
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialStart

/-! Phase I for a bounded nonnegative affine feasibility problem. Run the symmetric
three-block short-step system with its primal and dual roles interchanged, so the
input basis of directions can be used directly. A bounded feasible point embeds
with middle block zero and thus bounds the final artificial mass by the gap. -/
namespace Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne
open Finset Matrix AlgorithmArithmeticCG
open InitialBox (l1 mass negative AuxiliaryAnswer)
open InitialBox.Projection (Columns independent)
variable {n r : Nat}

private abbrev vec (n : Nat) := Fin n → ℚ
private abbrev left (i : Fin n) : Fin (symDim n) := i.castAdd (n+n)
private abbrev mid (i : Fin n) : Fin (symDim n) := Fin.natAdd n (i.castAdd n)
private abbrev right (i : Fin n) : Fin (symDim n) := Fin.natAdd n (Fin.natAdd n i)

private def blocks (a b c : vec n) : vec (symDim n) :=
  Fin.addCases a (Fin.addCases b c)

private theorem blocks_ext {x y : vec (symDim n)} (a : ∀ i, x (left i) = y (left i))
    (b : ∀ i, x (mid i) = y (mid i)) (c : ∀ i, x (right i) = y (right i)) : x=y := by
  funext j
  exact Fin.addCases a (Fin.addCases b c) j

private def extended (B : Columns (Fin n) r) : Columns (Fin (symDim n)) (r+n) :=
  fun j k => Fin.addCases
    (fun t => blocks (fun i=>B i t) (fun _=>0) (fun i=> -B i t) j)
    (fun t => blocks (fun i=>if i=t then 1 else 0) (fun i=>if i=t then 1 else 0)
      (fun i=>if i=t then -(1/2:ℚ) else 0) j) k


private theorem extended_apply (B : Columns (Fin n) r) (z : vec (r+n)) :
    let w := B *ᵥ (fun t=>z (t.castAdd n))
    let u := fun i=>z (Fin.natAdd r i)
    extended B *ᵥ z = blocks (fun i=>w i+u i) u (fun i=> -w i-u i/2) := by
  dsimp only
  apply blocks_ext <;> intro i <;>
    simp only [extended,blocks,left,mid,right,Matrix.mulVec,dotProduct,Fin.sum_univ_add,
      Fin.addCases_left,Fin.addCases_right] <;> (simp [ite_mul,Finset.sum_neg_distrib,neg_mul]; try ring)

private theorem extended_independent (B : Columns (Fin n) r) (full : independent B) :
    independent (extended B) := by
  intro z hz
  rw [extended_apply] at hz
  have van (i : Fin n) : z (Fin.natAdd r i)=0 := by
    simpa [mid,blocks] using congrFun hz (mid i)
  have orig := full (fun t=>z (t.castAdd n)) (by
    funext i
    simpa [blocks,left,van] using congrFun hz (left i))
  funext k
  exact Fin.addCases (fun t=>congrFun orig t) van k

private def swapped (p : vec n) (K : ℚ) : Point (symDim n) :=
  let z := start p K
  ⟨z.s,z.x,z.μ⟩

private theorem swapped_near (p : vec n) (K : ℚ) (large : 16≤K) (nonzero : 0<l1 p) :
    Near (swapped p K) := by
  obtain ⟨pos,both,cent⟩ := start_near p K large nonzero
  have comm (i : Fin (symDim n)) : (start p K).s[i.val]*(start p K).x[i.val] =
      (start p K).x[i.val]*(start p K).s[i.val] := mul_comm _ _
  exact ⟨pos,fun i=>(both i).symm, by simpa only [swapped,comm] using cent⟩

private abbrev scale (p : vec n) (K : ℚ) := 2*K*l1 p

private theorem coordinates_ofFn {m : Nat} (f : vec m) (i : Fin m) :
    coordinates (Vector.ofFn f) i=f i := by
  change (Vector.ofFn f)[i.val]=_
  simp

private theorem start_blocks (p : vec n) (K : ℚ) :
    coordinates (swapped p K).s =
      blocks (fun i=>2/3+p i/scale p K) (fun _=>2/3) (fun i=>2/3-p i/scale p K) := by
  apply blocks_ext <;> intro i <;>
    simp only [swapped,start,coordinates_ofFn,deviation,blocks,left,mid,right,
      Fin.addCases_left,Fin.addCases_right] <;> ring

private theorem start_dual (p : vec n) (K : ℚ) :
    coordinates (swapped p K).x = fun _=>2/3 := by
  funext i
  simp [coordinates,swapped,start]

private def recovered (p : vec n) (K : ℚ) (q : Point (symDim n)) : vec n :=
  fun i=>scale p K * (coordinates q.s (left i)-coordinates q.s (mid i))

private theorem recovered_affine (B : Columns (Fin n) r) (p : vec n) (K : ℚ)
    (sp : 0<scale p K) (q : Point (symDim n))
    (aff : ∃ u,coordinates q.s=coordinates (swapped p K).s+extended B *ᵥ u) :
    ∃ z, recovered p K q=p+B *ᵥ z := by
  obtain ⟨u,hu⟩ := aff
  refine ⟨scale p K • fun t=>u (t.castAdd n),?_⟩
  rw [mulVec_smul]
  funext i
  simp only [recovered,hu,start_blocks,extended_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,blocks,left,mid,Fin.addCases_left,Fin.addCases_right]
  field_simp [sp.ne']
  ring

private theorem mass_le_middle (p : vec n) (K : ℚ) (sp : 0≤scale p K)
    (q : Point (symDim n)) (near : Near q) :
    mass (recovered p K q) ≤ scale p K * ∑ i,coordinates q.s (mid i) := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have a : 0≤coordinates q.s (left i) := (near.2.1 (left i)).2.le
  have b : 0≤coordinates q.s (mid i) := (near.2.1 (mid i)).2.le
  apply max_le
  · dsimp only [recovered]
    linarith [mul_nonneg sp a]
  · exact mul_nonneg sp b

/-- A normalized bounded feasible point gives the comparison triple (v,0,1-v).
Its displacement from the initial point is explicitly in the extended column span. -/
private theorem benchmark (B : Columns (Fin n) r) (p : vec n) (K : ℚ) (sp : 0<scale p K)
    (z : vec r) (hb : ∀ i,0≤(p+B *ᵥ z) i ∧ (p+B *ᵥ z) i≤scale p K) :
    ∃ h : vec (symDim n), (∀ j,0≤h j) ∧ (∀ i,h (mid i)=0) ∧
      ∃ u,h=coordinates (swapped p K).s+extended B *ᵥ u := by
  let v := fun i=>(p+B *ᵥ z) i/scale p K
  let h := blocks v (fun _=>0) (fun i=>1-v i)
  refine ⟨h,?_,fun i=>by simp [h,blocks,mid],?_⟩
  · intro j
    refine Fin.addCases (fun i=>?_) (Fin.addCases (fun i=>?_) (fun i=>?_)) j
    · simpa [h,blocks,v] using div_nonneg (hb i).1 sp.le
    · simp [h,blocks]
    · simp only [h,blocks,Fin.addCases_right]
      exact sub_nonneg.mpr ((div_le_one₀ sp).mpr (hb i).2)
  · let u : vec (r+n) := Fin.addCases (fun k=> (scale p K)⁻¹*z k) (fun _=> -(2/3))
    refine ⟨u,?_⟩
    rw [start_blocks,extended_apply]
    have hu : (fun t=>u (t.castAdd n))=(scale p K)⁻¹ • z := by
      funext t
      simp [u]
    rw [hu,mulVec_smul]
    apply blocks_ext <;> intro i <;>
      simp only [h,v,u,blocks,left,mid,right,Fin.addCases_left,Fin.addCases_right,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring

private theorem start_price (p : vec n) (K : ℚ) (B : Columns (Fin n) r) (u : vec (r+n)) :
    dotProduct (coordinates (swapped p K).x) (extended B *ᵥ u) =
      ∑ i,u (Fin.natAdd r i) := by
  rw [start_dual,extended_apply]
  simp only [dotProduct,symDim,Fin.sum_univ_add,blocks,Fin.addCases_left,Fin.addCases_right]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Any feasible comparison triple with zero middle block bounds the total final
middle-block mass by the computed primal-dual gap. -/
private theorem middle_le_gap (B : Columns (Fin n) r) (p : vec n) (K : ℚ) (q : Point (symDim n))
    (near : Near q) (dual : (extended B).transpose *ᵥ coordinates q.x =
      (extended B).transpose *ᵥ coordinates (swapped p K).x)
    (aff : ∃ u,coordinates q.s=coordinates (swapped p K).s+extended B *ᵥ u)
    (h : vec (symDim n)) (hn : ∀ j,0≤h j) (hz : ∀ i,h (mid i)=0)
    (hu : ∃ b,h=coordinates (swapped p K).s+extended B *ᵥ b) :
    (∑ i,coordinates q.s (mid i)) ≤ dotProduct (coordinates q.x) (coordinates q.s) := by
  obtain ⟨a,ha⟩ := aff
  obtain ⟨b,hb⟩ := hu
  have diff : coordinates q.s-h=extended B *ᵥ (a-b) := by
    rw [ha,hb,mulVec_sub];abel
  have dm (i : Fin n) : coordinates q.s (mid i)=(a-b) (Fin.natAdd r i) := by
    have hh := congrFun diff (mid i)
    simpa [hz,extended_apply,blocks,mid] using hh
  have identity : dotProduct (coordinates q.x) (coordinates q.s-h) =
      ∑ i,coordinates q.s (mid i) := by
    calc
      _ = dotProduct (coordinates q.x) (extended B *ᵥ (a-b)) := by rw [diff]
      _ = dotProduct (coordinates (swapped p K).x) (extended B *ᵥ (a-b)) := by
        simp only [dotProduct_mulVec,←mulVec_transpose,dual]
      _ = _ := (start_price p K B _).trans ((sum_congr rfl (fun i _=>dm i)).symm)
  have nonneg : 0≤dotProduct (coordinates q.x) h :=
    sum_nonneg fun j _=>mul_nonneg (near.2.1 j).1.le (hn j)
  rw [dotProduct_sub] at identity
  linarith

/-- Average central-path parameter used to achieve the requested relative mass. -/
def tolerance (n : Nat) (K δ : ℚ) := δ/(4*K*((symDim n:ℚ)+1))

/-- The short-step kernel used when the anchor exceeds the requested tolerance. -/
def iterate (B : Columns (Fin n) r) (p : vec n) (K δ : ℚ) : Work (Point (symDim n)) :=
  toTolerance (extended B) (swapped p K) (tolerance n K δ)

/-- Allocate the symmetric matrix before entering the Newton loop. -/
private def iterateStored (B : Columns (Fin n) r) (p : vec n) (K δ : ℚ) : Work (Point (symDim n)) :=
  let cells := Vector.ofFn fun j => Vector.ofFn (extended B j)
  toTolerance (fun i k => cells[i.val][k.val]) (swapped p K) (tolerance n K δ)

@[csimp] private theorem iterate_impl : @iterate = @iterateStored := by
  funext n r B p K δ
  simp [iterateStored,iterate]

/-- Count the rational short-step operations of this kernel separately from
the final recovery and mass comparison. -/
theorem iterate_ops (B : Columns (Fin n) r) (full : independent B) (p : vec n) (K δ : ℚ) :
    (iterate B p K δ).ops ≤
      AlgorithmArithmeticSparse.Newton.Schedule.steps (symDim n) ((4/9)/tolerance n K δ) *
        (24*(symDim n+1)^3) :=
  run_ops _ (extended_independent B full) (swapped p K) _

/-- Alongside the Newton counter, retain the scalar setup charge of the branch executed. -/
structure OracleWork (α : Type u) (cap overhead : Nat) extends BoundedWork α cap where
  setupOps : Nat
  setupOps_le : setupOps ≤ overhead

/-- On stored input entries, the first relative-mass test takes at most
three operations per entry for each of the two norms, and two for scaling and comparison. -/
def testOps (n : Nat) := 6*n+2

/-- Materialize the symmetric extension once, initialize the symmetric
point and tolerance, decode the final point and test its mass. Index
arithmetic and generation of the iteration count are tracked separately. -/
def iterationSetup (n r : Nat) := 2*(symDim n)*(r+n) + 35*n+20

def setupBudget (n r : Nat) := testOps n + iterationSetup n r

/-- A relative-error affine feasibility oracle. Its sole geometric condition is that
a feasible input admits a nonnegative representative bounded by the normalization
scale. The initial and recovered negative masses are tested at runtime. -/
@[inline] def solveMeasuredUsing (B : Columns (Fin n) r) (full : independent B) (p : Fin n → ℚ) (K δ : ℚ)
    (large : 16≤K) (tol : 0<δ)
    (bounded : (∃ z,∀ i,0≤(p+B *ᵥ z) i) →
      ∃ z,∀ i,0≤(p+B *ᵥ z) i ∧ (p+B *ᵥ z) i≤2*K*l1 p)
    (kernel : Unit → Work (Point (symDim n)))
    (agrees : (kernel ()).value = (iterate B p K δ).value)
    (cap : Nat) (cost : (kernel ()).ops ≤ cap) :
    OracleWork (AuxiliaryAnswer B p δ) cap (setupBudget n r) := by
  if accepted : mass p≤δ*l1 p then
    exact ⟨⟨.point p ⟨0,by simp⟩ accepted,0,Nat.zero_le _⟩,testOps n,Nat.le_add_right _ _⟩
  else
    let run := kernel ()
    refine ⟨⟨?_,run.ops,cost⟩,testOps n + iterationSetup n r,le_rfl⟩
    have nonneg : 0≤l1 p := sum_nonneg fun i _=>abs_nonneg _
    have pos : 0<l1 p := by
      by_contra! zero
      have bound : mass p≤l1 p :=
        sum_le_sum fun i _=>max_le (neg_le_abs (p i)) (abs_nonneg _)
      exact accepted (bound.trans (zero.trans (mul_nonneg tol.le nonneg)))
    let η := tolerance n K δ
    have kp : 0<K := by linarith
    have ep : 0<η := by dsimp [η,tolerance];positivity
    have sp : 0<scale p K := by dsimp [scale]; positivity
    let C := extended B
    let initial := swapped p K
    let q := run.value
    have hi := swapped_near p K large pos
    have lin := extended_independent B full
    have same : q = (iterate B p K δ).value := agrees
    have near : Near q := same ▸ run_near C lin initial hi _
    obtain ⟨dual,aff⟩ := run_affine C lin initial hi
      (AlgorithmArithmeticSparse.Newton.Schedule.steps (symDim n) (initial.μ/η))
    change C.transpose *ᵥ coordinates (iterate B p K δ).value.x = _ at dual
    change (∃ v, coordinates (iterate B p K δ).value.s = coordinates initial.s+C *ᵥ v) at aff
    rw [← same] at dual aff
    have hq : ∃ z,recovered p K q=p+B *ᵥ z := recovered_affine B p K sp q aff
    let multiplier := scale p K
    let data := Vector.ofFn fun i : Fin n =>
      multiplier * (coordinates q.s (left i) - coordinates q.s (mid i))
    let y := coordinates data
    have correct : y = recovered p K q := by
      funext i
      simp [y,data,coordinates,multiplier,recovered]
    by_cases accept : mass y≤δ*l1 p
    · exact .point y (correct ▸ hq) accept
    · apply AuxiliaryAnswer.infeasible
      intro hf
      obtain ⟨z,hz⟩ := bounded hf
      obtain ⟨h,hn,h0,hu⟩ := benchmark B p K sp z hz
      have gap := (middle_le_gap B p K q near dual aff h hn h0 hu).trans (by simpa only [same] using gap_le C lin initial hi η ep)
      have massbound := (mass_le_middle p K sp.le q near).trans (mul_le_mul_of_nonneg_left gap sp.le)
      apply accept
      rw [correct]
      apply massbound.trans
      have card : (0:ℚ)≤symDim n := by positivity
      calc
        scale p K * ((9/8)*(symDim n)*η) =
            (δ*l1 p) * ((9/16)*(symDim n)/((symDim n:ℚ)+1)) := by
              dsimp [η,tolerance,scale]
              field_simp [kp.ne',show (symDim n:ℚ)+1≠0 by positivity]
              ring
        _ ≤ (δ*l1 p)*1 := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg tol.le pos.le)
          apply (div_le_one₀ (by positivity)).mpr
          linarith
        _ = _ := mul_one _

/-- Use the stored dense kernel for the standard Phase I entry. -/
def solveMeasured (B : Columns (Fin n) r) (full : independent B) (p : Fin n → ℚ) (K δ : ℚ)
    (large : 16≤K) (tol : 0<δ)
    (bounded : (∃ z,∀ i,0≤(p+B *ᵥ z) i) →
      ∃ z,∀ i,0≤(p+B *ᵥ z) i ∧ (p+B *ᵥ z) i≤2*K*l1 p)
    (cap : Nat) (cost : (iterate B p K δ).ops ≤ cap) :
    OracleWork (AuxiliaryAnswer B p δ) cap (setupBudget n r) :=
  solveMeasuredUsing B full p K δ large tol bounded (fun _ => iterate B p K δ) rfl cap cost

def solveWithWork (B : Columns (Fin n) r) (full : independent B) (p : Fin n → ℚ) (K δ : ℚ)
    (large : 16≤K) (tol : 0<δ)
    (bounded : (∃ z,∀ i,0≤(p+B *ᵥ z) i) →
      ∃ z,∀ i,0≤(p+B *ᵥ z) i ∧ (p+B *ᵥ z) i≤2*K*l1 p)
    (cap : Nat) (cost : (iterate B p K δ).ops ≤ cap) :
    BoundedWork (AuxiliaryAnswer B p δ) cap :=
  (solveMeasured B full p K δ large tol bounded cap cost).toBoundedWork

/-- The initial relative-mass test decides exactly whether a kernel call is charged. -/
theorem solveWithWork_ops (B : Columns (Fin n) r) (full : independent B) (p : Fin n → ℚ) (K δ : ℚ)
    (large : 16≤K) (tol : 0<δ)
    (bounded : (∃ z,∀ i,0≤(p+B *ᵥ z) i) →
      ∃ z,∀ i,0≤(p+B *ᵥ z) i ∧ (p+B *ᵥ z) i≤2*K*l1 p)
    (cap : Nat) (cost : (iterate B p K δ).ops ≤ cap) :
    (solveWithWork B full p K δ large tol bounded cap cost).ops =
      if mass p ≤ δ*l1 p then 0 else (iterate B p K δ).ops := by
  by_cases accepted : mass p ≤ δ*l1 p <;> simp [solveWithWork, solveMeasured, solveMeasuredUsing, accepted]

/-- The relative feasibility answer, discarding the Newton count. -/
def solve (B : Columns (Fin n) r) (full : independent B) (p : Fin n → ℚ) (K δ : ℚ)
    (large : 16≤K) (tol : 0<δ)
    (bounded : (∃ z,∀ i,0≤(p+B *ᵥ z) i) →
      ∃ z,∀ i,0≤(p+B *ᵥ z) i ∧ (p+B *ᵥ z) i≤2*K*l1 p) :
    AuxiliaryAnswer B p δ :=
  (solveWithWork B full p K δ large tol bounded _ (iterate_ops B full p K δ)).value

end Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne
