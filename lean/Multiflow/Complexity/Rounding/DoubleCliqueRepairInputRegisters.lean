import Multiflow.Optimization.FlowRecovery.DoubleCliquePhysicalRepairExecutionWork
import Multiflow.Complexity.Rounding.DoubleCliqueRepairRegisterWidths
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! Coordinates sent to sign repair are computed on a bounded integer grid.
Here the queries are the ones recorded by the original-capacity solver. -/
namespace Multiflow.DoubleClique.RepairInputRegisters
open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmeticCG (Fits)
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate steps)
open RepairNewtonBits RepairExecutionWork CompactTightSystem
variable {n m : ℕ} {G : Network n m}

private theorem query_eq {d : ℕ} (K : ℕ) (I : Finset (Fin d)) (a : Fin d → ℚ) :
    query K I a = signQuery (RepairRound.grid d K) ((K:ℚ)*SignProtection.error I a) I a := by
  funext i
  simp only [query,signQuery,Vector.getElem_ofFn]

/-- At these dimensions the grid can encode each reduced numerator and
denominator in a number of bits polynomial in the original graph size. -/
private theorem precision_width (G : Network n m) (c : Fin G.nE → ℕ) :
    2*(RepairSchedule.precision (rowCount G) (colCount G) 2).size+1 ≤ 800003*(InputPolynomial.input G c)^3 := by
  let E := rowCount G
  let d := colCount G
  let v := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 v
  let N := InputPolynomial.input G c
  have h := CompactRepairBudget.shape G 0 2 (Nat.zero_le _) le_rfl
  have large : RepairSchedule.size E d ≤ 100*v*L := by
    simpa only [RepairSchedule.width,Nat.add_zero] using h.1
  have log : RepairSchedule.logarithm E d 2 ≤ 10*L := h.2.2
  have pre := (compact_sign_parameters E d 2).1
  have vN : v≤N := by unfold v N InputPolynomial.input; omega
  have cg : Nat.clog 2 v≤v := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
  have LN : L≤N := by unfold L v N InputPolynomial.input at *; omega
  have one : 1≤N := by unfold N InputPolynomial.input; omega
  have cube : 1≤N^3 := one_le_pow₀ one
  have prod := Nat.mul_le_mul large log
  have poly : 100*v*L*(10*L)≤1000*N^3 := calc
    _ ≤ 100*N*N*(10*N) := by gcongr
    _ = _ := by ring
  change 2*(RepairSchedule.precision E d 2).size+1 ≤ 800003*N^3
  rw [Nat.mul_assoc] at pre
  omega

/-- For each query sent by the actual repair loop, including one accepted
by its immediate mass test, the same cubic bounds every input coordinate. -/
theorem query_registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (q) (mem : q ∈ (PhysicalRepairExecutionWork.run hn hm c).val.queries) (i) :
    |q i| ≤ 1 ∧ max (q i).num.natAbs.size (q i).den.size ≤ 800003*(InputPolynomial.input G c)^3 := by
  let K := StrongFeasibility.scale (rowCount G) (colCount G) 1
  let Q := RepairRound.grid (colCount G) K
  obtain ⟨I,a,rfl⟩ := (PhysicalRepairExecutionWork.run hn hm c).val.origin q mem
  rw [query_eq]
  have pos : 0<Q := RepairSchedule.precision_pos (rowCount G) (colCount G) 2
  have h := signQuery_bits Q pos ((K:ℚ)*SignProtection.error I a) I a i
  refine ⟨h.1,(max_le ?_ ?_).trans (precision_width G c)⟩
  · apply (Nat.size_le_size (show _ ≤ 2^(2*Q.size) from ?_)).trans
    · rw [Nat.size_pow]; exact le_rfl
    · exact_mod_cast ((Int.natCast_natAbs _).le.trans h.2.1)
  · exact (Nat.size_le_size h.2.2).trans (by rw [Nat.size_pow]; exact le_rfl)

/-- On each Newton iteration of a recorded query this is the advance
trace for that query's own normalized anchor and the actual price label. -/
theorem query_newton (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (q) (mem : q ∈ (PhysicalRepairExecutionWork.run hn hm c).val.queries) :
    let E := rowCount G
    let d := colCount G
    let Q := RepairSchedule.precision E d 2
    let size := RepairTrial.count E d
    let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
    let A := signCells (SparseCoefficients.compact hn f).cells
    let r := signRatio E d Q
    let k := RepairRounding.gridBits (symDim size) r
    let N := steps (symDim size) r
    let W := phaseInputBits (symDim size) (d+size) A.length 1 (signAnchorBits size (2*Q.size)) k N
    ∀ j<N, AdvanceTrace A (RoundedRepairPhase.pointAt A (signAnchor E q) k j) (rate (symDim size)) W := by
  obtain ⟨I,a,rfl⟩ := (PhysicalRepairExecutionWork.run hn hm c).val.origin q mem
  rw [query_eq]
  dsimp only
  intro j live
  exact compact_sign_newton_trace hn _ _ (RepairSchedule.precision_pos _ _ 2) _ I a j live


private theorem phase_mem {d : ℕ} (E Q : ℕ) (qs : List (Fin d → ℚ)) (q)
    (h : q∈phases E Q qs) : q∈qs := by
  obtain ⟨v,mem,atCall⟩ := List.mem_flatMap.mp h
  dsimp only [entered] at atCall
  split at atCall
  · simp at atCall
  · obtain rfl := List.mem_singleton.mp atCall
    exact mem

/-- The raw Newton step and the two projected grid resets performed for one query. -/
def EachStep (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (q : Fin (colCount G) → ℚ) :=
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let m := RepairTrial.count E d
  let M := symDim m
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let A := signCells (SparseCoefficients.compact hn f).cells
  let T := (CachedRepairProjection.prepare A).value
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let N := steps M ratio
  let B := signAnchorBits m (2*Q.size)
  let W := phaseInputBits M (d+m) A.length 1 B k N
  let base := signAnchor E q
  ∀ j<N,
    AdvanceTrace A (RoundedRepairPhase.pointAt A base k j) (rate M) W ∧
    let z := (RepairComparisonGrid.runWith A T (RepairComparisonGrid.setup M k).value base (rate M) j).value
    RepairComparisonGridBits.ResetTrace T base (nextPoint A z (rate M)) k B (readoutBits M (d+m) A.length W)
      (CachedRepairProjectionBits.entryBits M (d+m) (2*A.length))

/-- Substitute the sparse entries actually used by the solver in all
the register widths of a Newton iteration and its two grid resets. -/
def actualWidths (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : List ℕ :=
  let E := rowCount G
  let d := colCount G
  let Q := RepairSchedule.precision E d 2
  let m := RepairTrial.count E d
  let M := symDim m
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let len := (signCells (SparseCoefficients.compact hn f).cells).length
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits M ratio
  let B := signAnchorBits m (2*Q.size)
  widths M (d+m) len (phaseInputBits M (d+m) len 1 B k (steps M ratio)) k B

private theorem actualWidths_eq (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
    actualWidths hn hm c = phaseWidths (rowCount G) (colCount G) (SparseCoefficients.compact hn f).cells.length := by
  simp only [actualWidths,phaseWidths,signCells,SparseNewton.extend_length,RepairTrial.inequalities_length]

/-- All bounds refer to the original solver's own price label, table and
query list. Only queries which pass the entry test have Newton iterations. -/
def Registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) :=
  let E := rowCount G
  let d := colCount G
  let qs := (PhysicalRepairExecutionWork.run hn hm c).val.queries
  (∀ q∈qs, ∀ i, |q i|≤1 ∧ max (q i).num.natAbs.size (q i).den.size ≤ W) ∧
  (∀ q∈phases E (RepairSchedule.precision E d 2) qs, EachStep hn hm c q) ∧
  ∀ b∈actualWidths hn hm c, b+1≤W

theorem Registers.mono {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {v w : ℕ}
    (h : Registers hn hm c v) (le : v≤w) : Registers hn hm c w := by
  refine ⟨?_,h.2.1,fun b mem => (h.2.2 b mem).trans le⟩
  intro q mem i
  have fit := h.1 q mem i
  exact ⟨fit.1,fit.2.trans le⟩

private theorem entered_steps (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (q)
    (mem : q∈phases (rowCount G) (RepairSchedule.precision (rowCount G) (colCount G) 2)
      (PhysicalRepairExecutionWork.run hn hm c).val.queries) : EachStep hn hm c q := by
  have inList := phase_mem _ _ _ _ mem
  have tr := query_newton hn hm c q inList
  obtain ⟨I,a,hq⟩ := (PhysicalRepairExecutionWork.run hn hm c).val.origin q inList
  unfold EachStep
  dsimp only
  intro j live
  refine ⟨tr j live,?_⟩
  rw [hq,query_eq]
  exact RepairComparisonGridBits.compact_reset_trace hn _ _ (RepairSchedule.precision_pos _ _ 2) _ I a j live

private theorem from_size (C k : ℕ) (poly : ∀ e d z : ℕ, (phaseWidths e d z).sum+1≤C*(2+e+d+z)^k)
    (hn : 0<n) (hm : 0<m) (src c : Fin G.nE → ℕ)
    (inputBound : InputPolynomial.input G c ≤ 2*InputPolynomial.input G src) :
    Registers hn hm c ((6400024+C*100^k)*(InputPolynomial.input G src)^(3+2*k)) := by
  let N := InputPolynomial.input G src
  let S := 1+G.nV+G.nE
  let l := 1+Nat.clog 2 S
  let E := rowCount G
  let d := colCount G
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  let nz := (SparseCoefficients.compact hn f).cells.length
  have Npos : 0<N := by dsimp [N,InputPolynomial.input]; omega
  have vN : S≤N := by dsimp [S,N,InputPolynomial.input]; omega
  have cg : Nat.clog 2 S≤S := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
  have lN : l≤N := by dsimp only [l,S,N,InputPolynomial.input] at *; omega
  have len := SparseCoefficients.compact_length hn f
  have dim := (CompactRepairBudget.shape G nz 2 len le_rfl).1
  change 2+E+d+nz≤100*S*l at dim
  have dimension : 2+E+d+nz≤100*N^2 := dim.trans (by rw [pow_two,←Nat.mul_assoc]; gcongr)
  have small : (phaseWidths E d nz).sum+1≤C*100^k*N^(2*k) := calc
    _ ≤ C*(2+E+d+nz)^k := poly _ _ _
    _ ≤ C*(100*N^2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dimension _)
    _ = _ := by rw [mul_pow,←pow_mul]; ring
  have left : 800003*(InputPolynomial.input G c)^3≤6400024*N^3 := calc
    _ ≤ 800003*(2*N)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inputBound _)
    _ = _ := by ring
  have leftWide := Nat.mul_le_mul_left 6400024 (Nat.pow_le_pow_right Npos (Nat.le_add_right 3 (2*k)))
  have rightWide := Nat.mul_le_mul_left (C*100^k) (Nat.pow_le_pow_right Npos (Nat.le_add_left (2*k) 3))
  refine ⟨?_,entered_steps hn hm c,?_⟩
  · intro q mem i
    obtain ⟨h,sz⟩ := query_registers hn hm c q mem i
    exact ⟨h,((sz.trans left).trans leftWide).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))⟩
  · intro b mem
    rw [actualWidths_eq hn hm c] at mem
    have le := Nat.add_le_add_right (List.le_sum_of_mem mem) 1
    exact ((le.trans small).trans rightWide).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

/-- One input polynomial covers both the inner-Eulerian call and the call
on doubled capacities used by the quarter-integral solver. -/
theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ),
      Registers hn hm c (C*(InputPolynomial.input G c)^k) ∧
      Registers hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,poly⟩ := shape_bound
  refine ⟨6400024+C*100^k,3+2*k,?_⟩
  intro n m G hn hm c
  constructor
  · apply from_size C k poly
    omega
  · apply from_size C k poly
    have doubled := InputPolynomial.doubled_bits (G:=G) c
    unfold InputPolynomial.input
    omega

end Multiflow.DoubleClique.RepairInputRegisters
