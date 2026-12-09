import Multiflow.Complexity.Pricing.DoubleCliquePricingRunWrites

/-! Operands constructed before a scalar price solve starts and while it
selects its two iteration counts. A partial maximum covers every comparison
in the finite supremum, independently of the traversal order. -/
namespace Multiflow.DoubleClique.ScalarSetupExecution

open Multiflow.AlgorithmArithmeticSparse OptimizedPricing SparseNewton Barrier
open RoundedSchedule (coolingSteps pricingSteps)
open InputPolynomial (numdenWidth)
open GeneratorRootBits RecursiveInputRegisters

variable {n m : ℕ} {G : Network n m}

/-- Both integer budgets use the same squared-coordinate formula, with the
capacity bound as the target and the row bound as the cooling seed. -/
def budgetRegisters (d x : ℕ) : List ℕ :=
  [0, 1, 2, 3, 4, 256, d, x, x^2, d*x^2, 1+d*x^2, 256*(1+d*x^2)]

def stepRegisters (G : Network n m) (c : Fin G.nE → ℕ) : List ℕ :=
  let r := (rows G).length
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let cold : ℚ := coolingRatio G
  let hot : ℚ := 4*((r:ℚ)+1)/(1/(B:ℚ))
  [r, r.sqrt, r.sqrt+1, 100, Newton.Schedule.block r,
    ⌈cold⌉₊, ⌈hot⌉₊, Nat.clog 2 ⌈cold⌉₊, Nat.clog 2 ⌈hot⌉₊,
    coolingSteps G, pricingSteps G B]

/-- The actual vector constructor branches on its coordinate owner. -/
def objectiveReads (G : Network n m) (c : Fin G.nE → ℕ) (j : Fin (dim G)) : List ℚ :=
  match (index G).symm j with
  | .inl e => [c e, 2, (SparseValue.objectiveVector G c)[j.val]]
  | .inr _ => [(SparseValue.objectiveVector G c)[j.val]]

theorem objective_edge (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    objectiveReads G c (index G (.inl e)) = [(c e:ℚ), 2, 2*(c e:ℚ)] := by
  simp [objectiveReads,SparseValue.objectiveVector]

theorem objective_vertex (c : Fin G.nE → ℕ) (i : Coordinate n m) (v : Fin G.nV) :
    objectiveReads G c (index G (.inr (i,v))) = [0] := by
  simp [objectiveReads,SparseValue.objectiveVector]

structure Registers (G : Network n m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop where
  maximum : ∀ t : Finset (Fin G.nE), (t.sup c).size ≤ W
  targetBudget : ∀ z ∈ budgetRegisters (dim G) (2*BoundedQuery.upper c), z.size ≤ W
  seedBudget : ∀ z ∈ budgetRegisters (dim G) (3*(rows G).length), z.size ≤ W
  steps : ∀ z ∈ stepRegisters G c, z.size ≤ W
  schedule : ∀ z ∈ RecursiveScalarInput.scheduleScalars G c, numdenWidth z ≤ W
  objective : ∀ j z, z ∈ objectiveReads G c j → numdenWidth z ≤ W
  start : ∀ j : Fin (dim G), numdenWidth (SparseNewton.start G)[j.val] ≤ W ∧
    numdenWidth (Vector.replicate (dim G) (0:ℚ))[j.val] ≤ W ∧
    numdenWidth (Barrier.seed G).value[j.val] ≤ W
  seedWrites : ∀ z ∈ DirectionWrites.seedEvents G, numdenWidth z ≤ W

private theorem size_of_nat {x W : ℕ} (h : numdenWidth (x:ℚ) ≤ W) : x.size ≤ W := by
  simpa only [Rat.num_natCast, Int.natAbs_natCast] using (le_max_left _ _).trans h

private theorem budget_le {d x : ℕ} (zero : d=0 → x=0)
    (z : ℕ) (hz : z ∈ budgetRegisters d x) :
    z ≤ max d (256*(1+d*x^2)) := by
  have square : x^2 ≤ d*x^2 := by
    by_cases hd : d=0
    · simp [hd,zero hd]
    · exact Nat.le_mul_of_pos_left _ (by omega)
  have small := Nat.le_self_pow (by decide : (2:ℕ)≠0) x
  have prod : d*x^2 ≤ 256*(1+d*x^2) := by omega
  simp only [budgetRegisters, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with e|e|e|e|e|e|e|e|e|e|e|e <;> subst z <;> omega

private theorem product_size (x y : ℕ) : (x*y).size ≤ x.size+y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)

private theorem step_width {W : ℕ} (c : Fin G.nE → ℕ)
    (regs : RecursiveScalarInput.ScheduleRegisters G c W) :
    ∀ z ∈ stepRegisters G c, z.size ≤ 2*W := by
  let r := (rows G).length
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let v := 4*(r+1)*B
  have hot : 4*((r:ℚ)+1)/(1/(B:ℚ)) = (v:ℚ) := by simp [v,div_div_eq_mul_div]
  have listed (z) (h : z∈RecursiveScalarInput.scheduleScalars G c) := regs.scalar z h
  have rr : r.size ≤ W := size_of_nat (listed _ (by simp [r,RecursiveScalarInput.scheduleScalars]))
  have bb : (Newton.Schedule.block r).size ≤ W := size_of_nat
    (listed _ (by simp [r,RecursiveScalarInput.scheduleScalars]))
  have cr : (coolingRatio G).size ≤ W := size_of_nat
    (listed _ (by simp [RecursiveScalarInput.scheduleScalars]))
  have vr : v.size ≤ W := size_of_nat (by
    rw [←hot]
    exact listed _ (by simp [r,B,RecursiveScalarInput.scheduleScalars]))
  have clog {x : ℕ} (hx : x.size≤W) : (Nat.clog 2 x).size ≤ W :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans
      (((Nat.le_pow_iff_clog_le (by decide)).mp (Nat.lt_size_self x).le).trans hx)
  have smaller (x : ℕ) (h : x≤Newton.Schedule.block r) :=
    (Nat.size_le_size h).trans bb
  have plus := smaller (r.sqrt+1) (by unfold Newton.Schedule.block; omega)
  have sq := smaller r.sqrt (by unfold Newton.Schedule.block; omega)
  have hundred := smaller 100 (by unfold Newton.Schedule.block; omega)
  have cold := (product_size (Newton.Schedule.block r) (Nat.clog 2 (coolingRatio G))).trans
    (Nat.add_le_add bb (clog cr))
  have warm := (product_size (Newton.Schedule.block r) (Nat.clog 2 v)).trans
    (Nat.add_le_add bb (clog vr))
  intro z mem
  change z ∈ [r,r.sqrt,r.sqrt+1,100,Newton.Schedule.block r,⌈(coolingRatio G:ℚ)⌉₊,
    ⌈4*((r:ℚ)+1)/(1/(B:ℚ))⌉₊,Nat.clog 2 ⌈(coolingRatio G:ℚ)⌉₊,
    Nat.clog 2 ⌈4*((r:ℚ)+1)/(1/(B:ℚ))⌉₊,
    Newton.Schedule.block r*Nat.clog 2 ⌈(coolingRatio G:ℚ)⌉₊,
    Newton.Schedule.block r*Nat.clog 2 ⌈4*((r:ℚ)+1)/(1/(B:ℚ))⌉₊] at mem
  simp only [hot, Nat.ceil_natCast, List.mem_cons, List.not_mem_nil, or_false] at mem
  have lc := clog cr
  have lh := clog vr
  rcases mem with e|e|e|e|e|e|e|e|e|e|e <;> subst z <;> omega

theorem of_registers {W s t : ℕ} (c : Fin G.nE → ℕ)
    (regs : RecursiveScalarInput.ScheduleRegisters G c s) (hs : s ≤ W)
    (seed : RecursiveScalarInput.SeedRegisters G t) (ht : t ≤ W) :
    Registers G c (2*W) := by
  let d := dim G
  let R := (rows G).length
  let U := BoundedQuery.upper c
  have row : d≤R := by dsimp [d,R]; rw [row_count]; omega
  have er : G.nE≤d := by unfold d dim; omega
  have rowzero (z : d=0) : R=0 := by
    have e : G.nE=0 := by omega
    simpa [R, row_count, e, ←show dim G=d from rfl, z]
  have uzero (z : d=0) : U=0 := by
    apply Nat.eq_zero_of_le_zero (BoundedQuery.upper_le c 0 ?_)
    intro i
    have := i.isLt
    omega
  have bind (z) (h : z∈RecursiveScalarInput.scheduleScalars G c) := regs.scalar z h
  have rr : R.size ≤ s := size_of_nat (bind _ (by simp [R,RecursiveScalarInput.scheduleScalars]))
  have dd := (Nat.size_le_size row).trans rr
  have target : (256*(1+d*(2*U)^2)).size ≤ s := size_of_nat
    (x:=BoundedQuery.ratio G U) (bind _ (by simp [U,RecursiveScalarInput.scheduleScalars]))
  have cold : (256*(1+d*(3*R)^2)).size ≤ s := size_of_nat
    (x:=coolingRatio G) (bind _ (by simp [RecursiveScalarInput.scheduleScalars]))
  have budget {x : ℕ} (zero : d=0 → x=0) (bound : (256*(1+d*x^2)).size≤s)
      (z) (hit : z∈budgetRegisters d x) : z.size≤2*W := by
    have h := budget_le zero z hit
    rcases le_max_iff.mp h with h | h
    · exact (Nat.size_le_size h).trans (by omega)
    · exact (Nat.size_le_size h).trans (by omega)
  have tar := budget (x:=2*U) (fun z => by simp only [uzero z,Nat.mul_zero]) target
  have cold' := budget (x:=3*R) (fun z => by simp only [rowzero z,Nat.mul_zero]) cold
  have ration (z) (h : z∈RecursiveScalarInput.scheduleScalars G c) : numdenWidth z≤2*W :=
    (regs.scalar z h).trans (by omega)
  refine ⟨?_,tar,cold',fun z hz => (step_width c regs z hz).trans (by omega),ration,?_,?_,?_⟩
  · intro subset
    have top : subset.sup c ≤ U := Finset.sup_le (fun e _ => BoundedQuery.le_upper c e)
    exact (Nat.size_le_size (top.trans (by omega : U≤2*U))).trans
      (tar _ (by simp [budgetRegisters]))
  · intro j z mem
    unfold objectiveReads at mem
    split at mem
    next e _ =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h|h <;> subst z
      · exact (regs.capacity e).1.trans (by omega)
      · exact ration _ (by simp [RecursiveScalarInput.scheduleScalars])
      · exact (regs.target j).1.trans (by omega)
    next _ _ =>
      simp only [List.mem_singleton] at mem
      subst z
      exact (regs.target j).1.trans (by omega)
  · intro j
    obtain ⟨a,b⟩ := seed.stored j
    refine ⟨?_,?_,(max_le a b).trans (by omega)⟩
    · simpa [SparseNewton.start] using ration 4 (by simp [RecursiveScalarInput.scheduleScalars])
    · simpa using ration 0 (by simp [RecursiveScalarInput.scheduleScalars])
  · intro z hz
    exact (DirectionWrites.seed_bits seed z hz).trans (by omega)

theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d) :
    Registers G (ProjectionQueryBits.queryAt d a.rays) (2*W) := by
  obtain ⟨s,hs,schedule,_⟩ := stages.schedule
  obtain ⟨t,ht,seed⟩ := stages.seed
  exact of_registers _ (schedule d mode a ha) hs seed ht

theorem recursive {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (root : RootCall)
    (initial : root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory root frame) {a b : ℕ}
    {H : Network a b} {d : Fin H.nE → ℕ} (probe : RootProbe frame H d) :
    Registers H d (2*W) := by
  obtain ⟨s,hs,_,schedule⟩ := stages.schedule
  obtain ⟨t,ht,inner⟩ := stages.recursion
  exact of_registers _ (schedule root initial history probe) hs
    (inner root initial history probe).2.1 ht

open RecursiveRoundedPriceBits

/-- Objectives consumed by the integer mesh scan, including the switch, in
the same order and multiplicity as the work account for this solve. -/
def Mesh (G : Network n m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  ∀ q ∈ RoundedWork.meshObjectives G (cp G c) (ratio c), RoundedWork.MeshWidth G q W

private theorem mesh_call (c : Fin G.nE → ℕ) {q : Vec (dim G)}
    (hq : q ∈ RoundedWork.meshObjectives G (cp G c) (ratio c)) :
    ∃ x, NewtonCall G c x q := by
  simp only [RoundedWork.meshObjectives,List.mem_append,List.mem_ofFn,List.mem_cons] at hq
  rcases hq with ⟨i,rfl⟩ | h | ⟨i,rfl⟩
  · exact ⟨_,NewtonCall.cooling i i.isLt⟩
  · subst q
    exact ⟨_,NewtonCall.transition⟩
  · exact ⟨_,NewtonCall.growing i i.isLt⟩

private theorem geometry {W : ℕ} (row : (rows G).length.size ≤ W) :
    RoundedSchedule.geometryBits G ≤ 2*W+12 := by
  let r := (rows G).length
  let P := 2^W
  have rr : r < P := Nat.size_le.mp row
  have dimle : dim G ≤ r := by unfold r; rw [row_count]; omega
  have first : r+1 ≤ P := by omega
  have second : 8*dim G+3*r+1 ≤ 16*P := by omega
  have product := Nat.mul_le_mul (Nat.mul_le_mul_left 96 first) second
  apply Nat.size_le.mpr
  change 96*(r+1)*(8*dim G+3*r+1)<2^(2*W+12)
  rw [two_mul, pow_add, pow_add]
  change _ < (P*P)*4096
  exact product.trans_lt (by have pos : 0<P := pow_pos (by decide) W; nlinarith)

private theorem mesh_mono {u v : ℕ} {q : Vec (dim G)} (r : RoundedWork.MeshWidth G q u)
    (room : u≤v) : RoundedWork.MeshWidth G q v :=
  ⟨fun j => (r.1 j).trans room, fun a b h => (r.2.1 a b h).trans room,
    fun i hi => (r.2.2 i hi).trans room⟩

open private PricingRunWrites.projection_call from Multiflow.Complexity.Pricing.DoubleCliquePricingRunWrites

theorem outer_mesh {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d) :
    Mesh G (ProjectionQueryBits.queryAt d a.rays) W := by
  obtain ⟨s,hs,visits⟩ := stages.outer
  intro q hq
  obtain ⟨x,call⟩ := mesh_call _ hq
  exact mesh_mono ((visits d mode a ha).query.newton (PricingRunWrites.projection_call call)).mesh hs

theorem recursive_mesh {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (root : RootCall)
    (initial : root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory root frame) {a b : ℕ}
    {H : Network a b} {d : Fin H.nE → ℕ} (probe : RootProbe frame H d) :
    Mesh H d (3*W+12) := by
  obtain ⟨s,hs,_,schedule⟩ := stages.schedule
  obtain ⟨t,ht,inner⟩ := stages.recursion
  have row : (rows H).length.size ≤ W := (size_of_nat ((schedule root initial history probe).scalar
    ((rows H).length:ℚ) (by simp [RecursiveScalarInput.scheduleScalars]))).trans hs
  have geo := geometry row
  intro q hq
  obtain ⟨x,call⟩ := mesh_call _ hq
  apply mesh_mono (RoundedWork.meshWidth_bound H q W ?_) (by omega)
  intro j
  exact ((inner root initial history probe).1 _ (NewtonRead.objective call j rfl)).1.trans ht

/-- The typed objective generator performs exactly one rational multiplication
per physical edge: the remaining coordinates start at zero. Together with
the edge maximum, final bill, coordinate and label readout, the existing
quadratic allowance covers these operations for the actual Newton endpoint. -/
theorem report_charge (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let x := (RoundedWork.pricePoint G (cp G c) (ratio c)).value
    ∀ ok : ∀ r∈rows G, 0≤slack r x,
      (PricingRunWrites.events G c).length +
        (6*G.nE + (Prepared.ownerTable G).ops + 8*dim G + 8 +
          (SparseValue.readPrices x ok).witnessOps hn hm c) ≤ (RoundedScalar.report hn hm c).ops := by
  intro x ok
  rw [PricingRunWrites.events_length, RoundedScalar.charge]
  exact Nat.add_le_add_left (BoundedQuery.readout_charge hn hm c (SparseValue.readPrices x ok)) _

/-- The integer mesh has a separate exact cost. Its objective sequence is
the same sequence to which the bounds in this module apply. -/
theorem mesh_charge (c : Fin G.nE → ℕ) :
    RoundedWork.meshOps G (cp G c) (ratio c) =
      (coolingSteps G+1+pricingSteps G (ratio c))*(2*dim G+8) :=
  RoundedWork.meshOps_eq G _ _

/-- One input polynomial before either capacity mode, query selection, or a
recursive change of graph. The precise per-stage width can be retained. -/
structure Endpoint (G : Network n m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop where
  setup : ∃ s≤W, Registers G c s
  mesh : ∃ s≤W, Mesh G c s

theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      let W := C*(InputPolynomial.input G c)^k
      (∀ d : Fin G.nE → ℕ, (d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) →
        ∀ a ∈ ProjectionSearchBits.sites hn hm d, Endpoint G (ProjectionQueryBits.queryAt d a.rays) W) ∧
      ∀ root : RootCall, (root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
          root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
        ∀ {frame : RootCall}, FrameHistory root frame → ∀ {a b : ℕ} {H : Network a b} {d},
          RootProbe frame H d → Endpoint H d W := by
  obtain ⟨A,k,stages⟩ := RoundedRunBounds.original
  refine ⟨3*A+12,k,?_⟩
  intro n m hn hm G c
  let S := InputPolynomial.input G c
  let W := A*S^k
  have one : 1≤S^k := one_le_pow₀ (by unfold S InputPolynomial.input; omega)
  have room : 3*W+12 ≤ (3*A+12)*S^k := by
    dsimp only [W]
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  constructor
  · intro d mode a ha
    exact ⟨⟨2*W,(by omega : 2*W≤3*W+12).trans room,outer (stages hn hm G c) d mode a ha⟩,
      ⟨W,(by omega : W≤3*W+12).trans room,outer_mesh (stages hn hm G c) d mode a ha⟩⟩
  · intro root initial frame history a b H d probe
    exact ⟨⟨2*W,(by omega : 2*W≤3*W+12).trans room,recursive (stages hn hm G c) root initial history probe⟩,
      ⟨3*W+12,room,recursive_mesh (stages hn hm G c) root initial history probe⟩⟩

end Multiflow.DoubleClique.ScalarSetupExecution
