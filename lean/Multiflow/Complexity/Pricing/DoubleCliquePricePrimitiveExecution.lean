import Multiflow.Complexity.Rounding.DoubleCliqueCompactPivotExecution
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFallbackExecution
import Multiflow.Complexity.Registers.DoubleCliqueRatPrimitiveBits
import Multiflow.Complexity.Pricing.DoubleCliqueThresholdExecution
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPoleRegisters
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOracleVisits
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits
import Multiflow.Complexity.Pricing.DoubleCliqueScalarSetupExecution

/-! Integer temporaries in the ratio scans of the actual compact support and
cone pivots. The scalar readout also increments an integral evaluation
counter, including when a repeated candidate leaves the winner unchanged. -/
namespace Multiflow.DoubleClique.PricePrimitiveExecution

open RatPrimitiveBits InputPolynomial ProjectionArithmeticExecution CompactTightSystem
open SupportExecution (physicalCalls Search)
open ConePivotExecution (frameScan)
open CapacityDecompositionBits (Visit)
variable {n m : ℕ} {G : Network n m}

/-- Division forms the reciprocal and then the reduced product. Both sets of
integer results and temporaries belong to the pinned rational implementation. -/
structure Division (a b : ℚ) (W : ℕ) : Prop where
  reciprocal : (inverse b).Returns b.inv
  quotient : (product a b.inv).Returns (a/b)
  reciprocalBits : (inverse b).Small W
  quotientBits : (product a b.inv).Small (2*W)

private theorem division (a b : ℚ) {W : ℕ} (ha : numdenWidth a≤W) (hb : numdenWidth b≤W) :
    Division a b W :=
  ⟨inverse_returns b, division_returns a b, (division_small a b ha hb).1, (division_small a b ha hb).2⟩

/-- The implementation of `a ≤ b` reverses the operands of its strict test.
This matters for the two signed cross-products when the sign shortcuts fail. -/
structure LeTest (a b : ℚ) (W : ℕ) : Prop where
  choice : ((less b a).1=false) ↔ a≤b
  bits : ∀ z∈(less b a).2, z.size≤2*W

private theorem leTest (a b : ℚ) {W : ℕ} (ha : numdenWidth a≤W) (hb : numdenWidth b≤W) :
    LeTest a b W := by
  refine ⟨?_,less_small b a hb ha⟩
  rw [less_returns]
  rfl

structure Ratios (ops : List Op) (W : ℕ) : Prop where
  divisions : ∀ a b, .div a b∈ops → Division a b W
  strictTests : ∀ a b, .less a b∈ops →
    (((less a b).1=true) ↔ a<b) ∧ ∀ z∈(less a b).2, z.size≤2*W
  minimumTests : ∀ a b, .le a b∈ops → LeTest a b W

theorem ratios {ops : List Op} {W : ℕ} (h : StreamingPivotExecution.Bounded W ops) : Ratios ops W := by
  constructor
  · intro a b seen
    exact division _ _ (h _ seen _ (by simp [Op.registers])) (h _ seen _ (by simp [Op.registers]))
  · intro a b seen
    refine ⟨?_,less_small a b (h _ seen _ (by simp [Op.registers])) (h _ seen _ (by simp [Op.registers]))⟩
    rw [less_returns]
    rfl
  · intro a b seen
    exact leTest _ _ (h _ seen _ (by simp [Op.registers])) (h _ seen _ (by simp [Op.registers]))

/-- Quantify the actual support calls, and only the pivots that found a
direction. The meter `CompactPivotExecution.encode_charge` counts these same
pivots, retaining their losing ratio comparisons. -/
theorem compact : ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m)
    (c t : Fin G.nE→ℕ), (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ∀ (i : ℕ) (a : Search (colCount G)), (physicalCalls hn hm t)[i]?=some a → ∀ w, a.direction=some w →
      Ratios (CompactPivotExecution.pivot a.point w).2 (C*(input G c)^k) := by
  obtain ⟨C,k,both⟩ := CompactPivotExecution.original
  refine ⟨C,k,?_⟩
  intro n m hn hm G c t mode i a seen w found
  have phys : CompactPivotExecution.Physical hn hm t (C*(input G c)^k) := by
    rcases mode with eq|eq <;> subst t
    · exact (both hn hm G c).1
    · exact (both hn hm G c).2
  exact ratios (phys i a seen w found).1

/-- A cone scan first reads an integer zero guard. A live entry divides by
the physical integer weight, and a previous live entry triggers `≤`. -/
def ConeInstruction (W : ℕ) : ConePivotExecution.Event → Prop
  | .zeroTest x => x.size≤W
  | .divide a x => x.size≤W ∧ Division a (x:ℚ) W
  | .compare a b => LeTest a b W

private theorem instruction {W : ℕ} (op : ConePivotExecution.Event)
    (h : ∀ z∈op.registers, numdenWidth z≤W) : ConeInstruction W op := by
  cases op with
  | zeroTest x =>
    have reg := h (x:ℚ) (by simp [ConePivotExecution.Event.registers])
    simpa [numdenWidth] using (max_le_iff.mp reg).1
  | divide a x =>
    have reg := h (x:ℚ) (by simp [ConePivotExecution.Event.registers])
    refine ⟨?_,division a _ (h _ (by simp [ConePivotExecution.Event.registers])) reg⟩
    simpa [numdenWidth] using (max_le_iff.mp reg).1
  | compare a b =>
    exact leTest _ _ (h _ (by simp [ConePivotExecution.Event.registers])) (h _ (by simp [ConePivotExecution.Event.registers]))

theorem cone (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ)
    (mode : t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) (even : InnerEuler G t) :
    let S := (RoundedFallbackExecution.prepared hn hm t even).setup.value
    let H := G.nE*(1+Nat.clog 2 G.nE)
    ∀ {f b P}, Visit S f b P → ∀ large : 1<f.d, ∀ op ∈ (frameScan f b P large).events,
      ConeInstruction ((Finset.univ.sup c).size+1+H+H+1) op := by
  intro S H f b P reached large op seen
  exact instruction op (ConePivotExecution.original hn hm G c t mode even reached large op seen)

open RoundedConeExecution
open Multiflow.Algorithm.ArithmeticCone hiding descend
open private RoundedConeExecution.baseReads from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedConeExecution
open private ConeInputRegisters.liftValues from Multiflow.Optimization.SupportReduction.DoubleCliqueConeInputRegisters
open private descend from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeRun

private theorem chronological {p : ℕ} (v u : State p) (seen : u∈frames v) {z : ℚ}
    (read : z∈registers u) : z∈depthFirst v := by
  rw [frames] at seen
  rw [depthFirst]
  by_cases large : 1<v.f.d
  · rw [dif_pos large] at seen ⊢
    rcases List.mem_cons.mp seen with rfl|child
    · rcases List.mem_append.mp read with front|back
      · exact List.mem_append_left _ (List.mem_append_left _ front)
      · exact List.mem_append_right _ back
    · exact List.mem_append_left _ (List.mem_append_right _ (chronological (v.next large) u child read))
  · rw [dif_neg large] at seen ⊢
    have eq := List.mem_singleton.mp seen
    subst u
    simpa only [RoundedConeExecution.registers,returnReads,dif_neg large,List.append_nil] using read
termination_by v.f.d
decreasing_by exact (ShortCone.step v.f _ v.pool v.b).smaller

/-- The chosen quotient is evaluated again in the downward coordinate change.
The return divides a coefficient of the *computed child* by the parent modulus. -/
def Exchange {p : ℕ} (v : State p) (large : 1<v.f.d) (W : ℕ) : Prop :=
  let s := ShortCone.step v.f large v.pool v.b
  let child := v.next large
  let out := descend child.f child.b child.nn child.pool
  Division (v.b s.i) (s.W s.i:ℚ) W ∧ ∀ i, Division (out.rayCoords i s.i) (v.f.d:ℚ) W

private theorem exchange {p : ℕ} (v : State p) (large : 1<v.f.d) {W : ℕ}
    (small : ∀ z∈registers v,numdenWidth z≤W) : Exchange v large W := by
  let s := ShortCone.step v.f large v.pool v.b
  have entry (z : ℚ) (read : z∈entryReads v) := small z (List.mem_append_left _ read)
  have base (z : ℚ) (read : z∈RoundedConeExecution.baseReads v) := entry z (by
    simp only [entryReads,dif_pos large,List.mem_append]; tauto)
  have denom : numdenWidth (v.f.d:ℚ)≤W := base _ (by simp [RoundedConeExecution.baseReads])
  have target : numdenWidth (v.b s.i)≤W := base _ (by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨s.i,List.mem_finRange _,rfl⟩)
  have weight : numdenWidth (s.W s.i:ℚ)≤W := entry _ (by
    have mem : (s.W s.i:ℚ) ∈ (List.finRange p).map (fun j => (s.W j:ℚ)) :=
      List.mem_map.mpr ⟨s.i,List.mem_finRange _,rfl⟩
    simp only [entryReads,dif_pos large,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr mem))))
  refine ⟨division _ _ target weight,?_⟩
  intro i
  apply division _ _ _ denom
  apply small
  apply List.mem_append_right
  simp only [returnReads,dif_pos large]
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,List.mem_flatMap.mpr ⟨s.i,List.mem_finRange _,?_⟩⟩
  exact List.mem_cons_self

theorem exchanges : ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m)
    (c t : Fin G.nE→ℕ), (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
    ∀ even : InnerEuler G t, let start := root (RoundedFallbackExecution.prepared hn hm t even).setup.value
    ∀ v∈frames start, ∀ large : 1<v.f.d, Exchange v large (C*(input G c)^k) := by
  obtain ⟨C,k,bound⟩ := RoundedFallbackExecution.original
  refine ⟨C,k,?_⟩
  intro n m hn hm G c t mode even start v seen large
  exact exchange v large fun z read => (bound hn hm G c t mode even).reads z (chronological start v seen read)

open Threshold ThresholdExecution
open private Threshold.minimum Threshold.minimum_spec from Multiflow.Complexity.Pricing.DoubleCliqueThresholdSearch
open private ThresholdExecution.replay_value from Multiflow.Complexity.Pricing.DoubleCliqueThresholdExecution

private theorem tested_bounds {p : RatPoint n m} {t : ℚ} {W : ℕ} (h : Tested p t W) :
    ∀ z∈(round p t).2, LeTest t z W := fun z seen => leTest t z h.2.2.1 (h.2.2.2 z seen)

/-- All threshold rounding comparisons which execute at a vertex, in the
candidate sweep and in the last materialization of the winning labels. -/
theorem scalar_tests {p : SparseWitness.Prices G} {hn : 0<n} {hm : 0<m} {c : Fin G.nE→ℕ}
    {W : ℕ} (run : Run p hn hm c W) :
    let P := fun v : Fin G.nV => (p.points hn hm)[v]
    let r := replay (edgeScore G P c) (candidates P)
    (∀ e∈r.2, ∀ v, ∀ z∈(round (P v) e.threshold).2, LeTest e.threshold z W) ∧
    ∀ v, ∀ z∈(round (P v) r.1.θ).2, LeTest r.1.θ z W := by
  exact ⟨fun e seen v => tested_bounds ((run.2.2.2.2.1 e seen).2.1 v),
    fun v => tested_bounds (run.2.2.2.2.2 v).2⟩

/-- Exactly which value of `evaluations` the threshold loop reads before its
increment. The seed has no incumbent; all later counters occur in order. -/
theorem counter_order (f : ℚ→ℕ) (qs : List ℚ) :
    (replay f qs).2.map (fun e => e.before.map ScoredThreshold.evaluations) =
      none :: (List.range qs.length).map (fun i => some (i+1)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have last : (replay f qs).1.evaluations=qs.length+1 := by
      rw [ThresholdExecution.replay_value]; exact (Threshold.minimum_spec f qs).2.2.2
    simp [replay,ih,last,List.range_succ]

/-- Both the incoming and the incremented counter fit the physical candidate
count, independently of the capacities or duplicate/tied thresholds. -/
theorem scalar_counters (P : Fin G.nV → RatPoint n m) (c : Fin G.nE→ℕ) :
    let f := edgeScore G P c
    let qs := candidates P
    ∀ e∈(replay f qs).2, ∀ b, e.before=some b →
      b.evaluations.size≤(2*G.nV+1).size ∧ (b.evaluations+1).size≤(2*G.nV+1).size := by
  intro f qs e seen b prior
  have recd : e.before.map ScoredThreshold.evaluations ∈ (replay f qs).2.map
      (fun v => v.before.map ScoredThreshold.evaluations) := List.mem_map.mpr ⟨e,seen,rfl⟩
  rw [counter_order,prior] at recd
  change some b.evaluations ∈ none :: (List.range qs.length).map (fun i => some (i+1)) at recd
  simp only [List.mem_cons,Option.some_ne_none,false_or,List.mem_map,List.mem_range,Option.some.injEq] at recd
  obtain ⟨k,hk,eq⟩ := recd
  have cap := candidates_length P
  change k<(candidates P).length at hk
  exact ⟨Nat.size_le_size (by omega),Nat.size_le_size (by omega)⟩

open Multiflow.AlgorithmArithmeticSparse OptimizedPricing SparseNewton RecursiveRoundedPriceBits
open Island Island.EdgePriceQuery GeneratorRootBits RecursiveInputRegisters RoundedMixed.FrameVisits
open private RoundedFallbackExecution.simple from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFallbackExecution

/-- The main phase starts with the reciprocal of the integer `ratio`; step
selection uses the same reciprocal in its hot budget. -/
def Schedule (G : Network n m) (d : Fin G.nE→ℕ) (b : ℕ) : Prop :=
  let B : ℚ := ratio d
  Division 1 B b ∧ Division (4*(((rows G).length:ℚ)+1)) (1/B) b

private theorem setup_reads (d : Fin G.nE→ℕ) {b : ℕ} (h : ScalarSetupExecution.Registers G d b) :
    Schedule G d b ∧ (2*G.nV+1).size≤b := by
  have room (z : ℚ) (mem : z∈RecursiveScalarInput.scheduleScalars G d) := h.schedule z mem
  have geom : 3*G.nV≤dim G := (Nat.mul_le_mul_right _ (by unfold SparseNewton.k; omega : 3≤SparseNewton.k n m)).trans (Nat.le_add_left ..)
  refine ⟨⟨division _ _ (room _ (by simp [RecursiveScalarInput.scheduleScalars]))
    (room _ (by simp [RecursiveScalarInput.scheduleScalars,ratio])),
    division _ _ (room _ (by simp [RecursiveScalarInput.scheduleScalars]))
    (room _ (by simp [RecursiveScalarInput.scheduleScalars,ratio]))⟩,?_⟩
  by_cases empty : G.nV=0
  · simpa [empty] using h.targetBudget 1 (by simp [ScalarSetupExecution.budgetRegisters])
  · exact (Nat.size_le_size (show 2*G.nV+1≤dim G by omega)).trans
      (h.targetBudget _ (by simp [ScalarSetupExecution.budgetRegisters]))

/-- Check the decoder of the same rounded report that produces the label
and bill. Both comparison temporaries and evaluation-counter increments fit
within `W` on every rejected or winning breakpoint. -/
def Scalar (hn : 0<n) (hm : 0<m) (d : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  let x := (Barrier.RoundedWork.pricePoint G (cp G d) (ratio d)).value
  (∃ s, 2*s≤W ∧ Schedule G d s) ∧
  ∃ ok : ∀ r∈rows G, 0≤slack r x,
    let p := SparseValue.readPrices x ok
    let P := fun v : Fin G.nV => (p.points hn hm)[v]
    let run := replay (edgeScore G P d) (candidates P)
    let out := (RoundedScalar.report hn hm d).value
    out.1=p.witness hn hm d ∧ out.2=run.1.cost ∧
    (∃ b, 2*b≤W ∧ (∀ e∈run.2, ∀ v, ∀ z∈(round (P v) e.threshold).2, LeTest e.threshold z b) ∧
      ∀ v, ∀ z∈(round (P v) run.1.θ).2, LeTest run.1.θ z b) ∧
    ∀ e∈run.2, ∀ a, e.before=some a → a.evaluations.size≤W ∧ (a.evaluations+1).size≤W

private theorem scalar {hn : 0<n} {hm : 0<m} {d : Fin G.nE→ℕ} {b s W : ℕ}
    (bh : 2*b≤W) (sh : 2*s≤W) (read : Report hn hm d b) (setup : ScalarSetupExecution.Endpoint G d s) :
    Scalar hn hm d W := by
  obtain ⟨u,us,regs⟩ := setup.setup
  obtain ⟨sched,count⟩ := setup_reads d regs
  obtain ⟨ok,label,bill,run⟩ := read
  obtain ⟨tests,winner⟩ := scalar_tests run
  refine ⟨⟨u,by omega,sched⟩,ok,label,bill,⟨b,bh,tests,winner⟩,?_⟩
  intro e seen a old
  obtain ⟨before,after⟩ := scalar_counters _ d e seen a old
  exact ⟨before.trans (by omega),after.trans (by omega)⟩

theorem scalar_of_registers {hn : 0<n} {hm : 0<m} {d : Fin G.nE→ℕ} {b s W : ℕ}
    (bh : 2*b≤W) (sh : 2*s≤W) (read : ScalarReadRegisters.Registers hn hm d b)
    (setup : ScalarSetupExecution.Endpoint G d s) : Scalar hn hm d W :=
  scalar bh sh (ThresholdExecution.of_registers read) setup

theorem twoPole_scalar {r : ℕ} [NeZero r] {H : Network 2 r} {d : Fin H.nE→ℕ} {b : ℕ}
    (h : RoundedTwoPoleUnit.Registers H d b) :
    Scalar (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) d (2*b) := by
  obtain ⟨v,vb,read⟩ := h.label
  exact scalar_of_registers (Nat.mul_le_mul_left _ vb) le_rfl read h.setup

open GeneratorChannels

/-- The normalized two-pole entry sends its actual seed and attempted
pairings to the integral unit backend. -/
def PoleUnits : {n m : ℕ} → (G : Network n m) → (Fin G.nE→ℕ) → ℕ → Prop
  | 2,r,H,_,W => ∀ [inst : NeZero r] {l : Fin H.nE→ℝ} (g : GeneratorCore.Piece H l) (adm : Admissible H l)
      (q : SelectorPriceVisits.Query 2 r), q∈RoundedTwoPoleUnit.queries (FourGraph H g (unitRows g))
        (FourCap H g (unitRows g)) (piece_four_spec g adm).1 →
      Scalar (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) q.2 W
  | _,_,_,_,_ => True

private theorem pole_width : ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (c : Fin G.nE→ℕ),
    PoleUnits G c (2*(C*(input G c)^k)) := by
  obtain ⟨C,k,all⟩ := RoundedTwoPoleUnit.generator_registers
  refine ⟨C,k,?_⟩
  intro n m G c
  match n,G,c with
  | 0,_,_ | 1,_,_ | _+3,_,_ => trivial
  | 2,H,d =>
    intro inst l g adm q seen
    letI : NeZero m := inst
    exact twoPole_scalar (all H d g adm q seen)

/-- All calls of the original support encoder and fallback cone of one
capacity mode. The doubled entry uses the undoubled input's bit budget. -/
structure Mode (hn : 0<n) (hm : 0<m) (d : Fin G.nE→ℕ) (W : ℕ) : Prop where
  pivot : ∃ b, 2*b≤W ∧ ∀ (i : ℕ) (a : Search (colCount G)), (physicalCalls hn hm d)[i]?=some a →
    ∀ w, a.direction=some w → Ratios (CompactPivotExecution.pivot a.point w).2 b
  scan : ∃ b, 2*b≤W ∧ ∀ even : InnerEuler G d,
    let S := (RoundedFallbackExecution.prepared hn hm d even).setup.value
    ∀ {f r P}, Visit S f r P → ∀ large : 1<f.d, ∀ op∈(frameScan f r P large).events, ConeInstruction b op
  exchange : ∃ b, 2*b≤W ∧ ∀ even : InnerEuler G d,
    ∀ v∈frames (root (RoundedFallbackExecution.prepared hn hm d even).setup.value),
      ∀ large : 1<v.f.d, Exchange v large b
  opening : ∀ a∈RoundedOracleVisits.measuredSites hn hm d, Scalar hn hm (ProjectionQueryBits.queryAt d a.rays) W

def Used (hn : 0<n) (hm : 0<m) (d : Fin G.nE→ℕ) (r : RootCall) : Prop :=
  r∈generalCalls hn hm G d ∨ ∃ even : InnerEuler G d,
    r∈finishCalls hn hm G d even (RoundedOriginalSolver.certificate hn hm d)

/-- Read the opening price on both public entries and every scalar callback
in a reached recursive frame. `frameQueries` follows the individually
metered callbacks, including unsuccessful choices and repeated queries. -/
structure Checks (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop where
  units : ∃ u≤W, PoleUnits G c u
  modes : ∀ d, (d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) → Mode hn hm d W
  recursive : ∀ (centers : MixedSharp.Classification) (r : RootCall), Used hn hm c r →
    (∃ ha hb, Scalar ha hb r.capacity W) ∧
    ∀ {f} (p : Invocation r (GeneratorChannels.inputSize r.graph) (f+1)),
      Reached (@centers) (initial r) p → ∀ q∈frameQueries (centers:=@centers) p,
        ∃ ha hb, Scalar ha hb q.capacity W

/-- Retain witnesses already obtained at a smaller polynomial budget. -/
def AtInput (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (W : ℕ) :=
  ∃ u≤W, Checks hn hm G c u

theorem AtInput.mono {hn : 0<n} {hm : 0<m} {c : Fin G.nE→ℕ} {W U : ℕ}
    (x : AtInput hn hm G c W) (fit : W≤U) : AtInput hn hm G c U := by
  obtain ⟨u,small,checks⟩ := x
  exact ⟨u,small.trans fit,checks⟩

set_option maxHeartbeats 1000000 in
theorem original : ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
    AtInput hn hm G c (C*(input G c)^k) := by
  obtain ⟨A,i,piv⟩ := compact
  obtain ⟨B,j,exch⟩ := exchanges
  obtain ⟨D,l,read⟩ := ThresholdExecution.original
  obtain ⟨E,h,rec⟩ := ThresholdExecution.recursive
  obtain ⟨F,g,setups⟩ := ScalarSetupExecution.original
  obtain ⟨Q,v,paired⟩ := pole_width
  let C := A+B+D+E+F+Q+8
  let K := i+j+l+h+g+v+3
  refine ⟨2*C,K,?_⟩
  intro n m hn hm G c
  let S := input G c
  let W := 2*C*S^K
  have pos : 0<S := by unfold S input; omega
  have room (a k : ℕ) (ac : a≤C) (kl : k≤K) : 2*(a*S^k)≤W := by
    unfold W
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ac) (Nat.pow_le_pow_right pos kl)
  have ra := room A i (by dsimp [C]; omega) (by dsimp [K]; omega)
  have rb := room B j (by dsimp [C]; omega) (by dsimp [K]; omega)
  have rd := room D l (by dsimp [C]; omega) (by dsimp [K]; omega)
  have re := room E h (by dsimp [C]; omega) (by dsimp [K]; omega)
  have rf := room F g (by dsimp [C]; omega) (by dsimp [K]; omega)
  have rq := room Q v (by dsimp [C]; omega) (by dsimp [K]; omega)
  have rg := room 8 3 (by dsimp [C]; omega) (by dsimp [K]; omega)
  have scanRoom := (Nat.mul_le_mul_left 2 (RoundedFallbackExecution.simple G c).1).trans rg
  refine ⟨W,le_rfl,?_⟩
  constructor
  · exact ⟨_,rq,paired G c⟩
  · intro d mode
    refine ⟨⟨_,ra,piv hn hm G c d mode⟩,⟨_,scanRoom,cone hn hm G c d mode⟩,
      ⟨_,rb,exch hn hm G c d mode⟩,?_⟩
    intro a seen
    rw [RoundedOracleVisits.sites_eq] at seen
    have start := (setups hn hm G c).1 d mode a seen
    apply scalar rd rf _ start
    rcases mode with eq|eq <;> subst d
    · exact (read hn hm G c).1 a seen
    · exact (read hn hm G c).2 a seen
  · intro centers r used
    have visit {frame : RootCall} (path : FrameHistory r frame) {a b : ℕ} {H : Network a b} {d}
        (probe : RootProbe frame H d) : ∃ ha hb, Scalar ha hb d W := by
      obtain ⟨ha,hb,price⟩ := original_price hn hm G c r used path probe
      exact ⟨ha,hb,scalar re rf (rec G c H ha hb d price probe.capacity) ((setups hn hm G c).2 r used path probe)⟩
    exact ⟨visit .root .opening,fun {_} p _ q _ => visit p.history q.valid⟩

end Multiflow.DoubleClique.PricePrimitiveExecution
