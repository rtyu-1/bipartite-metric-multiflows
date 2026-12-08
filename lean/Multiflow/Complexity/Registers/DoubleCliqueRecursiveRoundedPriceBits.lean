import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedRoot
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedMeshCost
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedNewtonTrace
import Multiflow.Optimization.Pricing.DoubleCliqueBatchPriceQuery
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeStep

/-! All rounded prices used by the recursive unit generator, on the actual
graph passed to each individual call. The cold and growth trajectories,
including the transition Newton solve, are bounded uniformly even when
their objectives were constructed by a batch or single-edge probe. -/

namespace Multiflow.DoubleClique.OptimizedPricing.RecursiveRoundedPriceBits

open Multiflow.AlgorithmArithmeticSparse
open SparseNewton SparseNewton.Barrier SparseNewton.Barrier.RoundedSchedule
open Island Island.EdgePriceQuery
open private objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
open private objective_height from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
open private original_mesh_parameters from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedMeshCost

variable {n m : ℕ} {G : Network n m}

/-- Uniform encoding budget for stored coordinates of the two phase states. -/
def graphBits (G : Network n m) :=
  let D := QueryBudget.graphSize G
  400000*D*(1+Nat.clog 2 D)^2

private theorem cg_mono {x q : Vec (dim G)} {u w : ℕ} (uw : u≤w) (h : CGTraceAt G x q u) :
    CGTraceAt G x q w := by
  intro j hj
  dsimp only
  intro live
  have t := h j hj live
  have bound : Multiflow.AlgorithmArithmeticCG.TraceBits.traceBits (dim G) (dim G)
      (systemBits (rows G).length u) ≤ Multiflow.AlgorithmArithmeticCG.TraceBits.traceBits
      (dim G) (dim G) (systemBits (rows G).length w) := by
    unfold Multiflow.AlgorithmArithmeticCG.TraceBits.traceBits Multiflow.AlgorithmArithmeticCG.TraceBits.reserve
      Multiflow.AlgorithmArithmeticCG.TraceBits.denominatorBits Multiflow.AlgorithmArithmeticCG.TraceBits.productBits
      Multiflow.AlgorithmArithmeticCG.TraceBits.searchBits Multiflow.AlgorithmArithmeticCG.TraceBits.increment
      Multiflow.AlgorithmArithmeticCG.TraceBits.normBits Multiflow.AlgorithmArithmeticCG.TraceBits.residualBits
      Multiflow.AlgorithmArithmeticCG.TraceBits.solutionBits systemBits
    gcongr
  exact ⟨fun i => (t.matvec i).widen bound,⟨fun i => (t.inner.product i).widen bound,
    fun xs hx => (t.inner.partialSum xs hx).widen bound⟩,⟨fun i => (t.norm.product i).widen bound,
    fun xs hx => (t.norm.partialSum xs hx).widen bound⟩,t.alpha.widen bound,t.beta.widen bound,
    fun i => (t.scaledSearch i).widen bound,fun i => (t.scaledImage i).widen bound,
    fun i => (t.recurrentTerm i).widen bound,fun i => (t.updatedX i).widen bound,
    fun i => (t.updatedR i).widen bound,fun i => (t.updatedP i).widen bound⟩

abbrev cp (G : Network n m) (c : Fin G.nE → ℕ) := SparseValue.objectiveVector G c
abbrev ratio (c : Fin G.nE → ℕ) := BoundedQuery.ratio G (BoundedQuery.upper c)

private def coldAt (G : Network n m) (j : ℕ) :=
  run G (Newton.Schedule.factor .decay (rows G).length) (start G,(seed G).value) j

private def hotAt (G : Network n m) (c : Fin G.nE → ℕ) (j : ℕ) :=
  let B := ratio c
  run G (Newton.Schedule.factor .grow (rows G).length)
    (startTarget G (cp G c) B,Newton.scale (1/(B:ℚ)) (cp G c)) j

/-- The result belongs to the measured report that the recursion invokes.
Both retained vectors and every active CG recurrence have an explicit bound
depending only on the local graph. The scalar output is an integer bill. -/
structure ReportTrace (G : Network n m) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Prop where
  endpoint : (RoundedWork.pricePoint G (cp G c) (ratio c)).value = pricePoint G (cp G c) (ratio c)
  label : (RoundedScalar.report hn hm c).value.1 = (RoundedPriceCertificate.solve hn hm c).label
  scalar : (RoundedScalar.report hn hm c).value.2 ≤ G.nE*((4*G.nE+1)*4)
  coldState : ∀ j ≤ coolingSteps G, ∀ i : Fin (dim G),
    Schedule.coordinateBits (coldAt G j).1[i.val] ≤ graphBits G ∧
    Schedule.coordinateBits (coldAt G j).2[i.val] ≤ graphBits G
  hotState : ∀ j ≤ pricingSteps G (ratio c), ∀ i : Fin (dim G),
    Schedule.coordinateBits (hotAt G c j).1[i.val] ≤ graphBits G ∧
    Schedule.coordinateBits (hotAt G c j).2[i.val] ≤ graphBits G
  coldCG : ∀ j, j+1 ≤ coolingSteps G → CGTraceAt G (coldAt G j).1
    (Newton.scale (Newton.Schedule.factor .decay (rows G).length) (coldAt G j).2)
    ((dim G).size+graphBits G)
  switchCG : CGTraceAt G (cold G).1 (hotAt G c 0).2 ((dim G).size+graphBits G)
  hotCG : ∀ j, j+1 ≤ pricingSteps G (ratio c) → CGTraceAt G (hotAt G c j).1
    (Newton.scale (Newton.Schedule.factor .grow (rows G).length) (hotAt G c j).2)
    ((dim G).size+graphBits G)

private theorem admissible (c : Fin G.nE → ℕ) (hc : ∀ i, c i ≤ 4*G.nE+1) :
    ∀ i, c i ≤ RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G) := by
  intro i
  apply (hc i).trans
  unfold RawPriceLoop.limit RawPriceProgress.penalty
  have h : G.nE+1 ≤ RawPriceProgress.radius G.nE (OriginalQueryBudget.rowBudget G) := by
    unfold RawPriceProgress.radius
    omega
  nlinarith only [h,Nat.zero_le (G.nE^2*(RawPriceProgress.radius G.nE (OriginalQueryBudget.rowBudget G)+1))]

theorem small_query (G : Network n m) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (hc : ∀ i, c i ≤ 4*G.nE+1) : ReportTrace G hn hm c := by
  let B := ratio c
  let p := cp G c
  let L := (2*BoundedQuery.upper c).size+1
  let W := callPositionBits G B L
  have h := objective_budget c _ (BoundedQuery.le_upper c)
  have hp := objective_height c
  have w := (original_mesh_parameters G c (admissible c hc)).1
  change geometryBits G+W ≤ graphBits G at w
  have uw : W ≤ graphBits G := (Nat.le_add_left _ _).trans w
  have hw := Nat.add_le_add_left uw (dim G).size
  have cx := pricePoint_all_position_bits G p B L h hp
  have cq := pricePoint_all_objective_bits G p B L h hp
  obtain ⟨coldTr,switchTr,hotTr⟩ := pricePoint_all_cg_traces G p B L h hp
  refine ⟨RoundedWork.pricePoint_value G p B h,?_,?_,
    fun j hj i => ⟨(cx.1 j hj i).trans uw,(cq.1 j hj i).trans uw⟩,
    fun j hj i => ⟨(cx.2 j hj i).trans uw,(cq.2 j hj i).trans uw⟩,
    fun j hj => cg_mono hw (coldTr j hj),cg_mono hw switchTr, fun j hj => cg_mono hw (hotTr j hj)⟩
  · unfold RoundedScalar.report RoundedPriceCertificate.solve
    dsimp only
    simp only [RoundedWork.pricePoint_value _ _ _ h]
  · let f := (RoundedScalar.report hn hm c).value.1
    change (∑ i, c i * edgeLength f i) ≤ _
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Nat.mul_le_mul (hc i) (edgeLength_le_four f i))

theorem unit_query (G : Network n m) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (unit : ∀ i, c i ≤ 1) : ReportTrace G hn hm c :=
  small_query G hn hm c (fun i => (unit i).trans (by omega))

theorem edge_query (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ i, c i ≤ 1)
    (e : Fin G.nE) : ReportTrace G hn hm (EdgePriceQuery.probe c e) := by
  apply small_query
  intro i
  have v := unit i
  have existsEdge := e.isLt
  unfold EdgePriceQuery.probe
  split <;> omega

theorem batch_query (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ i, c i ≤ 1)
    (U : Finset (Fin G.nE)) : ReportTrace G hn hm (BatchPriceQuery.probe c U) := by
  apply small_query
  intro i
  have card : U.card ≤ G.nE := by simpa only [Fintype.card_fin] using U.card_le_univ
  have ht := Nat.mul_le_mul (show BatchPriceQuery.scale U ≤ 4*G.nE+1 by unfold BatchPriceQuery.scale; omega) (unit i)
  simp only [Nat.mul_one] at ht
  unfold BatchPriceQuery.probe
  split <;> omega

theorem corner_query (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ i,c i≤1)
    (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool) :
    ReportTrace (tagNetwork e red blue) hn hm (cornerCapacity c e r) := by
  apply unit_query
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [cornerCapacity,Fin.addCases_left]
    split <;> first | exact unit _ | decide
  · simp only [cornerCapacity,Fin.addCases_right]
    cases r <;> fin_cases i <;> decide

/-- One anchor is the additional valued edge used in the frozen site probe.
This includes anchors at endpoints of the road graphs produced recursively. -/
theorem anchor_query (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ i,c i≤1)
    (a : AnchorQuery.Anchor G) :
    ReportTrace (AnchorQuery.network G [a]) hn hm (AnchorQuery.capacity c [a]) := by
  apply small_query
  intro e
  refine Fin.addCases (fun i => ?_) (fun i => ?_) e
  · have u := unit i
    simp [AnchorQuery.capacity,AnchorQuery.network] at *
    omega
  · change Fin 1 at i
    fin_cases i
    simp [AnchorQuery.capacity,AnchorQuery.network,AnchorQuery.place]

theorem bank_query (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ i,c i≤1)
    (e : Fin G.nE) (side : Fin G.nV → Bool) (g : Bool) (gate : Fin G.nV) (t : Terminal n m) :
    ReportTrace (GateQuery.contract G gate t) hn hm (BridgeRouting.bankCapacity (G:=G) c e side g) := by
  apply unit_query
  intro i
  unfold BridgeRouting.bankCapacity
  split <;> first | exact unit _ | decide


open Multiflow.AlgorithmArithmeticCG (Fits)
open private fits_of_bits from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedNewtonTrace
open private start_centered from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPricingWork

/-- The vector pair handed to one Newton solve. The switch has its own
constructor since it takes its position from the cold state and its
objective from the initial state of the growth phase. -/
inductive NewtonCall (G : Network n m) (c : Fin G.nE → ℕ) : Vec (dim G) → Vec (dim G) → Prop where
  | cooling (j : ℕ) (hj : j+1 ≤ coolingSteps G) :
    NewtonCall G c (coldAt G j).1 (Newton.scale (Newton.Schedule.factor .decay (rows G).length) (coldAt G j).2)
  | transition : NewtonCall G c (cold G).1 (hotAt G c 0).2
  | growing (j : ℕ) (hj : j+1 ≤ pricingSteps G (ratio c)) :
    NewtonCall G c (hotAt G c j).1 (Newton.scale (Newton.Schedule.factor .grow (rows G).length) (hotAt G c j).2)

private theorem kernel_inputs (G : Network n m) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (report : ReportTrace G hn hm c) {x q : Vec (dim G)} (call : NewtonCall G c x q) :
    let L := (dim G).size+graphBits G
    interior G x ∧ dim G ≤ 2^L ∧ (∀ j : Fin (dim G), Fits L x[j.val]) ∧ (∀ j : Fin (dim G), Fits L q[j.val]) := by
  let L := (dim G).size+graphBits G
  have dimle : dim G ≤ 2^L := (Nat.lt_size_self _).le.trans
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right ..))
  have coord {v : ℚ} (h : Schedule.coordinateBits v ≤ graphBits G) : Fits L v := by
    apply fits_of_bits
    · exact (le_max_left ..).trans (h.trans (Nat.le_add_left ..))
    · exact (le_max_right ..).trans (h.trans (Nat.le_add_left ..))
  cases call with
  | cooling j hj => exact ⟨(run_centered G .decay _ (start_centered G) j).1,dimle,
      fun i => coord (report.coldState j (by omega) i).1,fun i => coord (report.coldState (j+1) hj i).2⟩
  | transition => exact ⟨(cold_spec G).1.1,dimle,fun i => coord (report.coldState _ le_rfl i).1,
      fun i => coord (report.hotState 0 (Nat.zero_le _) i).2⟩
  | growing j hj =>
    have c0 := initialize_centered G (cp G c) (ratio c) (objective_budget c _ (BoundedQuery.le_upper c))
    exact ⟨(run_centered G .grow _ c0 j).1,dimle,fun i => coord (report.hotState j (by omega) i).1,
      fun i => coord (report.hotState (j+1) hj i).2⟩

/-- Both gathers and both scatters inside physical Newton: preparation of
the RHS and execution of the matrix-free Hessian product for each search
direction. Arbitrary row and term prefixes include every intermediate sum. -/
theorem sparse_registers (G : Network n m) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (report : ReportTrace G hn hm c) {x q : Vec (dim G)} (call : NewtonCall G c x q)
    (k : ℕ) (hk : k ≤ dim G) (r : Constraint (dim G)) (hr : r ∈ rows G) (u t : ℕ) (j : Fin (dim G)) :
    let H := (dim G).size+graphBits G
    let rs := (prepare x (rows G)).value
    let s := (minus (gather x r.terms 0).value r.rhs).value
    let inv := (quotient 1 s).value
    let y := (Newton.rhs (rs.take u) q).value
    let T := H+((rows G).length+1)*(3*(H+1)+10)+2
    let op := Newton.realize (cgRows G x)
    let b := (Newton.rhs (cgRows G x) q).value
    let v := (Multiflow.AlgorithmArithmeticCG.TraceBits.run op b k).p
    let K := Multiflow.AlgorithmArithmeticCG.TraceBits.searchBits (dim G) (dim G) (systemBits (rows G).length H)
    let sq := (times (slack r x) (slack r x)).value
    let w := (quotient (gather v r.terms 0).value sq).value
    let v' := (Newton.realize (rs.take u) v).value
    let V := ((rows G).length+1)*(4+3*(K+1)+2*(3*(H+1)+6))+1
    (Fits T (-q[j.val]) ∧ Fits T (gather x (r.terms.take t) 0).value ∧ Fits T s ∧ Fits T inv ∧
      Fits T y[j.val] ∧ Fits T (scatter inv (r.terms.take t) y).value[j.val]) ∧
    Multiflow.AlgorithmArithmeticCG.TraceBits.DotTrace b b
      ((3*systemBits (rows G).length H+1)*(dim G+1)) ∧
    (Fits V (gather v (r.terms.take t) 0).value ∧ Fits V sq ∧ Fits V w ∧ Fits V v'[j.val] ∧
      Fits V (scatter w (r.terms.take t) v').value[j.val]) := by
  obtain ⟨inside, dimle, hx, hq⟩ := kernel_inputs G hn hm c report call
  exact ⟨prepare_rhs_intermediate_fits G x q _ hx hq r hr u t j,
    pricing_cg_initial_dot G x q _ dimle hx hq,
    pricing_cg_hessian_bits G x q _ k inside dimle hx hq hk r hr u t j⟩

end Multiflow.DoubleClique.OptimizedPricing.RecursiveRoundedPriceBits
