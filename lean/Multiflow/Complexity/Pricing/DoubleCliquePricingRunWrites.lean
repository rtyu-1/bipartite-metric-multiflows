import Multiflow.Complexity.Pricing.DoubleCliqueDirectionWrites

/-! The charged rational operations of one two-phase rounded price solve,
including the auxiliary seed and the change of objective. The two reciprocal
and scaling operations at the phase boundary are recorded separately, just
as in the measured program. Integer precision selection has its own account. -/
namespace Multiflow.DoubleClique.PricingRunWrites

open Multiflow.AlgorithmArithmeticSparse
open OptimizedPricing SparseNewton Barrier RecursiveRoundedPriceBits
open RoundedSchedule (coolingSteps pricingSteps)
open GeneratorRootBits RecursiveInputRegisters
open private BoundedQuery.objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
open private RoundedWork.start_centered from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPricingWork
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {n m : ℕ} {G : Network n m}

private def coordinates (x : Vec d) : List ℚ := (List.finRange d).map (fun i => x[i.val])

private def loopWrites (G : Network n m) (r : ℚ) (s : Newton.Schedule.State (dim G)) : ℕ → List ℚ
  | 0 => []
  | i+1 =>
    let atStep := (RoundedWork.run G r s i).value
    let q := Newton.scale r atStep.2
    loopWrites G r s i ++ (coordinates q ++ DirectionWrites.updateEvents G atStep.1 q)

private theorem loop_length (G : Network n m) (r : ℚ) (s : Newton.Schedule.State (dim G)) (j : ℕ) :
    (loopWrites G r s j).length = (RoundedWork.run G r s j).ops := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change _ = (RoundedWork.run G r s j).ops +
      (dim G + (RoundedWork.update G _ _).ops)
    simp only [loopWrites, List.length_append, ih, coordinates, List.length_map,
      List.length_finRange, DirectionWrites.update_length]

private abbrev auxStart (G : Network n m) := (start G, (seed G).value)
private abbrev target (G : Network n m) (b : Fin G.nE → ℕ) :=
  Newton.scale (1 / (ratio b : ℚ)) (cp G b)
private abbrev mainStart (G : Network n m) (b : Fin G.nE → ℕ) :=
  ((RoundedWork.startTarget G (cp G b) (ratio b)).value, target G b)
private abbrev factor (G : Network n m) (ph : Newton.Schedule.Phase) :=
  Newton.Schedule.factor ph (rows G).length

/-- Each list entry is an arithmetic result or the operand tested by one
charged comparison of the rounded pricing endpoint. -/
def events (G : Network n m) (b : Fin G.nE → ℕ) : List ℚ :=
  let scaled := (1 / (ratio b : ℚ)) :: coordinates (target G b)
  DirectionWrites.seedEvents G ++ loopWrites G (factor G .decay) (auxStart G) (coolingSteps G) ++
    scaled ++ DirectionWrites.updateEvents G (RoundedWork.cold G).value.1 (target G b) ++ scaled ++
    loopWrites G (factor G .grow) (mainStart G b) (pricingSteps G (ratio b))

theorem events_length (G : Network n m) (b : Fin G.nE → ℕ) :
    (events G b).length = (RoundedWork.pricePoint G (cp G b) (ratio b)).ops := by
  simp only [events, List.length_append, List.length_cons, coordinates, List.length_map,
    List.length_finRange, DirectionWrites.seed_length, DirectionWrites.update_length, loop_length]
  change _ = ((seed G).ops + (RoundedWork.run G (factor G .decay) (auxStart G) _).ops +
    (1 + dim G + (RoundedWork.update G (RoundedWork.cold G).value.1 (target G b)).ops)) +
    (1 + dim G + (RoundedWork.run G (factor G .grow) (mainStart G b) _).ops)
  omega

private theorem coords_all (P : ℚ → Prop) (v : Vec d) (hv : ∀ j : Fin d, P v[j.val]) :
    ∀ z ∈ coordinates v, P z := by
  intro z h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact hv j

private theorem loop_all (P : ℚ → Prop) (G : Network n m) (r : ℚ)
    (s : Newton.Schedule.State (dim G)) (k : ℕ)
    (one : ∀ i < k, let step := (RoundedWork.run G r s i).value
      let q := Newton.scale r step.2
      (∀ j : Fin (dim G), P q[j.val]) ∧ ∀ z ∈ DirectionWrites.updateEvents G step.1 q, P z) :
    ∀ z ∈ loopWrites G r s k, P z := by
  induction k with
  | zero => simp [loopWrites]
  | succ k ih =>
    intro z mem
    rcases List.mem_append.mp mem with earlier|last
    · exact ih (fun i hi => one i (by omega)) z earlier
    obtain ⟨coord,vals⟩ := one k (by omega)
    exact (List.mem_append.mp last).elim (coords_all P _ coord z) (vals z)

private theorem all_events (P : ℚ → Prop) (G : Network n m) (b : Fin G.nE → ℕ)
    (seeded : ∀ z ∈ DirectionWrites.seedEvents G, P z) (inv : P (1 / (ratio b : ℚ)))
    (onStep : ∀ {x q}, RecursiveRoundedPriceBits.NewtonCall G b x q →
      (∀ j : Fin (dim G), P q[j.val]) ∧ ∀ z ∈ DirectionWrites.updateEvents G x q, P z) :
    ∀ z ∈ events G b, P z := by
  have budget := BoundedQuery.objective_budget b _ (BoundedQuery.le_upper b)
  have switched : RecursiveRoundedPriceBits.NewtonCall G b (RoundedWork.cold G).value.1 (target G b) := by
    rw [RoundedWork.cold_value]
    exact .transition
  obtain ⟨coord,update⟩ := onStep switched
  have scaled : ∀ z ∈ (1 / (ratio b : ℚ)) :: coordinates (target G b), P z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|rest
    · exact inv
    · exact coords_all P _ coord z rest
  have cool := loop_all P G (factor G .decay) (auxStart G) (coolingSteps G) (by
    intro i hi
    dsimp only
    rw [RoundedWork.run_value G .decay _ (RoundedWork.start_centered G)]
    exact onStep (.cooling i hi))
  have hot := loop_all P G (factor G .grow) (mainStart G b) (pricingSteps G (ratio b)) (by
    intro i hi
    dsimp only
    unfold mainStart
    rw [RoundedWork.startTarget_value G _ _ budget,
      RoundedWork.run_value G .grow _ (RoundedSchedule.initialize_centered G _ _ budget)]
    exact onStep (.growing i hi))
  intro z hz
  simp only [events, List.mem_append] at hz
  rcases hz with (((((h|h)|h)|h)|h)|h)
  exacts [seeded z h,cool z h,scaled z h,update z h,scaled z h,hot z h]

private theorem projection_call {b : Fin G.nE → ℕ} {x q}
    (h : RecursiveRoundedPriceBits.NewtonCall G b x q) : ProjectionQueryBits.NewtonCall b x q := by
  cases h with
  | cooling i hi => exact .cooling i hi
  | transition => exact .change
  | growing i hi => exact .pricing i hi

private theorem reciprocal {b : Fin G.nE → ℕ} {w : ℕ}
    (regs : RecursiveScalarInput.ScheduleRegisters G b w) :
    InputPolynomial.numdenWidth (1 / (ratio b : ℚ)) ≤ w :=
  regs.scalar _ (by simp [RecursiveScalarInput.scheduleScalars,ratio])

/-- All entries of an opening query use the bound from the original input.
The extra bit accommodates a numerator or denominator equal to 2^W. -/
theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d) :
    ∀ z ∈ events G (ProjectionQueryBits.queryAt d a.rays), InputPolynomial.numdenWidth z ≤ W+1 := by
  obtain ⟨s,hs,seeded⟩ := stages.seed
  obtain ⟨b,hb,schedules⟩ := stages.schedule
  obtain ⟨w,hw,rounds⟩ := stages.outer
  apply all_events
  · intro z hz
    exact (DirectionWrites.seed_bits seeded z hz).trans (by omega)
  · exact (reciprocal (schedules.1 d mode a ha)).trans (by omega)
  · intro x q call
    have pc := projection_call call
    refine ⟨fun j => (fits_length (((rounds d mode a ha).query.newton pc).objective j)).trans (by omega),?_⟩
    intro z hz
    exact fits_length (DirectionWrites.update_outer stages d mode a ha pc z hz)

/-- The same account holds in each priced subgraph of a reached recursive
frame, using the width chosen on the original graph before recursion. -/
theorem recursive {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (root : RootCall)
    (initial : root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory root frame) {a b : ℕ}
    {H : Network a b} {d : Fin H.nE → ℕ} (probe : RootProbe frame H d) :
    ∀ z ∈ events H d, InputPolynomial.numdenWidth z ≤ W := by
  obtain ⟨w,hw,all⟩ := stages.recursion
  obtain ⟨s,hs,schedules⟩ := stages.schedule
  obtain ⟨reads,seeded,_⟩ := all root initial history probe
  apply all_events
  · intro z hz
    exact (DirectionWrites.seed_bits seeded z hz).trans hw
  · exact (reciprocal (schedules.2 root initial history probe)).trans hs
  · intro x q call
    refine ⟨?_,fun z hz => DirectionWrites.update_recursive stages root initial history probe call z hz⟩
    intro j
    obtain ⟨num,den⟩ := reads _ (NewtonRead.objective call j rfl)
    exact (max_le num den).trans hw

/-- A bound on the actual charged trace for one endpoint. -/
def Endpoint (G : Network n m) (d : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  (events G d).length = (RoundedWork.pricePoint G (cp G d) (ratio d)).ops ∧
    ∀ z ∈ events G d, InputPolynomial.numdenWidth z ≤ W

/-- Choose the polynomial before the graph is split or its capacities are
doubled. Each listed endpoint has an exact operation count and the same
bound on every rational in that trace. -/
theorem original :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      let W := A * (InputPolynomial.input G c)^k
      (∀ d : Fin G.nE → ℕ, (d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) →
        ∀ a ∈ ProjectionSearchBits.sites hn hm d, Endpoint G (ProjectionQueryBits.queryAt d a.rays) W) ∧
      ∀ (root : RootCall),
        (root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
          root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
        ∀ {frame : RootCall}, FrameHistory root frame → ∀ {a b : ℕ} {H : Network a b} {d},
          RootProbe frame H d → Endpoint H d W := by
  obtain ⟨A,k,stages⟩ := RoundedRunBounds.original
  refine ⟨A+1,k,?_⟩
  intro n m hn hm G c
  let S := InputPolynomial.input G c
  have pos : 0<S := by dsimp [S, InputPolynomial.input]; omega
  have room : A*S^k+1 ≤ (A+1)*S^k := by
    rw [Nat.add_mul,Nat.one_mul]
    have := pow_pos pos k
    omega
  have st := stages hn hm G c
  constructor
  · intro d mode a ha
    exact ⟨events_length _ _, fun z hz => (outer st d mode a ha z hz).trans room⟩
  · intro root initial frame history a b H d probe
    exact ⟨events_length _ _, fun z hz =>
      (recursive st root initial history probe z hz).trans ((Nat.le_succ _).trans room)⟩

end Multiflow.DoubleClique.PricingRunWrites
