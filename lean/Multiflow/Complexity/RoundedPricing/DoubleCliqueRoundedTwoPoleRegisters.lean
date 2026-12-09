import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPoleUnit
import Multiflow.Complexity.Pricing.DoubleCliqueScalarSetupExecution

/-! Trace the seed and candidate reports of each integral two-pole unit
piece to the size of the graph on which its sparse cone was prepared. -/
namespace Multiflow.DoubleClique.RoundedTwoPoleUnit
open Island Island.RoundedMidpointLeaf OptimizedPricing SparseNewton Barrier
open RecursiveInputRegisters RecursivePriceScope RecursiveRoundedPriceBits GeneratorRootBits GeneratorChannels
open InputPolynomial (numdenWidth)
open private even from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPoleUnit
open private RecursiveInputRegisters.price_of_square RecursiveInputRegisters.registers from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
open private RecursiveScalarInput.legal_schedule from Multiflow.Complexity.Registers.DoubleCliqueRecursiveScalarInput
open private RecursiveRoundedPriceBits.admissible from Multiflow.Complexity.Registers.DoubleCliqueRecursiveRoundedPriceBits
open private PricingRunWrites.all_events PricingRunWrites.reciprocal from Multiflow.Complexity.Pricing.DoubleCliquePricingRunWrites
open private DirectionWrites.classify DirectionWrites.read_of_setup DirectionWrites.reset_at from Multiflow.Complexity.Pricing.DoubleCliqueDirectionWrites
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private ScalarSetupExecution.mesh_call from Multiflow.Complexity.Pricing.DoubleCliqueScalarSetupExecution
variable {r : ℕ} [NeZero r] {G : Network 2 r}

private theorem query_probe (G : Network 2 r) (c : Fin G.nE→ℕ) (four : UnitFour G c)
    (q : SelectorPriceVisits.Query 2 r) (seen : q∈queries G c four) :
    SquareProbe G c (even c four) q.1 q.2 := by
  rcases List.mem_cons.mp seen with eq|rest
  · subst q; exact .base
  · exact Visits.square_input G c (even c four) _ q rest

omit [NeZero r] in
private theorem probe_unit (G : Network 2 r) (c : Fin G.nE→ℕ) (four : UnitFour G c)
    {H : Network 2 r} {d : Fin H.nE→ℕ} (probe : SquareProbe G c (even c four) H d) :
    ∀ e,d e≤1 := by
  cases probe with
  | base => exact four.1
  | normalized => exact (BoundedReduction.child_normal (c:=c) (even c four)).1
  | candidate _ => exact fun _ => le_rfl
  | normalizedCandidate _ => exact fun _ => le_rfl

/-- The input graph and capacities are exactly those evaluated by the unit
seed or a pairing candidate, including rejected candidate reports. -/
theorem generator_queries {l : Fin G.nE→ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l)
    (q : SelectorPriceVisits.Query 2 r)
    (seen : q∈queries (FourGraph G g (unitRows g)) (FourCap G g (unitRows g)) (piece_four_spec g adm).1) :
    Price (leafSpace (rootSize G)) q.1 (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) q.2 ∧
      ∀ e,q.2 e≤1 := by
  let H := FourGraph G g (unitRows g)
  let d := FourCap G g (unitRows g)
  let four : UnitFour H d := (piece_four_spec g adm).1
  have inRoom := piece_child_dimension g adm
  change 2+H.nV+H.nE≤childDimension G at inRoom
  have space : physical H≤beforeSquare (rootSize G) := by unfold physical beforeSquare rootSize; omega
  have probe := query_probe H d four q seen
  exact ⟨RecursiveInputRegisters.price_of_square space _ four.1 probe,probe_unit H d four probe⟩

private theorem update_read {a b : ℕ} {H : Network a b} {d : Fin H.nE→ℕ} {x q}
    (call : NewtonCall H d x q) {v : ℚ} (seen : v∈DirectionWrites.updateEvents H x q) : NewtonRead H d v := by
  rcases List.mem_append.mp seen with algebra|reset
  · rcases List.mem_append.mp algebra with setup|cg
    · exact DirectionWrites.read_of_setup call (DirectionWrites.classify setup)
    · exact CGWrites.at_recursive_call call v cg
  · obtain ⟨j,hj⟩ := DirectionWrites.reset_at reset
    rcases hj with eq|⟨i,hi,hc⟩
    · exact .beforeReset call j eq
    · exact .bisection call j i hi.le (Or.inr (Or.inr hc))

/-- Rational operands and results in the native scalar report, its label
and objective readout, the integer setup and the dyadic mesh. -/
structure Registers (H : Network 2 r) (d : Fin H.nE→ℕ) (W : ℕ) : Prop where
  reads : ∀ {v : ℚ}, NewtonRead H d v → numdenWidth v≤W
  writes : PricingRunWrites.Endpoint H d W
  label : ∃ w≤W, ScalarReadRegisters.Registers (G:=H) (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) d w
  setup : ScalarSetupExecution.Endpoint H d W

theorem Registers.mono {H : Network 2 r} {d : Fin H.nE→ℕ} {U W : ℕ}
    (regs : Registers H d U) (room : U≤W) : Registers H d W := by
  obtain ⟨w,hw,labels⟩ := regs.label
  obtain ⟨s,hs,seed⟩ := regs.setup.setup
  obtain ⟨m,hm,mesh⟩ := regs.setup.mesh
  exact ⟨fun h => (regs.reads h).trans room,
    ⟨regs.writes.1,fun v hv => (regs.writes.2 v hv).trans room⟩,
    ⟨w,hw.trans room,labels⟩,⟨⟨s,hs.trans room,seed⟩,⟨m,hm.trans room,mesh⟩⟩⟩

set_option maxHeartbeats 1200000 in
theorem generator_registers :
    ∃ C k : ℕ, ∀ {r : ℕ} [NeZero r] (G : Network 2 r) (c : Fin G.nE→ℕ) {l : Fin G.nE→ℝ}
      (g : GeneratorCore.Piece G l) (adm : Admissible G l) (q : SelectorPriceVisits.Query 2 r),
      q∈queries (FourGraph G g (unitRows g)) (FourCap G g (unitRows g)) (piece_four_spec g adm).1 →
      Registers q.1 q.2 (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨A,k,poly⟩ := InputPolynomial.full_polynomial
  refine ⟨8*A+64,k,?_⟩
  intro r inst G c l g adm q seen
  let N := rootSize G
  let L := (InputPolynomial.input G c)^k
  let U := 4*(A*L)+32
  let W := (8*A+64)*L
  have pos : 1≤L := one_le_pow₀ (show 1≤InputPolynomial.input G c by unfold InputPolynomial.input; omega)
  have ww : 2*U≤W := by dsimp [U,W]; rw [Nat.add_mul]; nlinarith only [pos]
  have raw : PolynomialWidths.priceWidth N≤A*L :=
    (le_max_right ..).trans (poly G c 0 0 (Nat.zero_le _) (Nat.zero_le _))
  have st : stateBits (leafSpace N)≤A*L :=
    (show stateBits (leafSpace N)≤prepareBits (leafSpace N) by unfold prepareBits inputBits; omega).trans
      ((PolynomialWidths.price_covers _).2.1.trans raw)
  obtain ⟨price,unit⟩ := generator_queries g adm q seen
  change Price (leafSpace N) q.1 (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) q.2 at price
  change Registers q.1 q.2 W
  have cap (i) : q.2 i≤4*q.1.nE+1 := (unit i).trans (by omega)
  have width : 4*stateBits (leafSpace N)+32≤U := by dsimp [U]; omega
  have reg : RecursiveInputRegisters.Registers q.1 q.2 U :=
    RecursiveInputRegisters.registers price (by dsimp [U]; omega)
  have seed := RecursiveScalarInput.seed_in_space price.space width
  have sched : RecursiveScalarInput.ScheduleRegisters q.1 q.2 U :=
    RecursiveScalarInput.legal_schedule _ (RecursiveRoundedPriceBits.admissible _ cap)
      (by have := price.encoding.1; omega)
  have one : U+1≤W := by dsimp [U] at ww ⊢; omega
  have small : U≤W := (Nat.le_succ _).trans one
  have read {v : ℚ} (h : NewtonRead q.1 q.2 v) := (InputPolynomial.fits_length (reg.read h)).trans one
  refine ⟨fun h => read h,⟨PricingRunWrites.events_length ..,?_⟩,
    ⟨U,small,ScalarReadRegisters.of_price price cap width⟩,
    ⟨⟨2*U,ww,ScalarSetupExecution.of_registers _ sched le_rfl seed le_rfl⟩,⟨U,small,?_⟩⟩⟩
  · apply PricingRunWrites.all_events
    · exact fun v hv => (DirectionWrites.seed_bits seed v hv).trans small
    · exact (PricingRunWrites.reciprocal sched).trans small
    · intro x obj call
      exact ⟨fun j => read (.objective call j rfl),fun v hv => read (update_read call hv)⟩
  · intro obj occurrence
    obtain ⟨x,call⟩ := ScalarSetupExecution.mesh_call _ occurrence
    exact (reg.atCall call).mesh

/-- Mark a native call only when the stated width fails for its own input. -/
noncomputable def widthFee (W : ℕ) : SquareFee r := by
  classical
  exact fun H d => if Registers H d W then 0 else 1

/-- Every executed unit-price call is silent under its original-input bit
bound. Both the actual integral paths and the measured operation count agree. -/
theorem generator_quiet :
    ∃ C k : ℕ, ∀ {r : ℕ} [NeZero r] (G : Network 2 r) (c : Fin G.nE→ℕ) {l : Fin G.nE→ℝ}
      (g : GeneratorCore.Piece G l) (adm : Admissible G l),
      let H := FourGraph G g (unitRows g)
      let d := FourCap G g (unitRows g)
      let normal := (piece_four_spec g adm).1
      unit H d normal (widthFee (C*(InputPolynomial.input G c)^k))=unit H d normal := by
  obtain ⟨C,k,all⟩ := generator_registers
  refine ⟨C,k,?_⟩
  intro r inst G c l g adm
  let H := FourGraph G g (unitRows g)
  let d := FourCap G g (unitRows g)
  let normal := (piece_four_spec g adm).1
  let W := C*(InputPolynomial.input G c)^k
  let mark := widthFee (r:=r) W
  have fee : ((queries H d normal).map (fun q => mark q.1 q.2)).sum=0 := by
    apply List.sum_eq_zero_iff.mpr
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact if_pos (all G c g adm q hq)
  obtain ⟨val,ops⟩ := unit_fee H d normal mark
  rw [fee,Nat.add_zero] at ops
  change unit H d normal mark=unit H d normal
  exact (show ∀ {a b : AlgorithmArithmeticSparse.Work (ForkGridPhase.Answer H d 1)},
      a.value=b.value → a.ops=b.ops → a=b from fun {a b} x y => by
        cases a; cases b; congr) val ops

end Multiflow.DoubleClique.RoundedTwoPoleUnit
