import Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
import Multiflow.Complexity.Pricing.DoubleCliqueScalarReadRegisters

/-! A recursive price query returns both a label and its integer bill. The
same polynomial in the original graph and capacities bounds the fractions
inside the Newton solve and the arithmetic used to read that pair. -/
namespace Multiflow.DoubleClique.RecursiveScalarInput

open GeneratorRootBits RecursiveInputRegisters OptimizedPricing OptimizedPricing.RecursivePriceScope
open AlgorithmArithmeticSparse AlgorithmArithmeticCG SparseNewton
open private size_bounds from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

private def seedWidth {n m : ℕ} (G : Network n m) := 3+((rows G).length+1)*22+2

/-- The physical seed is computed by preparing the rows at the all-fours
point and accumulating a right-hand side with zero objective. -/
def seedValues {n m : ℕ} (G : Network n m) (r : Constraint (dim G))
    (u t : ℕ) (j : Fin (dim G)) : List ℚ :=
  let x := start G
  let rs := (prepare x (rows G)).value
  let s := (minus (gather x r.terms 0).value r.rhs).value
  let w := (quotient 1 s).value
  let y := (Newton.rhs (rs.take u) (Vector.replicate (dim G) 0)).value
  [0,(gather x (r.terms.take t) 0).value,s,w,y[j.val],(scatter w (r.terms.take t) y).value[j.val]]

structure SeedRegisters {n m : ℕ} (G : Network n m) (W : ℕ) : Prop where
  stored : ∀ j : Fin (dim G), let v := (Barrier.seed G).value[j.val]
    v.num.natAbs.size≤W ∧ v.den.size≤W
  prefixes : ∀ (r : Constraint (dim G)), r ∈ rows G → ∀ u t j,
    ∀ v ∈ seedValues G r u t j, v.num.natAbs.size≤W ∧ v.den.size≤W

private theorem seed_bound {n m W : ℕ} (G : Network n m) (width : seedWidth G+1≤W) :
    SeedRegisters G W := by
  let zero := Vector.replicate (dim G) (0:ℚ)
  have hx (j : Fin (dim G)) : Fits 3 (start G)[j.val] := by norm_num [SparseNewton.start,Fits]
  have hz (j : Fin (dim G)) : Fits 3 zero[j.val] := by norm_num [zero,Fits]
  have bits {a : ℚ} (h : Fits (seedWidth G) a) : a.num.natAbs.size≤W ∧ a.den.size≤W := by
    have num : a.num.natAbs≤2^(seedWidth G) := by exact_mod_cast ((Int.natCast_natAbs _).le.trans h.1)
    exact ⟨(Nat.size_le_size num).trans ((Nat.size_pow (n:=seedWidth G)).le.trans width),
      (Nat.size_le_size h.2).trans ((Nat.size_pow (n:=seedWidth G)).le.trans width)⟩
  have z0 : Fits (seedWidth G) (0:ℚ) := by simpa [Fits] using (Nat.one_le_two_pow (n:=seedWidth G))
  constructor
  · intro j
    apply bits
    cases eq : rows G with
    | nil =>
      simpa [Barrier.seed, Work.bind,eq,prepare,Newton.rhs_value] using z0
    | cons r rs =>
      have hr : r ∈ rows G := by simp only [eq,List.mem_cons_self]
      let ps := (prepare (start G) (rows G)).value
      have h := (prepare_rhs_intermediate_fits G (start G) zero 3 hx hz r hr ps.length 0 j).2.2.2.2.1
      change Fits (seedWidth G) ((Newton.rhs (ps.take ps.length) zero).value[j.val]) at h
      simpa only [List.take_length] using h
  · intro r hr u t j v mem
    obtain ⟨_,a,b,c,d,e⟩ := prepare_rhs_intermediate_fits G (start G) zero 3 hx hz r hr u t j
    simp only [seedValues,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h <;> subst v
    exacts [bits z0,bits a,bits b,bits c,bits d,bits e]

theorem seed_in_space {n m S W : ℕ} {G : Network n m} (space : physical G≤S)
    (width : 4*stateBits S+32≤W) : SeedRegisters G W := by
  have row := (size_bounds G).2.2.trans (Nat.mul_le_mul_left 4 (lift_le space))
  have mass : 22*lifted S≤stateBits S := calc
    _ ≤ 400000*lifted S := by omega
    _ ≤ 400000*lifted S*(1+lifted S)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    _ = stateBits S := rfl
  apply seed_bound
  unfold seedWidth
  omega

theorem original_seed_lengths {n m : ℕ} (G : Network n m) (c : Fin G.nE→ℕ) :
    SeedRegisters G (500*(InputPolynomial.input G c)^2) := by
  let S := InputPolynomial.input G c
  have room : physical G≤S := by unfold S InputPolynomial.input physical; omega
  have pos : 1≤S := by unfold S InputPolynomial.input; omega
  have large : 1≤S^2 := one_le_pow₀ pos
  have wide : physical G+4≤5*S := by omega
  have lift : lifted (physical G)≤5*S^2 := by
    exact (Nat.mul_le_mul wide room).trans_eq (by ring)
  have row := (size_bounds G).2.2.trans (Nat.mul_le_mul_left 4 ((lift_le (le_refl (physical G))).trans lift))
  apply seed_bound
  change 3+((rows G).length+1)*22+2+1≤500*S^2
  omega

theorem original_query_with_seed :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      let W := C*(InputPolynomial.input G c)^k
      ∀ (root : RootCall),
        (root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
          root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
        ∀ {frame : RootCall}, FrameHistory root frame →
          ∀ {a b : ℕ} {H : Network a b} {d}, RootProbe frame H d →
            (∀ v : ℚ, NewtonRead H d v → v.num.natAbs.size≤W ∧ v.den.size≤W) ∧
            SeedRegisters H W ∧ ∃ ha hb, ScalarReadRegisters.Registers (G:=H) ha hb d W := by
  obtain ⟨C,k,reads⟩ := original_read_lengths
  obtain ⟨A,j,budget⟩ := InputPolynomial.full_polynomial
  refine ⟨C+4*A+32,k+j,?_⟩
  intro n m hn hm G c
  dsimp only
  intro root actual frame history a b H d query
  let S := InputPolynomial.input G c
  let N := rootSize G
  let W := (C+4*A+32)*S^(k+j)
  have pos : 0<S := by unfold S InputPolynomial.input; omega
  have power : 0<S^(k+j) := pow_pos pos _
  have first : C*S^k≤W := Nat.mul_le_mul (by omega : C≤C+4*A+32)
    (Nat.pow_le_pow_right pos (Nat.le_add_right ..))
  have price : PolynomialWidths.priceWidth N≤A*S^j :=
    (le_max_right ..).trans (budget G c 0 0 (Nat.zero_le _) (Nat.zero_le _))
  have state : stateBits (leafSpace N)≤PolynomialWidths.priceWidth N :=
    le_trans (by unfold inputBits; omega : stateBits (leafSpace N) ≤ inputBits (leafSpace N)) <|
      le_trans (by unfold prepareBits; omega : inputBits (leafSpace N)≤prepareBits (leafSpace N))
        (PolynomialWidths.price_covers N).2.1
  have grown := (state.trans price).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right pos (Nat.le_add_left j k)))
  have room : 4*stateBits (leafSpace N)+32≤W := calc
    _ ≤ 4*(A*S^(k+j))+32*S^(k+j) := Nat.add_le_add (Nat.mul_le_mul_left _ grown)
      (Nat.le_mul_of_pos_right _ power)
    _ = (4*A+32)*S^(k+j) := by ring
    _ ≤ W := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨ha,hb,p⟩ := original_price hn hm G c root actual history query
  constructor
  · intro v observation
    obtain ⟨num,den⟩ := reads hn hm G c root actual history query observation
    exact ⟨num.trans first,den.trans first⟩
  · exact ⟨seed_in_space p.space room,ha,hb,ScalarReadRegisters.of_price p query.capacity room⟩

theorem original_query_lengths :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      let W := C*(InputPolynomial.input G c)^k
      ∀ (root : RootCall),
        (root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
          root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
        ∀ {frame : RootCall}, FrameHistory root frame →
          ∀ {a b : ℕ} {H : Network a b} {d}, RootProbe frame H d →
            (∀ v : ℚ, NewtonRead H d v → v.num.natAbs.size≤W ∧ v.den.size≤W) ∧
            ∃ ha hb, ScalarReadRegisters.Registers (G:=H) ha hb d W := by
  obtain ⟨C,k,all⟩ := original_query_with_seed
  refine ⟨C,k,?_⟩
  intro n m hn hm G c
  dsimp only
  intro root actual frame history a b H d query
  obtain ⟨newton,_,readout⟩ := all hn hm G c root actual history query
  exact ⟨newton,readout⟩

open SparseNewton.Barrier SparseNewton.Barrier.RoundedSchedule SparseNewton.Barrier.RoundedWork
open OptimizedPricing.RecursiveRoundedPriceBits
open private RecursiveRoundedPriceBits.admissible from Multiflow.Complexity.Registers.DoubleCliqueRecursiveRoundedPriceBits
open private BoundedQuery.objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
open private RoundedPriceCertificate.objective_height from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
open private Barrier.RoundedWork.original_parameters Barrier.RoundedWork.original_mesh_parameters
  from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedMeshCost
open private Barrier.RoundedWork.start_centered from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPricingWork

variable {n m : ℕ} {G : Network n m}

/-- Scalars constructed before the iteration and while selecting the two
iteration counts. The growing phase divides by the initial reciprocal. -/
def scheduleScalars (G : Network n m) (c : Fin G.nE→ℕ) : List ℚ :=
  let R := (rows G).length
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let d := Newton.Schedule.block R
  [0,1,2,4,(R:ℚ),(B:ℚ),1/(B:ℚ),(d:ℚ),Newton.Schedule.rate R,
    Newton.Schedule.change .grow R,Newton.Schedule.change .decay R,
    Newton.Schedule.factor .grow R,Newton.Schedule.factor .decay R,
    (coolingRatio G:ℚ),(R:ℚ)+1,4*((R:ℚ)+1),4*((R:ℚ)+1)/(1/(B:ℚ))]

/-- The objective vector stored after a prefix of the measured cooling or
growth loop. -/
def phaseObjective (G : Network n m) (c : Fin G.nE→ℕ) (ph : Newton.Schedule.Phase) (i : ℕ) :=
  let R := (rows G).length
  match ph with
  | .decay => ((RoundedWork.run G (Newton.Schedule.factor .decay R) (start G,(seed G).value) i).value).2
  | .grow =>
    let B := ratio c
    let p := cp G c
    ((RoundedWork.run G (Newton.Schedule.factor .grow R)
      ((RoundedWork.startTarget G p B).value,Newton.scale (1/(B:ℚ)) p) i).value).2

private def rounds (G : Network n m) (c : Fin G.nE→ℕ) : Newton.Schedule.Phase → ℕ
  | .decay => coolingSteps G
  | .grow => pricingSteps G (ratio c)

structure ScheduleRegisters (G : Network n m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop where
  scalar : ∀ v ∈ scheduleScalars G c, InputPolynomial.numdenWidth v ≤ W
  capacity : ∀ e, InputPolynomial.numdenWidth (c e : ℚ) ≤ W ∧
    InputPolynomial.numdenWidth (2*(c e : ℚ)) ≤ W
  target : ∀ j : Fin (dim G), InputPolynomial.numdenWidth (cp G c)[j.val] ≤ W ∧
    InputPolynomial.numdenWidth (Newton.scale (1/(ratio c:ℚ)) (cp G c))[j.val] ≤ W
  phase : ∀ ph i, i < rounds G c ph → ∀ j : Fin (dim G),
    let old := phaseObjective G c ph i
    InputPolynomial.numdenWidth old[j.val] ≤ W ∧
      InputPolynomial.numdenWidth (Newton.scale (Newton.Schedule.factor ph (rows G).length) old)[j.val] ≤ W

private theorem length_of_fits {v : ℚ} {L : ℕ} (h : Fits L v) : InputPolynomial.numdenWidth v ≤ L+1 := by
  have num : v.num.natAbs≤2^L := by exact_mod_cast ((Int.natCast_natAbs _).le.trans h.1)
  exact max_le ((Nat.size_le_size num).trans (Nat.size_pow.le)) ((Nat.size_le_size h.2).trans (Nat.size_pow.le))

private theorem cast_fits (z : ℕ) {W : ℕ} (bound : z.size≤W) : Fits W (z:ℚ) := by
  constructor
  · simpa only [Rat.num_natCast,abs_of_nonneg (Int.natCast_nonneg z)] using
      (show (z:ℤ)≤2^W by exact_mod_cast (Nat.size_le.mp bound).le)
  · simpa only [Rat.den_natCast] using (Nat.one_le_two_pow (n:=W))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem legal_schedule (c : Fin G.nE→ℕ)
    (legal : ∀ e, c e≤RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G)) {W : ℕ}
    (width : 4*graphBits G+16≤W) : ScheduleRegisters G c W := by
  let R := (rows G).length
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let L := (2*BoundedQuery.upper c).size+1
  let D := QueryBudget.graphSize G
  let T := 1+Nat.clog 2 D
  let h := graphBits G
  let block := Newton.Schedule.block R
  let P := callPositionBits G B L
  have Dpos : 1≤D := (size_bounds G).1
  have Tpos : 1≤T := by unfold T; omega
  have T2 : T≤T^2 := Nat.le_self_pow (by decide) T
  have budget := BoundedQuery.objective_budget c _ (BoundedQuery.le_upper c)
  have height := RoundedPriceCertificate.objective_height c
  obtain ⟨_,_,nB,nObj,_,nBlock⟩ := Barrier.RoundedWork.original_parameters G (BoundedQuery.upper c)
    (BoundedQuery.upper_le c _ legal)
  have Wp : P≤h := (Nat.le_add_left ..).trans (Barrier.RoundedWork.original_mesh_parameters G c legal).1
  have scale : 42*T≤h := calc
    _ ≤ (400000*D)*T^2 := Nat.mul_le_mul (by omega) T2
    _ = h := rfl
  have qR : R.size≤h := by
    have size : R.size≤R := Nat.size_le.mpr Nat.lt_two_pow_self
    have rr := (size_bounds G).2.2
    change R≤4*D at rr
    apply size.trans (rr.trans _)
    apply (show 4*D≤400000*D by omega).trans
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)
  change B.size≤42*T at nB
  change L≤18*T at nObj
  change (block+1).size≤11*T at nBlock
  have nR := cast_fits R qR
  have nb := cast_fits B (nB.trans scale)
  have nd : Fits h (block:ℚ) := cast_fits _ ((Nat.size_le_size (Nat.le_succ _)).trans (nBlock.trans (by omega)))
  have inv : Fits h (1/(B:ℚ)) := by simpa only [one_div] using nb.inverse
  have rate : Fits h (Newton.Schedule.rate R) := by simpa only [Newton.Schedule.rate,one_div] using nd.inverse
  have z0 : Fits 3 (0:ℚ) := by norm_num [Fits]
  have z1 : Fits 3 (1:ℚ) := by norm_num [Fits]
  have z2 : Fits 3 (2:ℚ) := by norm_num [Fits]
  have z4 : Fits 3 (4:ℚ) := by norm_num [Fits]
  have blockpos : 0<(block+1).size := Nat.size_pos.mpr (by omega)
  have cool_le : (coolingRatio G).size ≤ phaseStepBound G B := by
    unfold phaseStepBound
    change _ ≤ block * _
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Newton.Schedule.block_pos R))
    omega
  have prep : phaseStepBound G B ≤ P := by
    have le := Nat.le_mul_of_pos_right (phaseStepBound G B) blockpos
    change _≤geometryBits G+phaseStepBound G B*(block+1).size+seedBits G+B.size+L+7
    omega
  have cold := cast_fits (coolingRatio G) (cool_le.trans (prep.trans Wp))
  have term := nR.addends z1
  have four := Fits.product z4 term
  have final := Fits.quotient four inv
  have widen {K : ℕ} {v : ℚ} (val : Fits K v) (room : K+1≤W) : InputPolynomial.numdenWidth v≤W :=
    (length_of_fits val).trans room
  change 4*h+16≤W at width
  have incoming : L≤h := nObj.trans (by omega)
  have states := pricePoint_all_objective_bits G (cp G c) B L budget height
  have point (ph : Newton.Schedule.Phase) (i : ℕ) (hi : i≤rounds G c ph) (j : Fin (dim G)) :
      InputPolynomial.numdenWidth (phaseObjective G c ph i)[j.val] ≤ P := by
    cases ph with
    | decay =>
      dsimp only [phaseObjective]
      rw [RoundedWork.run_value G .decay _ (Barrier.RoundedWork.start_centered G)]
      exact (states.1 i hi j).trans (le_refl _)
    | grow =>
      dsimp only [phaseObjective]
      rw [RoundedWork.startTarget_value G _ _ budget,RoundedWork.run_value G .grow _
        (initialize_centered G _ _ budget)]
      exact states.2 i hi j
  constructor
  · intro v mem
    simp only [scheduleScalars,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst v
    exacts [widen z0 (by omega),widen z1 (by omega),widen z2 (by omega),widen z4 (by omega),
      widen nR (by omega),widen nb (by omega),widen inv (by omega),widen nd (by omega),
      widen rate (by omega),widen rate (by omega),widen rate.opposite (by omega),
      widen (z1.addends rate) (by omega),widen (z1.addends rate.opposite) (by omega),
      widen cold (by omega),widen term (by omega),widen four (by omega),widen final (by omega)]
  · intro e
    have le : c e≤2*BoundedQuery.upper c := (BoundedQuery.le_upper c e).trans (by omega)
    have bound : (c e).size≤h := (Nat.size_le_size le).trans (by unfold L at incoming; omega)
    have f := cast_fits (c e) bound
    exact ⟨widen f (by omega),widen (Fits.product z2 f) (by omega)⟩
  · intro j
    exact ⟨(height j).trans (incoming.trans (by omega)), (point .grow 0 (Nat.zero_le _) j).trans (Wp.trans (by omega))⟩
  · intro ph i hi j
    have old := point ph i (Nat.le_of_lt hi) j
    have next := point ph (i+1) hi j
    cases ph <;> exact ⟨old.trans (Wp.trans (by omega)),next.trans (Wp.trans (by omega))⟩

private theorem root_space (G : Network n m) : physical G ≤ leafSpace (rootSize G) := by
  let I := GeneratorChannels.inputSize G
  have lo : physical G≤I := by unfold I physical GeneratorChannels.inputSize; omega
  have dim : I≤GeneratorChannels.childDimension G := calc
    _ ≤ 3332*I := by omega
    _ ≤ 3332*I*(I.log2+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have r : physical G≤beforeSquare (rootSize G) := by
    unfold beforeSquare rootSize; omega
  unfold leafSpace; omega

/-- On the original graph take each objective actually queried by either
capacity branch. Below each unit root take the query on the selected graph,
even when the terminal arities changed. -/
theorem original_schedule_parameters :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      let W := C*(InputPolynomial.input G c)^k
      (∀ t : Fin G.nE→ℕ, (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
        ∀ v∈ProjectionSearchBits.sites hn hm t, ScheduleRegisters G (ProjectionQueryBits.queryAt t v.rays) W) ∧
      ∀ root : RootCall, (root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
          root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
        ∀ {frame}, FrameHistory root frame → ∀ {a b : ℕ} {H : Network a b} {d},
          RootProbe frame H d → ScheduleRegisters H d W := by
  obtain ⟨A,j,poly⟩ := InputPolynomial.full_polynomial
  refine ⟨4*A+16,j,?_⟩
  intro n m hn hm G c
  dsimp only
  let S := leafSpace (rootSize G)
  have budget := poly G c 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have st : stateBits S ≤ prepareBits S := by unfold prepareBits inputBits; omega
  have raw : stateBits S ≤ A*(InputPolynomial.input G c)^j :=
    st.trans ((PolynomialWidths.price_covers _).2.1.trans ((le_max_right ..).trans budget))
  have one : 1≤(InputPolynomial.input G c)^j := one_le_pow₀ (by unfold InputPolynomial.input;omega)
  have fit {a b : ℕ} {H : Network a b} (space : physical H≤S) :
      4*graphBits H+16 ≤ (4*A+16)*(InputPolynomial.input G c)^j := by
    have small := (state_le space).trans raw
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  constructor
  · intro t _ v _
    exact legal_schedule _ (ProjectionQueryBits.queryAt_legal t v.rays v.dimension) (fit (root_space G))
  · intro root actual frame history a b H d query
    obtain ⟨ha,hb,price⟩ := original_price hn hm G c root actual history query
    exact legal_schedule d (RecursiveRoundedPriceBits.admissible d query.capacity) (fit price.space)

end Multiflow.DoubleClique.RecursiveScalarInput
