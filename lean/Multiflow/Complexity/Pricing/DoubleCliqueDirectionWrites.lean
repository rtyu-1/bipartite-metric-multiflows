import Multiflow.Complexity.Pricing.DoubleCliqueCGWrites

/-! All field operations and comparisons in a pricing Newton direction,
from the first sparse slack to the last CG step. -/
namespace Multiflow.DoubleClique.DirectionWrites

open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticCG (Fits)
open OptimizedPricing OptimizedPricing.SparseNewton RecursiveInputRegisters GeneratorRootBits
open private Newton.negateAt Newton.gradientSum from Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticSparseDirection
open private SparseNewton.lower_mem from Multiflow.Optimization.Pricing.DoubleCliqueSparseNewton
open private ProductTrace.gather_length ProductTrace.scatter_length from Multiflow.Complexity.Pricing.DoubleCliqueSparseProductTrace

private def slackWrites (x : Vec d) (cs : List (Constraint d)) : List ℚ :=
  cs.flatMap fun r => ProductTrace.gatherWrites x r.terms 0 ++
    [(minus (gather x r.terms 0).value r.rhs).value]

private def gradWrites (rs : List (WeightedRow d)) (y : Vec d) : List ℚ :=
  match rs with
  | [] => []
  | r::tail =>
    let w := (quotient 1 r.slack).value
    w :: (ProductTrace.scatterWrites w r.terms y ++
      gradWrites tail (scatter w r.terms y).value)

private def rhsWrites (q : Vec d) (rs : List (WeightedRow d)) :=
  (List.finRange d).map (fun i => (minus 0 q[i.val]).value) ++
    gradWrites rs (Newton.negateAt q (List.finRange d) (Vector.replicate d 0)).value

private theorem slack_length (x : Vec d) (cs : List (Constraint d)) :
    (slackWrites x cs).length = (prepare x cs).ops := by
  rw [(prepare_spec x _).2]
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    change ((ProductTrace.gatherWrites x r.terms 0 ++ [_]) ++ slackWrites x cs).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, ProductTrace.gather_length,
      List.map_cons, List.sum_cons, ih]
    omega

private theorem grad_length (rs : List (WeightedRow d)) (y : Vec d) :
    (gradWrites rs y).length = entries rs + rs.length := by
  induction rs generalizing y with
  | nil => rfl
  | cons r rs ih =>
    simp only [gradWrites,List.length_cons,List.length_append,ProductTrace.scatter_length,ih]
    simp [entries]
    omega

private theorem rhs_length (q : Vec d) (rs : List (WeightedRow d)) :
    (rhsWrites q rs).length = (Newton.rhs rs q).ops := by
  simp only [rhsWrites,List.length_append,List.length_map,List.length_finRange,grad_length,Newton.rhs_ops]
  omega

private theorem grad_at {α : Type} {rows : List α} {f : α → WeightedRow d} {y : Vec d} {z : ℚ}
    (hz : z ∈ gradWrites (rows.map f) y) :
    ∃ (r : α) (u : ℕ), r ∈ rows ∧
      let w := (quotient 1 (f r).slack).value
      let acc := (Newton.gradientSum ((rows.take u).map f) y).value
      (z=w ∨ z ∈ ProductTrace.scatterWrites w (f r).terms acc) := by
  induction rows generalizing y with
  | nil => simp [gradWrites] at hz
  | cons r rs ih =>
    rcases List.mem_cons.mp hz with eq|more
    · exact ⟨r,0,List.mem_cons_self,Or.inl eq⟩
    rcases List.mem_append.mp more with head|tail
    · exact ⟨r,0,List.mem_cons_self,Or.inr head⟩
    obtain ⟨v,u,hv,read⟩ := ih tail
    exact ⟨v,u+1,.tail _ hv,read⟩

variable {n m : ℕ} {G : Network n m}

private def setup (G : Network n m) (x q : Vec (dim G)) :=
  slackWrites x (rows G) ++ rhsWrites q (cgRows G x)

def events (G : Network n m) (x q : Vec (dim G)) :=
  setup G x q ++ CGWrites.events G x q

theorem events_length (G : Network n m) (x q : Vec (dim G)) :
    (events G x q).length = (Barrier.direction G x q).ops := by
  simp only [events,setup,List.length_append,slack_length,rhs_length,CGWrites.events_length]
  simp only [Barrier.direction, Work.bind, (prepare_spec x _).1, cgRows]
  omega

private inductive SetupRead (G : Network n m) (x q : Vec (dim G)) : ℚ → Prop where
  | neg (j : Fin (dim G)) : SetupRead G x q (-q[j.val])
  | gather (r : Constraint (dim G)) (hr : r∈rows G) (t : ℕ) :
    SetupRead G x q (gather x (r.terms.take t) 0).value
  | slack (r : Constraint (dim G)) (hr : r∈rows G) :
    SetupRead G x q (minus (gather x r.terms 0).value r.rhs).value
  | inverse (r : Constraint (dim G)) (hr : r∈rows G) :
    SetupRead G x q (quotient 1 (slack r x)).value
  | scatter (r : Constraint (dim G)) (hr : r∈rows G) (u t : ℕ) (j : Fin (dim G)) :
    SetupRead G x q (scatter (quotient 1 (slack r x)).value (r.terms.take t)
      (Newton.rhs (((prepare x (rows G)).value).take u) q).value).value[j.val]

private theorem classify {x q : Vec (dim G)} {z : ℚ} (hz : z∈setup G x q) : SetupRead G x q z := by
  rcases List.mem_append.mp hz with pre|rhs
  · obtain ⟨r,hr,obs⟩ := List.mem_flatMap.mp pre
    rcases List.mem_append.mp obs with gs|ss
    · obtain ⟨t,eq⟩ := ProductTrace.gather_prefix gs
      exact eq ▸ .gather r hr t
    · exact (List.mem_singleton.mp ss) ▸ .slack r hr
  rcases List.mem_append.mp rhs with neg|grad
  · obtain ⟨j,_,eq⟩ := List.mem_map.mp neg
    simpa [←eq,minus] using SetupRead.neg (G:=G) (x:=x) (q:=q) j
  obtain ⟨r,u,hr,read⟩ := grad_at (f:=weighted x) (rows:=rows G) grad
  rcases read with eq|scatter
  · exact eq ▸ .inverse r hr
  · obtain ⟨t,j,eq⟩ := ProductTrace.scatter_prefix scatter
    rw [eq]
    have h := SetupRead.scatter (G:=G) (x:=x) (q:=q) r hr u t j
    rw [(prepare_spec x _).1, ←List.map_take] at h
    exact h

private theorem coord {r : Constraint (dim G)} (hr : r∈rows G) : Nonempty (Fin (dim G)) := by
  have pos : 0 < dim G := by
    by_contra! empty
    have hd : dim G = 0 := by omega
    have he : G.nE = 0 := by unfold dim at hd; omega
    have nonemptyRows := List.length_pos_of_mem hr
    simp [row_count,he,hd] at nonemptyRows
  exact ⟨⟨0,pos⟩⟩

private theorem read_iff_slack (x : Vec d) (r : Constraint d) :
    (minus (gather x r.terms 0).value r.rhs).value = slack r x := by
  simp [minus,slack,(gather_spec x r.terms 0).1]

private theorem fits_of_read {W : ℕ} {x q : Vec (dim G)}
    (regs : ProjectionInputBits.NewtonRegisters G x q W) {z : ℚ} (hz : SetupRead G x q z) :
    Fits W z := by
  cases hz with
  | neg j => exact (regs.objective j).opposite
  | gather r hr t =>
    obtain ⟨j⟩ := coord hr
    exact (regs.prepareRhs r hr 0 t j).2.1
  | slack r hr =>
    obtain ⟨j⟩ := coord hr
    exact (regs.prepareRhs r hr 0 0 j).2.2.1
  | inverse r hr =>
    obtain ⟨j⟩ := coord hr
    simpa only [read_iff_slack] using (regs.prepareRhs r hr 0 0 j).2.2.2.1
  | scatter r hr u t j =>
    simpa only [read_iff_slack] using (regs.prepareRhs r hr u t j).2.2.2.2.2

private theorem read_of_setup {c : Fin G.nE → ℕ} {x q : Vec (dim G)}
    (call : OptimizedPricing.RecursiveRoundedPriceBits.NewtonCall G c x q)
    {z : ℚ} (hz : SetupRead G x q z) : NewtonRead G c z := by
  cases hz with
  | neg j =>
    apply NewtonRead.sparse call 0 (Nat.zero_le _) (lower j) (SparseNewton.lower_mem G j) 0 0 j
    simp [sparseValues]
  | gather r hr t =>
    obtain ⟨j⟩ := coord hr
    apply NewtonRead.sparse call 0 (Nat.zero_le _) r hr 0 t j
    simp [sparseValues]
  | slack r hr =>
    obtain ⟨j⟩ := coord hr
    apply NewtonRead.sparse call 0 (Nat.zero_le _) r hr 0 0 j
    simp [sparseValues]
  | inverse r hr =>
    obtain ⟨j⟩ := coord hr
    apply NewtonRead.sparse call 0 (Nat.zero_le _) r hr 0 0 j
    simp [sparseValues,read_iff_slack]
  | scatter r hr u t j =>
    apply NewtonRead.sparse call 0 (Nat.zero_le _) r hr u t j
    simp [sparseValues,read_iff_slack]

theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a∈ProjectionSearchBits.sites hn hm d)
    {x q : Vec (dim G)} (call : ProjectionQueryBits.NewtonCall
      (ProjectionQueryBits.queryAt d a.rays) x q) : ∀ z∈events G x q, Fits W z := by
  obtain ⟨w,hw,h⟩ := stages.outer
  have regs := (h d mode a ha).query.newton call
  intro z seen
  rcases List.mem_append.mp seen with hs|hc
  · exact (fits_of_read regs (classify hs)).widen hw
  · exact (CGWrites.at_outer_call regs z hc).widen hw

theorem recursive {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (root : RootCall)
    (start : root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory root frame) {a b : ℕ}
    {H : Network a b} {d : Fin H.nE → ℕ} (probe : RootProbe frame H d)
    {x q : Vec (dim H)} (call : OptimizedPricing.RecursiveRoundedPriceBits.NewtonCall H d x q) :
    ∀ z∈events H x q, InputPolynomial.numdenWidth z ≤ W := by
  obtain ⟨w,hw,h⟩ := stages.recursion
  intro z hz
  have read : NewtonRead H d z := by
    rcases List.mem_append.mp hz with hs|hc
    · exact read_of_setup call (classify hs)
    · exact CGWrites.at_recursive_call call z hc
  obtain ⟨num,den⟩ := (h root start history probe).1 z read
  exact (max_le num den).trans hw

/-- A comparison contributes the coordinate tested against the midpoint.
The midpoint is the immediately preceding addition. -/
private def digits (y : ℚ) : ℕ → List ℚ
  | 0 => []
  | i+1 =>
    let cell := (BitRounding.Bisection.run y i).value
    digits y i ++ [cell.2/2,cell.1+cell.2/2,y]

private theorem digits_length (y : ℚ) (i : ℕ) : (digits y i).length = 3*i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [digits,ih]; omega

private theorem digit_at {y z : ℚ} {k : ℕ} (hit : z∈digits y k) :
    z=y ∨ ∃ i<k,
      let cell := (BitRounding.Bisection.run y i).value
      z=cell.2/2 ∨ z=cell.1+cell.2/2 := by
  induction k with
  | zero => simp [digits] at hit
  | succ k ih =>
    rcases List.mem_append.mp hit with before|now
    · rcases ih before with eq|⟨i,hi,h⟩
      · exact .inl eq
      · exact .inr ⟨i,by omega,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at now
      rcases now with h|h|h
      · exact .inr ⟨k,Nat.lt_succ_self _,.inl h⟩
      · exact .inr ⟨k,Nat.lt_succ_self _,.inr h⟩
      · exact .inl h

private def resets (G : Network n m) (x q : Vec (dim G)) :=
  let y := (Barrier.recenter G x q).value
  (List.finRange (dim G)).map (fun j => y[j.val]) ++
    (List.finRange (dim G)).flatMap (fun j => digits y[j.val] (Barrier.precisionUpper G q+3))

/-- One complete rounded Newton update, including the shifted coordinates,
every intermediate halving and midpoint, and every bisection comparison. -/
def updateEvents (G : Network n m) (x q : Vec (dim G)) :=
  events G x q ++ resets G x q

theorem update_length (G : Network n m) (x q : Vec (dim G)) :
    (updateEvents G x q).length = (Barrier.RoundedWork.update G x q).ops := by
  let y := (Barrier.recenter G x q).value
  let k := Barrier.precisionUpper G q+3
  have length (js : List (Fin (dim G))) :
      (js.flatMap (fun j => digits y[j.val] k)).length = js.length*(3*k) := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,digits_length,ih,List.length_cons,Nat.succ_mul]
      omega
  change _ = (Barrier.direction G x q).ops+dim G+(Barrier.RoundedWork.reset G q y).ops
  rw [Barrier.RoundedWork.reset_ops]
  simp only [updateEvents,resets,List.length_append,events_length,List.length_map,List.length_finRange]
  rw [length]
  simp [k,Nat.add_assoc]

private theorem reset_at {G : Network n m} {x q : Vec (dim G)} {z : ℚ}
    (hz : z∈resets G x q) :
    ∃ j : Fin (dim G), let y := (Barrier.recenter G x q).value[j.val]
      z=y ∨ ∃ i<Barrier.precisionUpper G q+3,
        let cell := (BitRounding.Bisection.run y i).value
        z=cell.2/2 ∨ z=cell.1+cell.2/2 := by
  rcases List.mem_append.mp hz with shift|ds
  · obtain ⟨j,_,eq⟩ := List.mem_map.mp shift
    exact ⟨j,Or.inl eq.symm⟩
  · obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp ds
    exact ⟨j,digit_at hit⟩

theorem update_outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a∈ProjectionSearchBits.sites hn hm d)
    {x q : Vec (dim G)} (call : ProjectionQueryBits.NewtonCall
      (ProjectionQueryBits.queryAt d a.rays) x q) : ∀ z∈updateEvents G x q, Fits W z := by
  intro z seen
  rcases List.mem_append.mp seen with algebra|reset
  · exact outer stages d mode a ha call z algebra
  obtain ⟨w,hw,h⟩ := stages.outer
  have regs := (h d mode a ha).query.newton call
  obtain ⟨j,hj⟩ := reset_at reset
  rcases hj with eq|⟨i,hi,hc⟩
  · exact eq ▸ (regs.shift j).widen hw
  obtain ⟨_,_,half,mid⟩ := regs.bisection j i hi.le
  rcases hc with eq|eq
  · exact eq ▸ half.widen hw
  · exact eq ▸ mid.widen hw

theorem update_recursive {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (root : RootCall)
    (start : root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory root frame) {a b : ℕ}
    {H : Network a b} {d : Fin H.nE → ℕ} (probe : RootProbe frame H d)
    {x q : Vec (dim H)} (call : OptimizedPricing.RecursiveRoundedPriceBits.NewtonCall H d x q) :
    ∀ z∈updateEvents H x q, InputPolynomial.numdenWidth z ≤ W := by
  intro z seen
  rcases List.mem_append.mp seen with algebra|reset
  · exact recursive stages root start history probe call z algebra
  obtain ⟨j,hj⟩ := reset_at reset
  have read : NewtonRead H d z := by
    rcases hj with eq|⟨i,hi,hc⟩
    · exact .beforeReset call j eq
    · exact .bisection call j i hi.le (Or.inr (Or.inr hc))
  obtain ⟨w,hw,h⟩ := stages.recursion
  obtain ⟨num,den⟩ := (h root start history probe).1 z read
  exact (max_le num den).trans hw

/-- Rationals written while forming the starting gradient, with the input
objective set to zero as in the production initialization. -/
def seedEvents (G : Network n m) := setup G (start G) (Vector.replicate (dim G) 0)

theorem seed_length (G : Network n m) : (seedEvents G).length = (Barrier.seed G).ops := by
  simp only [seedEvents,setup,List.length_append,slack_length,rhs_length,
    Barrier.seed,Work.bind,(prepare_spec (start G) _).1,cgRows]

theorem seed_bits {W : ℕ} (regs : RecursiveScalarInput.SeedRegisters G W) :
    ∀ z ∈ seedEvents G, InputPolynomial.numdenWidth z ≤ W := by
  intro z hz
  have note {v : ℚ} (r : Constraint (dim G)) (hr : r∈rows G) (u t : ℕ) (j : Fin (dim G))
      (read : v∈RecursiveScalarInput.seedValues G r u t j) :
      InputPolynomial.numdenWidth v ≤ W := by
    obtain ⟨num,den⟩ := regs.prefixes r hr u t j v read
    exact max_le num den
  cases classify hz with
  | neg j =>
    apply note (lower j) (SparseNewton.lower_mem G j) 0 0 j
    simp [RecursiveScalarInput.seedValues]
  | gather r hr t =>
    obtain ⟨j⟩ := coord hr
    apply note r hr 0 t j
    simp [RecursiveScalarInput.seedValues]
  | slack r hr =>
    obtain ⟨j⟩ := coord hr
    apply note r hr 0 0 j
    simp [RecursiveScalarInput.seedValues]
  | inverse r hr =>
    obtain ⟨j⟩ := coord hr
    apply note r hr 0 0 j
    simp [RecursiveScalarInput.seedValues,read_iff_slack]
  | scatter r hr u t j =>
    apply note r hr u t j
    simp [RecursiveScalarInput.seedValues,read_iff_slack]

end Multiflow.DoubleClique.DirectionWrites
