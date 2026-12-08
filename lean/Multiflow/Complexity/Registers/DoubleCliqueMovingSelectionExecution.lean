import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds

/-! One outer moving round first builds a dyadic query, then builds the
candidate pool and scans to the first accept. Record the second comparison
only for rows that pass the first comparison. -/
namespace Multiflow.DoubleClique.MovingSelectionExecution

open CapacityRays RawPriceProgress RawPriceLoop OptimizedPricing
open ProjectionQueryBits ProjectionSearchBits InputPolynomial RoundedActualReads
open private rowsWithWork rows_spec findWithWork find_spec dotWithWork dot_spec from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
variable {n m : ℕ} {G : Network n m}

private def testsFor (u : Fin G.nE→ℚ) (T : ℚ) (z : Ray G × ℚ) : List (ℚ × ℚ) :=
  (T,z.2) :: (if T < z.2 then [(0,projection u z.1)] else [])

def tests (u : Fin G.nE→ℚ) (T : ℚ) (rows : Pool G) :=
  (tested u T rows).flatMap (testsFor u T)

private theorem per_row (u : Fin G.nE→ℚ) (T : ℚ) (z : Ray G × ℚ) :
    ((testsFor u T z).all fun xy => decide (xy.1<xy.2)) =
      decide (T<z.2 ∧ 0<projection u z.1) := by
  by_cases pass : T<z.2 <;> simp [testsFor,pass]

private def replay (u : Fin G.nE→ℚ) (T : ℚ) (rows : Pool G) :=
  rows.find? fun z => (testsFor u T z).all fun xy => decide (xy.1<xy.2)

private def skipped (T : ℚ) (zs : Pool G) :=
  (zs.filter fun z => !decide (T<z.2)).length

private theorem count_tests (u : Fin G.nE→ℚ) (T : ℚ) (zs : Pool G) :
    (zs.flatMap (testsFor u T)).length+skipped T zs = 2*zs.length := by
  induction zs with
  | nil => rfl
  | cons z rest ih =>
    by_cases hit : T<z.2 <;> simp [skipped,testsFor,hit,List.filter_cons] at * <;> omega

private theorem count_scan (u : Fin G.nE→ℚ) (zs : Pool G) :
    (zs.map (fun z => (dotWithWork u z.1).2+2)).sum =
      (zs.map (fun z => (dotWithWork u z.1).2)).sum + 2*zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega

/-- The result and counter of the physical selector. Dots are computed on
the inspected physical candidates. The meter allows both comparisons even
when the first comparison already rejects its row. -/
theorem choose_spec (b : Fin G.nE→ℕ) (d : ℕ) (ps : GeneratorAssembly.Counts G)
    (u : Fin G.nE→ℚ) (T : ℚ) :
    let rows := pool b d ps
    let seen := tested u T rows
    let chosen := RawStepWork.choose b d ps u T
    chosen.1 = replay u T seen ∧
      chosen.2 = (rowsWithWork b d ps).2 + (seen.map (fun z => (dotWithWork u z.1).2)).sum+
        (tests u T rows).length+skipped T seen := by
  dsimp only
  have log := tested_spec u T (pool b d ps)
  have re : replay u T (tested u T (pool b d ps)) = select u T (tested u T (pool b d ps)) := by
    simp only [replay,select,per_row]
  refine ⟨(RawStepWork.choose_spec b d ps u T).1.trans (log.1.symm.trans re.symm),?_⟩
  change (rowsWithWork b d ps).2+(findWithWork u T (rowsWithWork b d ps).1).2=_
  rw [(rows_spec b d ps).1,log.2.1,count_scan]
  have ct := count_tests u T (tested u T (pool b d ps))
  dsimp only [tests]
  omega

private theorem test_width {u : Fin G.nE→ℚ} {T : ℚ} {rows : Pool G} {W : ℕ}
    (safe : ∀ z∈tested u T rows, RowRegisters u T z W) :
    ∀ q∈tests u T rows, IntegerProducts W q.1 q.2 := by
  intro q mem
  obtain ⟨z,seen,inside⟩ := List.mem_flatMap.mp mem
  have h := safe z seen
  by_cases pass : T<z.2
  · simp only [testsFor,if_pos pass,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl
    · exact h.1
    · exact h.2.1
  · simp only [testsFor,if_neg pass,List.mem_singleton] at inside
    cases inside
    exact h.1

def poolWrites (b : Fin G.nE→ℕ) (d : ℕ) (ps : GeneratorAssembly.Counts G) : List ℚ :=
  (pathRows d ps).map Prod.snd ++ (List.finRange G.nE).flatMap fun e =>
    let load := (RawPaths.loadUnits ps e:ℚ)/d
    [load,(b e:ℚ)-load,slackAmount b d ps e]

private theorem pool_width {hn : 0<n} {hm : 0<m} {b : Fin G.nE→ℕ} {B W : ℕ}
    (weights : let p := RoundedGridReply.reply hn hm b; ∀ z∈pool b p.den p.paths,
      Multiflow.AlgorithmArithmeticCG.Fits B z.2)
    (slack : ProjectionIntermediateReads.Slack hn hm b W) :
    let p := RoundedGridReply.reply hn hm b
    ∀ z∈poolWrites b p.den p.paths,numdenWidth z≤max (B+1) W := by
  dsimp only
  intro z used
  rcases List.mem_append.mp used with path|edge
  · obtain ⟨row,inside,rfl⟩ := List.mem_map.mp path
    exact (fits_length (weights row (List.mem_append_left _ inside))).trans (Nat.le_max_left ..)
  · obtain ⟨e,_,inside⟩ := List.mem_flatMap.mp edge
    have h := slack e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl|rfl
    · exact h.1.trans (Nat.le_max_right ..)
    · exact h.2.1.trans (Nat.le_max_right ..)
    · exact h.2.2.trans (Nat.le_max_right ..)

def Round {t : Fin G.nE→ℕ} {rs : List (Ray G)} (hn : 0<n) (hm : 0<m) (b : Fin G.nE→ℕ) (W : ℕ) :
    Direction G t rs → Prop
  | .zero .. => True
  | .move old _ u _ _ _ _ _ _ =>
    let H := PhysicalPricing.allowance G
    let p := RoundedGridReply.reply hn hm b
    (∀ e, (RawProjectionBits.movingTrace old u H e).1 = (RawStepWork.moving old u H).1[e] ∧
      ∀ z∈(RawProjectionBits.movingTrace old u H e).2, numdenWidth z≤W) ∧
      (∀ z∈poolWrites b p.den p.paths,numdenWidth z≤W) ∧
      ∀ q∈tests u (threshold G.nE) (pool b p.den p.paths), IntegerProducts W q.1 q.2

theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) → ∀ a∈sites hn hm t,
        Round hn hm (queryAt t a.rays) (C*(input G c)^k) (RawPriceProjection.direction t a.rays) := by
  obtain ⟨C,k,get⟩ := RoundedRunBounds.original
  refine ⟨C+1,k,?_⟩
  intro n m hn hm G c t mode a occurred
  let S := input G c
  let W := C*S^k
  let top := (C+1)*S^k
  have pos : 0<S := by unfold S input; omega
  have up : W+1≤top := by
    dsimp only [W,top]
    rw [Nat.add_mul,Nat.one_mul]
    have := pow_pos pos k
    omega
  have base := get hn hm G c
  obtain ⟨v,hv,all⟩ := base.outer
  obtain ⟨s,hs,more⟩ := base.scalesAndSlacks
  let h := all t mode a occurred
  have direction := h.direction
  have candidate := base.candidates t mode a occurred
  change Scan _ _ _ W _ at candidate
  have full := candidate.mono (show W ≤ top by omega)
  change Round _ _ _ top _
  have sl := (more t mode a occurred).2
  change v≤W at hv
  change s≤W at hs
  cases branch : RawPriceProjection.direction t a.rays with
  | zero => trivial
  | move old same u scale pos dec orth unit norm =>
    rw [branch] at direction full sl
    refine ⟨fun e => ⟨RawProjectionBits.movingTrace_value ..,fun z seen =>
      (fits_length ((direction.2.2.1 e).2 z seen)).trans (by omega)⟩,?_,?_⟩
    · intro z hz
      have bound := pool_width h.weights (sl trivial) z hz
      exact bound.trans (max_le (by omega) (by omega))
    · intro q used
      exact test_width full.2.2 q used

end Multiflow.DoubleClique.MovingSelectionExecution
