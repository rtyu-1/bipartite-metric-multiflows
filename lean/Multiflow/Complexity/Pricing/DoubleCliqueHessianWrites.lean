import Multiflow.Complexity.Pricing.DoubleCliqueSparseProductTrace
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds

/-! Recover every scalar field operation performed inside one full sparse
Hessian multiplication. The row accumulator and its signed entry updates
are those of the production multiplication, including repeated coordinates. -/
namespace Multiflow.DoubleClique.HessianWrites

open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticCG (Fits)
open OptimizedPricing OptimizedPricing.SparseNewton
open GeneratorRootBits RecursiveInputRegisters

variable {n m : ℕ} {G : Network n m}

def search (G : Network n m) (x q : Vec (dim G)) (i : ℕ) :=
  (Multiflow.AlgorithmArithmeticCG.TraceBits.run (Newton.realize (cgRows G x))
    (Newton.rhs (cgRows G x) q).value i).p

def events (G : Network n m) (x q : Vec (dim G)) (i : ℕ) :=
  ProductTrace.writes (search G x q i) (cgRows G x) (Vector.replicate (dim G) 0)

theorem events_length (G : Network n m) (x q : Vec (dim G)) (i : ℕ) :
    (events G x q i).length = (Newton.realize (cgRows G x) (search G x q i)).ops :=
  ProductTrace.writes_length _ _ _

/-- The four possible results in a row: a signed gather, the square, its
quotient, or a signed scatter. For a scatter, both the row prefix and the
within-row prefix refer to the same invocation. -/
private def Result (x v : Vec (dim G)) (r : Constraint (dim G)) (u t : ℕ)
    (j : Fin (dim G)) (z : ℚ) : Prop :=
  let rs := (prepare x (rows G)).value
  let sq := (times (slack r x) (slack r x)).value
  let w := (quotient (gather v r.terms 0).value sq).value
  let y := (Newton.realize (rs.take u) v).value
  z = (gather v (r.terms.take t) 0).value ∨ z = sq ∨ z = w ∨
    z = (scatter w (r.terms.take t) y).value[j.val]

private theorem classify {x q : Vec (dim G)} {i : ℕ} {z : ℚ}
    (seen : z ∈ events G x q i) :
    ∃ (r : Constraint (dim G)), r ∈ rows G ∧ ∃ (u t : ℕ) (j : Fin (dim G)),
      Result x (search G x q i) r u t j z := by
  let v := search G x q i
  obtain ⟨r,u,hr,hz⟩ := ProductTrace.row_at_write (toRow := weighted x)
    (rs := rows G) seen
  have pos : 0 < dim G := by
    by_contra! empty
    have hd : dim G = 0 := by omega
    have he : G.nE = 0 := by unfold dim at hd; omega
    have nonemptyRows := List.length_pos_of_mem hr
    simp [row_count,he,hd] at nonemptyRows
  let j₀ : Fin (dim G) := ⟨0,pos⟩
  let sq := (times (slack r x) (slack r x)).value
  let w := (quotient (gather v r.terms 0).value sq).value
  let y := (Newton.realize (((prepare x (rows G)).value).take u) v).value
  refine ⟨r,hr,u,?_⟩
  have hy : y = (evaluate v (((rows G).take u).map (weighted x))
      (Vector.replicate (dim G) 0)).value := by
    dsimp only [y]
    rw [(prepare_spec x _).1, List.map_take]
    rfl
  change z ∈ ProductTrace.gatherWrites v r.terms 0 ++ sq :: w ::
    ProductTrace.scatterWrites w r.terms _ at hz
  rcases List.mem_append.mp hz with g | rest
  · obtain ⟨t,ht⟩ := ProductTrace.gather_prefix g
    exact ⟨t,j₀,Or.inl ht⟩
  · rcases List.mem_cons.mp rest with hs | rest
    · exact ⟨0,j₀,Or.inr (Or.inl hs)⟩
    rcases List.mem_cons.mp rest with hw | rest
    · exact ⟨0,j₀,Or.inr (Or.inr (Or.inl hw))⟩
    rw [←hy] at rest
    obtain ⟨t,j,hj⟩ := ProductTrace.scatter_prefix rest
    exact ⟨t,j,Or.inr (Or.inr (Or.inr hj))⟩

private theorem newton_read {c : Fin G.nE → ℕ} {x q : Vec (dim G)}
    (call : OptimizedPricing.RecursiveRoundedPriceBits.NewtonCall G c x q)
    {i : ℕ} (hi : i ≤ dim G) {z : ℚ} (seen : z ∈ events G x q i) : NewtonRead G c z := by
  obtain ⟨r,hr,u,t,j,hz⟩ := classify seen
  apply NewtonRead.sparse call i hi r hr u t j
  rcases hz with hz|hz|hz|hz <;> rw [hz] <;> simp [sparseValues,search]

private theorem bounded {W : ℕ} {x q : Vec (dim G)}
    (regs : ProjectionInputBits.NewtonRegisters G x q W)
    {i : ℕ} (hi : i ≤ dim G) {z : ℚ} (seen : z ∈ events G x q i) : Fits W z := by
  obtain ⟨r,hr,u,t,j,hz⟩ := classify seen
  obtain ⟨hg,hs,hw,_,ha⟩ := regs.hessian i hi r hr u t j
  rcases hz with hz|hz|hz|hz <;> rw [hz] <;> assumption

/-- Applies to every visited outer query, including the Newton solve used
to read multipliers. The precision is chosen on the original capacities. -/
theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d = c ∨ d = StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d)
    {x q : Vec (dim G)} (call : ProjectionQueryBits.NewtonCall
      (ProjectionQueryBits.queryAt d a.rays) x q) {i : ℕ} (hi : i ≤ dim G) :
    ∀ z ∈ events G x q i, Fits W z := by
  obtain ⟨w,hw,h⟩ := stages.outer
  intro z seen
  exact (bounded ((h d mode a ha).query.newton call) hi seen).widen hw

/-- The same original-input width bounds every recorded write at a
recursive price probe, down to the last signed scatter of the last row. -/
theorem recursive {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (root : RootCall)
    (start : root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory root frame) {a b : ℕ}
    {H : Network a b} {d : Fin H.nE → ℕ} (probe : RootProbe frame H d)
    {x q : Vec (dim H)} (call : OptimizedPricing.RecursiveRoundedPriceBits.NewtonCall H d x q)
    {i : ℕ} (hi : i ≤ dim H) :
    ∀ z ∈ events H x q i, InputPolynomial.numdenWidth z ≤ W := by
  obtain ⟨w,hw,h⟩ := stages.recursion
  intro z seen
  obtain ⟨hn,hd⟩ := (h root start history probe).1 z (newton_read call hi seen)
  exact (max_le hn hd).trans hw

end Multiflow.DoubleClique.HessianWrites
