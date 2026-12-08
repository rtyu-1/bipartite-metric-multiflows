import RoundedFixedTriangle
import RoundedPaperAlgorithm
import DoubleTriangleScoreWidths
import Multiflow.Results.FixedDemands.DoubleTriangleStemWidths

/-! Register widths for the weighted call and integer decision on the
compressed private-leaf network, in the original six-demand input. -/
namespace Multiflow.DoubleClique.RoundedFixedTriangleWidths
open Island GeneratorAssembly RatPrimitiveBits FixedTriangleDecision RoundedFixedTriangle
open private Multiflow.DoubleClique.FixedTriangleDecision.score Multiflow.DoubleClique.FixedTriangleDecision.grid_pos
  from FixedTriangleDecision
open private Multiflow.DoubleClique.RoundedFixedTriangle.execute Multiflow.DoubleClique.RoundedFixedTriangle.pack from RoundedFixedTriangle

private theorem widen {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {hn : 0<n} {hm : 0<m}
    {v W : ℕ} (old : RoundedPaperAlgorithm.Verified hn hm G c v) (le : v≤W) :
    RoundedPaperAlgorithm.Verified hn hm G c W := by
  refine ⟨old.sharp.mono le,⟨fun x y hx hy s => sum_small s x y hx hy,fun x y hx hy => product_small x y hx hy,
    fun x y hx hy => division_small x y hx hy,fun x hx => negate_small x hx,fun x y hx hy => less_small x y hx hy⟩,
    ⟨old.original.1.mono le,old.original.2.mono le⟩,?_,?_⟩
  · intro small
    exact ⟨(old.twoPole small).1.mono le,(old.twoPole small).2.mono le⟩
  · intro large
    exact ⟨(old.mixed large).1.mono le,(old.mixed large).2⟩

private theorem pack_fields {G : Instance} {T : ActiveTerminals.View (stemGraph G)}
    {c : Fin (G.nE+6)→ℕ} {d k : ℕ} (den : d=k)
    (r : Multiflow.AlgorithmArithmeticSparse.Work (RoundedCertifiedOutput.Solution T.graph c d))
    (checked : RoundedSharpWork.Certified (G:=T.graph) (k:=d) c r) :
    let out := Multiflow.DoubleClique.RoundedFixedTriangle.pack (G:=G) (T:=T) (c:=c) den r checked
    (out.rows,out.ops)=(r.value.rows,r.ops) := by
  subst k
  rfl

attribute [local irreducible] Multiflow.DoubleClique.RoundedFixedTriangle.pack RoundedSharpWork.general RoundedSharpWork.euler

/-- Both modes take the rows and operation counter from the same sharp solver result. -/
theorem metric_fields (G : Instance) (mode : Mode G) :
    ((metric G mode).rows,(metric G mode).ops) = match mode with
    | .general =>
      let r := RoundedSharpWork.general (red G) (blue G) (view G).graph (capacities G)
      (r.value.rows,r.ops)
    | .euler h =>
      let r := RoundedSharpWork.euler (red G) (blue G) (view G).graph (capacities G) (evenView G h)
      (r.value.rows,r.ops) := by
  cases mode <;>
    dsimp only [metric,backend] <;>
    exact pack_fields (G:=G) (T:=view G) (c:=capacities G) _ _ _

private def base (G : Instance) (mode : Mode G) :=
  let prep := ActiveTerminals.prepare (stemGraph G) 3 3
  let r := metric G mode
  8*(G.nE+6)+512+prep.ops+r.ops+(Multiflow.DoubleClique.FixedTriangleDecision.score r.rows).ops+16

/-- The decision counter uses the charged compact run on both paths. The
accepted path additionally charges the restoration and directed decomposition. -/
theorem counters (G : Instance) (mode : Mode G) :
    let r := metric G mode
    (RoundedFixedTriangle.solveWithWork G mode).ops =
      if hit : accepted G mode r.rows = true then
        base G mode + (recover (view G) (capacities_eq G) r (Multiflow.DoubleClique.FixedTriangleDecision.grid_pos mode) hit).ops + 4
      else base G mode + 1 := by
  rw [RoundedFixedTriangle.solveWithWork_eq]
  unfold solveFrom Multiflow.DoubleClique.RoundedFixedTriangle.execute
  dsimp only
  split <;> rename_i h
  · rw [dif_pos (show accepted G mode (metric G mode).rows=true from h)]
    rfl
  · rw [dif_neg (show ¬accepted G mode (metric G mode).rows=true from h)]
    rfl

def chargeReads (G : Instance) (mode : Mode G) : List ℕ :=
  let prep := ActiveTerminals.prepare (stemGraph G) 3 3
  let r := metric G mode
  let scan := Multiflow.DoubleClique.FixedTriangleDecision.score r.rows
  let edges := G.nE+6
  let construction := 8*edges
  let stems := construction+512
  let compact := stems+prep.ops
  let solved := compact+r.ops
  let scored := solved+scan.ops
  let fixed := scored+16
  [G.nE,6,edges,8,construction,512,stems,prep.ops,compact,r.ops,solved,scan.ops,scored,16,fixed] ++
    if hit : accepted G mode r.rows=true then
      let recovered := (recover (view G) (capacities_eq G) r (Multiflow.DoubleClique.FixedTriangleDecision.grid_pos mode) hit).ops
      [recovered,fixed+recovered,4,fixed+recovered+4]
    else [1,fixed+1]

private theorem chargeReads_le (G : Instance) (mode : Mode G) : ∀ z∈chargeReads G mode,
    z≤(RoundedFixedTriangle.solveWithWork G mode).ops := by
  intro z mem
  rw [counters]
  dsimp only [chargeReads] at mem
  split <;> rename_i h
  · rw [dif_pos h] at mem
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    dsimp only [base]
    rcases mem with m|m <;> rcases m with (rfl|m) <;> repeat' rcases m with (rfl|m)
    all_goals omega
  · rw [dif_neg h] at mem
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    dsimp only [base]
    rcases mem with m|m <;> rcases m with (rfl|m) <;> repeat' rcases m with (rfl|m)
    all_goals omega

private def outerCoefficient := RoundedFixedTriangle.coefficient*16^18

theorem rate_input (G : Instance) :
    SharpArityWork.rate (3*G.nE+27) ≤ (16*TriangleWidths.input G)^18 := by
  let N := 3*G.nE+27
  let S := TriangleWidths.input G
  have room : N+1≤16*S := by dsimp [N,S,TriangleWidths.input];omega
  have root : N.sqrt+1≤16*S := (Nat.add_le_add_right (Nat.sqrt_le_self N) 1).trans room
  have log : 1+Nat.clog 2 N≤16*S := by
    have h : Nat.clog 2 N≤N := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
    omega
  calc
      _ ≤ (16*S)^4*(16*S)*(16*S)^13 := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : N≤16*S) 4) root) (Nat.pow_le_pow_left log 13)
      _ = _ := by ring


private theorem counter_bound (G : Instance) (mode : Mode G) :
    (RoundedFixedTriangle.solveWithWork G mode).ops ≤ outerCoefficient*(TriangleWidths.input G)^18 := by
  apply (RoundedFixedTriangle.solve_cost G mode).trans
  apply (Nat.mul_le_mul_left _ (rate_input G)).trans_eq
  change RoundedFixedTriangle.coefficient*(16*TriangleWidths.input G)^18 =
    (RoundedFixedTriangle.coefficient*16^18)*(TriangleWidths.input G)^18
  rw [mul_pow,mul_assoc]

/-- The observed register lists evaluate to the score checked by the actual
decision branch. The counter bound covers every operand of the nonnegative
additions building its final bill. -/
structure Decision (G : Instance) (mode : Mode G) (W : ℕ) : Prop where
  score : ∀ z∈(TriangleScoreWidths.observed (metric G mode).rows).2, z.size≤W
  quotas : ∀ z∈(TriangleScoreWidths.demandScan G Commodity.all).2, z.size≤W
  firstProduct : (4*(TriangleScoreWidths.demandScan G Commodity.all).1).size≤W
  lhs : ((4*(TriangleScoreWidths.demandScan G Commodity.all).1)*mode.grid).size≤W
  rhs : (2*(TriangleScoreWidths.observed (metric G mode).rows).1.value).size≤W
  guard : accepted G mode (metric G mode).rows =
    decide ((4*(TriangleScoreWidths.demandScan G Commodity.all).1)*mode.grid ≤
      2*(TriangleScoreWidths.observed (metric G mode).rows).1.value)
  bills : ∀ z∈chargeReads G mode, z.size≤W
  counter : ∀ z≤(RoundedFixedTriangle.solveWithWork G mode).ops, z.size≤W

structure Bounds (G : Instance) (W : ℕ) : Prop where
  setup : ∃ v≤W, TriangleWidths.Registers G v
  metric : RoundedPaperAlgorithm.Verified (red G) (blue G) (view G).graph (capacities G) W
  decision : ∀ mode : Mode G, Decision G mode W

theorem Bounds.mono {G : Instance} {v W : ℕ} (old : Bounds G v) (le : v≤W) : Bounds G W := by
  obtain ⟨b,small,setup⟩ := old.setup
  refine ⟨⟨b,small.trans le,setup⟩,widen old.metric le,?_⟩
  intro mode
  let h := old.decision mode
  exact ⟨fun z hz => (h.score z hz).trans le,fun z hz => (h.quotas z hz).trans le,
    h.firstProduct.trans le,h.lhs.trans le,h.rhs.trans le,h.guard,
    fun z hz => (h.bills z hz).trans le,fun z hz => (h.counter z hz).trans le⟩

/-- The constants are chosen before the graph, all capacities, the six
demands, and the Euler/general mode. -/
theorem original : ∃ A k : ℕ, ∀ G : Instance, Bounds G (A*(TriangleWidths.input G)^k) := by
  obtain ⟨a,j,metricWidths⟩ := RoundedPaperAlgorithm.both
  let A := a*9^j+outerCoefficient+10000
  let k := j+18
  refine ⟨A,k,?_⟩
  intro G
  let H := (view G).graph
  let c := capacities G
  let S := TriangleWidths.input G
  let X := InputPolynomial.input H c
  have pos : 1≤S := by dsimp [S,TriangleWidths.input];omega
  have compact : X≤9*S := by
    dsimp only [X,H,c]
    rw [capacities_eq]
    exact TriangleWidths.compact_input G (view G)
  have room {b i : ℕ} (coef : b≤A) (exp : i≤k) : b*S^i≤A*S^k :=
    Nat.mul_le_mul coef (Nat.pow_le_pow_right pos exp)
  have square : 10000*S^2≤A*S^k := room (by unfold A; omega) (by unfold k; omega)
  have price : a*X^j≤A*S^k := calc
    _ ≤ a*(9*S)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left compact j)
    _ = (a*9^j)*S^j := by rw [mul_pow,mul_assoc]
    _ ≤ _ := room (by unfold A;omega) (by unfold k;omega)
  refine ⟨⟨_,square,TriangleWidths.registers G⟩,widen (metricWidths (red G) (blue G) H c) price,?_⟩
  intro mode
  let r := metric G mode
  have hk : 0<mode.grid := Multiflow.DoubleClique.FixedTriangleDecision.grid_pos mode
  have grid : mode.grid≤4 := by cases mode <;> simp [Mode.grid]
  have ss : X^2≤81*S^2 :=
    (Nat.pow_le_pow_left compact 2).trans_eq (by ring)
  have ds : (Commodity.all.toFinset.sup G.demand).size+7 ≤ 10000*S^2 := by
    have : (Commodity.all.toFinset.sup G.demand).size≤S := by dsimp [S,TriangleWidths.input,TriangleWidths.maxDemand];omega
    have := Nat.le_self_pow (by decide : 2≠0) S
    omega
  have quota := TriangleScoreWidths.quota G grid
  refine ⟨fun z hz => (TriangleScoreWidths.scan hk grid r.rows r.optimal.1 r.short z hz).trans ?_,
    fun z hz => (quota.1 z hz).trans (ds.trans square),quota.2.1.trans (ds.trans square),
    quota.2.2.trans (ds.trans square),?_,?_,?_,?_⟩
  · change 40*X^2≤_
    exact le_trans (by omega : 40*X^2≤10000*S^2) square
  · rw [TriangleScoreWidths.erase]
    apply (TriangleScoreWidths.doubled_score hk grid r.rows r.optimal.1).trans
    change X^2+4≤_
    have := Nat.one_le_pow 2 S pos
    exact le_trans (by omega : X^2+4≤10000*S^2) square
  · rw [TriangleScoreWidths.erase,TriangleScoreWidths.demandScan_value]
    rfl
  · intro z mem
    exact ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (chargeReads_le G mode z mem)).trans <|
      (counter_bound G mode).trans (room (by unfold A;omega) (by unfold k;omega))
  · intro z hz
    exact ((Nat.size_le.mpr Nat.lt_two_pow_self).trans hz).trans <|
      (counter_bound G mode).trans (room (by unfold A;omega) (by unfold k;omega))

end Multiflow.DoubleClique.RoundedFixedTriangleWidths
