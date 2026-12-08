import Multiflow.Complexity.Registers.DoubleCliqueOriginalScalarRead

/-! Thresholds can repeat, and two candidates can have the same bill. Replay
the strict comparisons of the scored minimum, retaining the incumbent seen
by each candidate. The replay scores each physical edge by following just
the branches taken by its two endpoint roundings. -/
namespace Multiflow.DoubleClique.ThresholdExecution

open Threshold Island Island.EdgePriceQuery OptimizedPricing InputPolynomial
open Multiflow.AlgorithmArithmeticSparse SparseNewton SparseValue
open private Threshold.minimum Threshold.minimum_spec from Multiflow.Complexity.Pricing.DoubleCliqueThresholdSearch
open private BoundedQuery.objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
variable {n m : ℕ} {G : Network n m}

/-- Each entry is the arithmetic result used as the right operand of one
comparison with the threshold. The third comparison decides between the
midpoint and center without another arithmetic instruction. -/
def round (p : RatPoint n m) (t : ℚ) : Site n m × List ℚ :=
  let left := p.x-p.y
  if t≤left then (.left p.i,[left]) else
    let right := p.y-p.x
    if t≤right then (.right p.j,[left,right]) else
      let total := p.x+p.y
      (if t≤total then .midpoint p.i p.j else .center,[left,right,total])

theorem round_spec (p : RatPoint n m) (t : ℚ) :
    (round p t).1=p.round t ∧ 2*(round p t).2.length=p.roundOps t := by
  dsimp only [round,RatPoint.round,RatPoint.roundOps]
  split_ifs <;> exact ⟨rfl,rfl⟩

private theorem round_value (p : RatPoint n m) (t : ℚ) : (round p t).1=p.round t :=
  (round_spec p t).1

def edgeScore (G : Network n m) (P : Fin G.nV → RatPoint n m)
    (c : Fin G.nE → ℕ) (t : ℚ) : ℕ :=
  ∑ e, siteDist (round (P (G.edge e).1) t).1 (round (P (G.edge e).2) t).1*c e

@[simp] theorem edgeScore_eq (G : Network n m) (P : Fin G.nV → RatPoint n m)
    (c : Fin G.nE → ℕ) : edgeScore G P c = Threshold.score G P c := by
  funext t
  unfold edgeScore Threshold.score
  apply Finset.sum_congr rfl
  intro e _
  simp only [round_value]

structure Evaluation where
  threshold : ℚ
  cost : ℕ
  before : Option ScoredThreshold

/-- The empty suffix scores threshold one. Each longer suffix scores its
head after the tail and retains the old threshold whenever the bills tie. -/
def replay (f : ℚ → ℕ) : List ℚ → ScoredThreshold × List Evaluation
  | [] =>
    let cost := f 1
    (⟨1,cost,1⟩,[⟨1,cost,none⟩])
  | t::ts =>
    let tail := replay f ts
    let value := f t
    let best := tail.1
    let chosen : ScoredThreshold :=
      if value<best.cost then ⟨t,value,best.evaluations+1⟩
      else ⟨best.θ,best.cost,best.evaluations+1⟩
    (chosen, tail.2 ++ [⟨t,value,some best⟩])

private theorem replay_value (f : ℚ → ℕ) (ts : List ℚ) : (replay f ts).1=Threshold.minimum f ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [replay,Threshold.minimum,ih]

theorem order (f : ℚ → ℕ) (ts : List ℚ) :
    (replay f ts).2.map Evaluation.threshold = 1::ts.reverse := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [replay,ih]

theorem evaluations (f : ℚ → ℕ) (ts : List ℚ) :
    (replay f ts).2.length = (Threshold.minimum f ts).evaluations := by
  have counts := congrArg List.length (order f ts)
  have length : (replay f ts).2.length = ts.length+1 := by simpa using counts
  exact length.trans (Threshold.minimum_spec f ts).2.2.2.symm

private def Bounded (f : ℚ → ℕ) (W : ℕ) (e : Evaluation) : Prop :=
  numdenWidth e.threshold≤W ∧ e.cost=f e.threshold ∧ e.cost.size≤W ∧
    ∀ b, e.before=some b → numdenWidth b.θ≤W ∧ b.cost=f b.θ ∧ b.cost.size≤W

private theorem visited (f : ℚ → ℕ) (W : ℕ) (one : numdenWidth 1≤W)
    (scores : ∀ t, (f t).size≤W) (ts : List ℚ) (room : ∀ t∈ts, numdenWidth t≤W) :
    ∀ e∈(replay f ts).2, Bounded f W e := by
  induction ts with
  | nil =>
    intro e mem
    simp only [replay,List.mem_singleton] at mem
    subst e
    exact ⟨one,rfl,scores _,fun _ h => by cases h⟩
  | cons t ts ih =>
    intro e mem
    have tail (q) (hq : q∈ts) := room q (List.mem_cons_of_mem t hq)
    change e ∈ (replay f ts).2 ++ [⟨t,f t,some (replay f ts).1⟩] at mem
    rcases List.mem_append.mp mem with prev | last
    · exact ih tail e prev
    · simp only [List.mem_singleton] at last
      subst e
      refine ⟨room _ List.mem_cons_self,rfl,scores _,?_⟩
      intro b eqn
      have eb : b=Threshold.minimum f ts := (Option.some.inj eqn).symm.trans (replay_value _ _)
      subst b
      obtain ⟨sel,cost,_,_⟩ := Threshold.minimum_spec f ts
      refine ⟨?_,cost,cost ▸ scores _⟩
      rcases sel with seed | fromTail
      · rwa [seed]
      · exact tail _ fromTail

/-- The operands read by the rounding comparisons actually executed at one
vertex, including the threshold and every rational written before a test. -/
def Tested (p : RatPoint n m) (t : ℚ) (W : ℕ) : Prop :=
  (round p t).1=p.round t ∧ 2*(round p t).2.length=p.roundOps t ∧
    numdenWidth t≤W ∧ ∀ z∈(round p t).2, numdenWidth z≤W

private theorem tested (p : RatPoint n m) (t : ℚ) (W : ℕ) (ht : numdenWidth t≤W)
    (left : numdenWidth (p.x-p.y)≤W) (right : numdenWidth (p.y-p.x)≤W)
    (add : numdenWidth (p.x+p.y)≤W) : Tested p t W := by
  refine ⟨(round_spec ..).1,(round_spec ..).2,ht,?_⟩
  by_cases h : t≤p.x-p.y
  · simpa [round,h] using left
  · by_cases k : t≤p.y-p.x
    · simpa [round,h,k] using (And.intro left right)
    · simpa [round,h,k] using (And.intro left (And.intro right add))

/-- The witness is read at the replay's winner. Every evaluation retains
its tested threshold, integral bill and, after the seed, both operands of
the strict comparison with the previous bill. Candidate generation includes
the magnitudes filtered out at zero. -/
def Run (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let P := fun v : Fin G.nV => (p.points hn hm)[v]
  let qs := candidates P
  let f := edgeScore G P c
  let r := replay f qs
  r.1=searchCounted G P c ∧ r.2.map Evaluation.threshold=1::qs.reverse ∧
  r.2.length=(searchCounted G P c).evaluations ∧
  (∀ v : Fin G.nV, let pt := P v
    numdenWidth (pt.x+pt.y)≤W ∧ numdenWidth (pt.x-pt.y)≤W ∧
    numdenWidth (-(pt.x-pt.y))≤W ∧ numdenWidth |pt.x-pt.y|≤W) ∧
  (∀ e∈r.2, Bounded f W e ∧
    (∀ v : Fin G.nV, Tested (P v) e.threshold W) ∧
    ∀ S : Finset (Fin G.nE), (∑ j ∈ S, siteDist
      (round (P (G.edge j).1) e.threshold).1 (round (P (G.edge j).2) e.threshold).1*c j).size≤W) ∧
  ∀ v : Fin G.nV, (p.witness hn hm c).val v=(round (P v) r.1.θ).1 ∧ Tested (P v) r.1.θ W

theorem witness {p : SparseWitness.Prices G} {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (h : ScalarReadRegisters.WitnessRegisters p hn hm c W) : Run p hn hm c W := by
  let P := fun v : Fin G.nV => (p.points hn hm)[v]
  let f := Threshold.score G P c
  let qs := candidates P
  have zeroSuffix := h.candidates.2.2 [] (by simp)
  have one : numdenWidth (1:ℚ)≤W := zeroSuffix.1
  have all (v : Fin G.nV) (t : ℚ) (ht : numdenWidth t≤W) : Tested (P v) t W := by
    obtain ⟨_,_,a,b,_,sum⟩ := h.rounding v
    exact tested _ _ _ ht a b sum
  dsimp only [Run]
  rw [edgeScore_eq]
  refine ⟨replay_value _ _,order _ _,evaluations _ _,?_,?_,?_⟩
  · intro v
    obtain ⟨_,_,a,b,ab,sum⟩ := h.rounding v
    exact ⟨sum,a,by simpa only [neg_sub] using b,ab⟩
  · intro e mem
    have b := visited f W one (fun t => (h.scoring t).2.2) qs h.candidates.1 e mem
    refine ⟨b,fun v => all v e.threshold b.1,?_⟩
    intro S
    simpa only [round_value] using (h.scoring e.threshold).2.1 S
  · intro v
    rw [replay_value]
    change (p.witness hn hm c).val v = (round (P v) (search G P c)).1 ∧ _
    refine ⟨?_,all _ _ h.candidates.2.1⟩
    rw [(round_spec _ _).1]
    exact Vector.getElem_ofFn v.isLt

/-- The bill of the witness counts each edge at the recorded winning
threshold, including zero-capacity edges. -/
theorem winning_bill (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let P := fun v : Fin G.nV => (p.points hn hm)[v]
    (replay (edgeScore G P c) (candidates P)).1.cost=bill c (p.witness hn hm c) := by
  let P := fun v : Fin G.nV => (p.points hn hm)[v]
  dsimp only
  rw [edgeScore_eq,replay_value]
  refine (search_minimum G P c).2.1.trans ?_
  change Threshold.score G P c (search G P c)=bill c (p.witness hn hm c)
  unfold Threshold.score bill edgeLength
  apply Finset.sum_congr rfl
  intro e _
  simp only [SparseWitness.Prices.witness,Fin.getElem_fin,Vector.getElem_ofFn,P,Nat.mul_comm]

/-- The actual bounded Newton endpoint supplies the slack proof needed
by the decoder. Both the winning label and its bill are returned by the
metered scalar report. -/
def Report (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let x := (SparseNewton.Barrier.RoundedWork.pricePoint G (RecursiveRoundedPriceBits.cp G c)
    (RecursiveRoundedPriceBits.ratio c)).value
  ∃ ok : ∀ r∈rows G, 0≤slack r x,
    let p := SparseValue.readPrices x ok
    let P := fun v : Fin G.nV => (p.points hn hm)[v]
    let out := (RoundedScalar.report hn hm c).value
    out.1=p.witness hn hm c ∧ out.2=(replay (edgeScore G P c) (candidates P)).1.cost ∧
      Run p hn hm c W

theorem of_registers {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (h : ScalarReadRegisters.Registers hn hm c W) : Report hn hm c W := by
  let p := RecursiveRoundedPriceBits.cp G c
  let B := RecursiveRoundedPriceBits.ratio c
  let x := (SparseNewton.Barrier.RoundedWork.pricePoint G p B).value
  have budget := BoundedQuery.objective_budget c _ (BoundedQuery.le_upper c)
  have interior : ∀ r∈rows G, 0<slack r x := by
    dsimp only [x]
    rw [SparseNewton.Barrier.RoundedWork.pricePoint_value G p B budget]
    exact (RoundedPriceCertificate.last_state G p B budget).2.1
  let ok := fun r hr => (interior r hr).le
  have reader := h.2.2 ok
  exact ⟨ok,congrArg Prod.fst reader.1,(congrArg Prod.snd reader.1).trans
    (winning_bill (SparseValue.readPrices x ok) hn hm c).symm,witness reader.2.2.1⟩

/-- Every rounded reply evaluated in the opening price search on either
capacity input carries this physical label readout. -/
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      let W := C*(input G c)^k
      let d := StrongSparseSpectrum.doubledTable (G:=G) c
      (∀ v∈ProjectionSearchBits.sites hn hm c, Report hn hm (ProjectionQueryBits.queryAt c v.rays) W) ∧
      (∀ v∈ProjectionSearchBits.sites hn hm d, Report hn hm (ProjectionQueryBits.queryAt d v.rays) W) := by
  obtain ⟨C,k,h⟩ := OriginalScalarRead.both
  refine ⟨C,k,?_⟩
  intro n m hn hm G c
  obtain ⟨half,quarter⟩ := h hn hm G c
  exact ⟨fun v mem => of_registers (half v mem).1,fun v mem => of_registers (quarter v mem).1⟩

open RecursivePriceScope RecursiveRoundedPriceBits

/-- The same readout argument applies on a recursive pricing graph with
the envelope and probe capacities supplied by its caller. The polynomial
is in the original graph and capacities. -/
theorem recursive :
    ∃ C k : ℕ, ∀ {a b : ℕ} (G : Network a b) (c : Fin G.nE → ℕ)
      {n m : ℕ} (H : Network n m) (hn : 0<n) (hm : 0<m) (d : Fin H.nE → ℕ),
      Price (leafSpace (GeneratorRootBits.rootSize G)) H hn hm d → (∀e,d e≤4*H.nE+1) →
      Report hn hm d (C*(input G c)^k) := by
  obtain ⟨C,k,h⟩ := ScalarReadRegisters.original_polynomial
  refine ⟨C,k,?_⟩
  intro a b G c n m H hn hm d price cap
  exact of_registers (h G c H hn hm d price cap)

end Multiflow.DoubleClique.ThresholdExecution
