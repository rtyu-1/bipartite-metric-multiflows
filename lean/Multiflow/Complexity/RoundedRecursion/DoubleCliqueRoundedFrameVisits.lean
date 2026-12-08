import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedGateVisits

/-! Actual recursive frames of the rounded mixed driver. A child is observed by
charging the continuation at its full input, including the inherited queue
and base, in one of the components selected by the parent's warm run. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
open AlgorithmArithmeticSparse OptimizedPricing GeneratorRootBits BridgeMassOrder ScopedFrozenBins
open ScopedFrozenBins.Rounded (LeafVisit frameVisits frameVisit_input)
open BridgeGateQueue (Seed)
open RecursiveInputRegisters (FrameHistory)
open private driveFrom rows from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver
variable {root : RootCall} {N f : ℕ}

structure Invocation (root : RootCall) (N fuel : ℕ) where
  frame : RootCall
  seed : Seed (by have := frame.largeRed; omega) (by have := frame.largeBlue; omega) frame.graph frame.capacity
  short : score frame.graph frame.capacity < fuel
  room : RecursivePriceScope.Frame N frame.graph frame.capacity
  history : FrameHistory root frame

private def continuation (centers : MixedSharp.Classification) : FrameContinuation root N f :=
  fun {_ _} a b J d shape child lower scope seen => driveFrom root (@centers) f a b J d shape child lower scope seen

section
variable (centers : MixedSharp.Classification) (p : Invocation root N (f+1))

/-- The same warm solver and continuation used by the recursive equation. -/
def survey := surveyFrame (@centers) p.frame.largeRed p.frame.largeBlue p.frame.graph p.frame.capacity p.frame.normal p.seed
  p.short p.room p.history (@continuation root N f (@centers))

set_option maxHeartbeats 2000000 in
theorem drive_eq : driveFrom root (@centers) (f+1) p.frame.largeRed p.frame.largeBlue p.frame.graph p.frame.capacity
    p.frame.normal p.seed p.short p.room p.history = ⟨(survey (@centers) p).1,(survey (@centers) p).2.ops⟩ := by
  rw [driveFrom]
  rfl

noncomputable abbrev endpoint := (survey (@centers) p).2.endpoint.out

noncomputable def components : List (LeafVisit p.frame.red p.frame.blue) := frameVisits (by have := p.frame.largeRed; omega) (by have := p.frame.largeBlue; omega) 2 (endpoint (@centers) p).base (endpoint (@centers) p).data

/-- The fields with computational content in a frozen input are exactly
its cut and its accumulated call count. -/
theorem frozen_ext {n m : ℕ} {J : Network n m} {d : Fin J.nE → ℕ} {base : ℕ}
    (a b : LiveCore.FrozenInput J d base) (cut : a.cut=b.cut) (calls : a.calls=b.calls) : a=b := by
  cases a
  cases b
  congr

structure Component where
  leaf : LeafVisit p.frame.red p.frame.blue
  visited : leaf ∈ components (@centers) p
  data : LiveCore.FrozenInput leaf.graph leaf.capacity leaf.price
  cut : data.cut=leaf.cut
  calls : data.calls=leaf.calls
  noDirect : NoSleeves.NoDirect leaf.capacity
  reach : ActiveEmptySolve.Reach leaf.graph leaf.capacity
  mass : ForkTagPotential.mass leaf.graph leaf.capacity ≤ ForkTagPotential.mass (endpoint (@centers) p).graph (endpoint (@centers) p).cap
  price : score leaf.graph leaf.capacity ≤ score (endpoint (@centers) p).graph (endpoint (@centers) p).cap

/-- Every recorded component has the exact frozen input for the real leaf
callback. Proof irrelevance and `frozen_ext` make it unique. -/
theorem component_exists (x : LeafVisit p.frame.red p.frame.blue) (hit : x ∈ components (@centers) p) :
    ∃ r : Component (@centers) p, r.leaf=x := by
  let done := frameLeaves (@centers) p.frame.largeRed p.frame.largeBlue p.frame.graph p.frame.capacity p.frame.normal
    p.short p.room p.history (@continuation root N f (@centers))
    (endpoint (@centers) p).graph (endpoint (@centers) p).cap (endpoint (@centers) p).base (endpoint (@centers) p).data (endpoint (@centers) p).massRoom (endpoint (@centers) p).cheaper
  let finish : ConnectedUnder p.frame.red p.frame.blue 2
      (ScoreBound p.frame.red p.frame.blue (ForkTagPotential.mass (endpoint (@centers) p).graph (endpoint (@centers) p).cap) (score (endpoint (@centers) p).graph (endpoint (@centers) p).cap)) :=
    fun J z b d nd reach bound => done J z b d nd reach bound.1 bound.2
  obtain ⟨d,k,q,nd,reach,low⟩ := frameVisit_input (by have := p.frame.largeRed; omega) (by have := p.frame.largeBlue; omega) (by decide : 0<2) finish _ (endpoint (@centers) p).data
    (And.intro le_rfl le_rfl) x hit
  exact ⟨⟨x,hit,d,k,q,nd,reach,low.1,low.2⟩,rfl⟩

/-- Run the actual leaf callback with a chosen recursive continuation. -/
noncomputable def leafRun (x : Component (@centers) p) (next : FrameContinuation root N f) :=
  frameLeaves (@centers) p.frame.largeRed p.frame.largeBlue p.frame.graph p.frame.capacity p.frame.normal p.short p.room p.history (@next)
    (endpoint (@centers) p).graph (endpoint (@centers) p).cap (endpoint (@centers) p).base (endpoint (@centers) p).data (endpoint (@centers) p).massRoom (endpoint (@centers) p).cheaper
    x.leaf.graph x.leaf.capacity x.leaf.price x.data x.noDirect x.reach x.mass x.price

/-- An unobserved continuation returns its ordinary answer. The marked one
charges one precisely when all fields of this child invocation agree. -/
noncomputable def tick (child : Invocation root N f) : FrameContinuation root N f := by
  classical
  intro a b ha hb J d normal seed short frame history
  let actual := (continuation (@centers)) ha hb J d normal seed short frame history
  let here : Invocation root N f := ⟨⟨a,b,ha,hb,J,d,normal⟩,seed,short,frame,history⟩
  exact ⟨actual.value,actual.ops+(if here=child then 1 else 0)⟩

/-- Exact local operational test for an immediate recursive child. -/
def Step (child : Invocation root N f) : Prop :=
  ∃ x : Component (@centers) p, (leafRun (@centers) p x (@continuation root N f (@centers))).ops <
    (leafRun (@centers) p x (@tick root N f (@centers) child)).ops

private theorem tick_foreign (child : Invocation root N f)
    (outside : score p.frame.graph p.frame.capacity≤score child.frame.graph child.frame.capacity)
    (r : ℕ) (smaller : r<score p.frame.graph p.frame.capacity) (q : ℕ) :
    @Eq (RoundedBridge.Solver r q)
      (fun {a b} => bridgeNext (parent:=p.frame) p.short p.room p.history (@tick root N f (@centers) child) r smaller q (a:=a) (b:=b))
      (fun {a b} => bridgeNext (parent:=p.frame) p.short p.room p.history (@continuation root N f (@centers)) r smaller q (a:=a) (b:=b)) := by
  funext a b ha hb J d normal one seed eq width pending
  have ne (short room history) :
      (⟨⟨a,b,ha,hb,J,d,normal⟩,seed,short,room,history⟩ : Invocation root N f) ≠ child := by
    intro same
    have sizes := congrArg (fun i : Invocation root N f => score i.frame.graph i.frame.capacity) same
    change score J d=score child.frame.graph child.frame.capacity at sizes
    omega
  simp only [bridgeNext,tick,ne,if_false,Nat.add_zero]

/-- The test at a component detects only physical children of strictly
smaller score, independently of the containing frame's fuel. -/
theorem step_smaller {child : Invocation root N f} (hit : Step (@centers) p child) :
    score child.frame.graph child.frame.capacity<score p.frame.graph p.frame.capacity := by
  by_contra! outside
  obtain ⟨x,used⟩ := hit
  simp only [leafRun,frameLeaves,tick_foreign (@centers) p child outside,lt_self_iff_false] at used

/-- A leaf with frozen edges consumes its stored cut and cannot dispatch
this or any other recursive child. -/
theorem step_empty {child : Invocation root N f} (step : Step (@centers) p child) :
    ∃ x : Component (@centers) p, x.data.cut=[] ∧
      (leafRun (@centers) p x (@continuation root N f (@centers))).ops <
        (leafRun (@centers) p x (@tick root N f (@centers) child)).ops := by
  obtain ⟨x,used⟩ := step
  refine ⟨x,?_,used⟩
  by_contra frozen
  simp only [leafRun,frameLeaves,dif_neg frozen,lt_self_iff_false] at used

end

/-- The concrete initial invocation, with the same queue, optimal price,
size budget and score bound as the public solver. -/
def initial (root : RootCall) : Invocation root (GeneratorChannels.inputSize root.graph)
    (root.graph.nV+11*root.graph.nE+1) :=
  ⟨root,(initialSeed (by have := root.largeRed; omega) (by have := root.largeBlue; omega)
    root.graph root.capacity).value,initial_short _ _ root.normal,
    RecursivePriceScope.root_frame _ _ root.normal.1,.root⟩

set_option maxHeartbeats 2000000 in
theorem solve_survey (centers : MixedSharp.Classification) (r : RootCall) :
    let here := survey (@centers) (initial r)
    let first := initialSeed (by have := r.largeRed; omega) (by have := r.largeBlue; omega) r.graph r.capacity
    (solve (@centers) r.largeRed r.largeBlue r.graph r.capacity r.normal).value.val=here.1.paths ∧
    (solve (@centers) r.largeRed r.largeBlue r.graph r.capacity r.normal).ops=first.ops+here.2.ops := by
  dsimp only [solve,rows,drive]
  have eq := drive_eq (@centers) (initial r)
  simp only [initial] at eq
  rw [eq]
  exact ⟨rfl,rfl⟩

/-- Root-to-frame traces include only child inputs observed in an actual
connected component of the preceding frame, at successively smaller fuel. -/
inductive Reached (centers : MixedSharp.Classification) {fuel : ℕ} (start : Invocation root N fuel) :
    {q : ℕ} → Invocation root N q → Prop where
  | root : Reached (@centers) start start
  | bridge {q} {parent : Invocation root N (q+1)} {child : Invocation root N q} :
    Reached (@centers) start parent → Step (@centers) parent child → Reached (@centers) start child

/-- A reached frame is at an explicit recursion depth inside the initial
fuel. In particular a path cannot continue indefinitely. -/
theorem fuel_le (centers : MixedSharp.Classification) {fuel q : ℕ} {start : Invocation root N fuel}
    {current : Invocation root N q} (seen : Reached (@centers) start current) : q≤fuel := by
  induction seen with
  | root => exact le_rfl
  | bridge _ _ ih => omega

end Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
