import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedEmptyDifferential
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenDifferential
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameFeeParts

/-! The physical frozen dispatcher uses observed component solvers. The
arbitrary fee of each reached callback is derived from its actual measured
charge. This remains well-defined when a component occurs more than once. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
open GeneratorRootBits RecursiveInputRegisters OptimizedPricing BridgeMassOrder LiveCore RoundedMidpointLeaf
open AlgorithmArithmeticSparse UnitCleanup ScopedFrozenBins ScopedFrozenBins.Rounded
open private continuation from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameVisits
open private visit from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedComponentVisits
open private positiveRows from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmDispatch
open private sameWork from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveFee
open private component_ext from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits
variable {root : RootCall} {N f : ℕ} {centers : MixedSharp.Classification} (p : Invocation root N (f+1))

private theorem flat_price {α : Type} (xs : List α) {fr : RootCall} (sites : α→List (PriceSite fr)) (fee : ReadFee) :
    ((xs.flatMap sites).map (amount (@fee))).sum =
      (xs.map (fun s => ((sites s).map (amount (@fee))).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons,ih]

noncomputable def localWork (x : Component (@centers) p) (next : FrameContinuation root N f) (fee : ReadFee) :
    Work (ForkGridPhase.Answer x.leaf.graph x.leaf.capacity 2) := by
  let out := if z : x.data.cut=[] then emptyObserver x (@next) z (@fee)
    else RoundedFrozenPhysical.read p.frame.largeRed p.frame.largeBlue x.leaf.price x.data x.noDirect x.reach z fee (fun {_} => fee)
  exact ⟨⟨out.value.paths,out.value.optimal⟩,out.ops⟩

private theorem frozen_prices (x : Component (@centers) p) (live : x.data.cut≠[]) (fee : ReadFee) :
    ((pricesAt p x).map (amount (@fee))).sum =
      ((catalogQueries x).map (fun q => fee q.1 q.2)).sum+
        ((frozenSquares x live).map (fun site => site.fee (fun {_} => fee))).sum := by
  unfold pricesAt
  rw [dif_neg live,List.map_append,List.sum_append,flat_price]
  congr 1
  · simp only [List.map_map,Function.comp_def,amount]
    exact congrArg List.sum (List.attach_map_val (l:=catalogQueries x) (f:=fun q => fee q.1 q.2))
  · apply congrArg List.sum
    apply List.map_congr_left
    intro site _
    exact square_prices site (@fee)

theorem localWork_fee (x : Component (@centers) p) (fee : ReadFee) :
    let next := @continuation root N f (@centers)
    let real := leafRun (@centers) p x (@next)
    let out := localWork p x (@next) (@fee)
    out.value=real.value ∧ out.ops=real.ops+((pricesAt p x).map (amount (@fee))).sum := by
  dsimp only
  by_cases empty : x.data.cut=[]
  · have eq := empty_fee x empty (@fee)
    simp only [localWork,leafRun,frameLeaves,dif_pos empty]
    exact ⟨Subtype.ext (congrArg UnitCleanup.Rows.paths eq.1),eq.2⟩
  · let base := RoundedFrozenPhysical.read p.frame.largeRed p.frame.largeBlue x.leaf.price x.data x.noDirect x.reach empty
    let met := RoundedFrozenPhysical.read p.frame.largeRed p.frame.largeBlue x.leaf.price x.data x.noDirect x.reach empty
      fee (fun {_} => fee)
    let project (v : Rows x.leaf.graph x.leaf.capacity 2) : ForkGridPhase.Answer x.leaf.graph x.leaf.capacity 2 :=
      ⟨v.paths,v.optimal⟩
    have diff := frozen_fee x empty fee (fun {_} => fee)
    have same : met.value=base.value := diff.1
    simp only [localWork,leafRun,frameLeaves,dif_neg empty]
    have work : met.ops=base.ops+((pricesAt p x).map (amount (@fee))).sum :=
      diff.2.trans (by rw [frozen_prices p x empty (@fee),Nat.add_assoc])
    exact ⟨congrArg project same, work⟩

private def leavesAt (next : FrameContinuation root N f) :=
  frameLeaves (@centers) p.frame.largeRed p.frame.largeBlue p.frame.graph p.frame.capacity p.frame.normal
    p.short p.room p.history (@next)

private noncomputable def sample (x : LeafVisit p.frame.red p.frame.blue) (hit : x∈components (@centers) p) :=
  Classical.choose (component_exists (@centers) p x hit)

private noncomputable def delta (fee : ReadFee) (l : LeafVisit p.frame.red p.frame.blue) : ℕ := by
  classical
  if h : l∈components (@centers) p then
    let x := sample p l h
    exact (localWork p x (@continuation root N f (@centers)) (@fee)).ops-
      (leafRun (@centers) p x (@continuation root N f (@centers))).ops
  else exact 0

private theorem delta_at (x : Component (@centers) p) (fee : ReadFee) :
    delta (centers:=@centers) p (@fee) x.leaf=((pricesAt p x).map (amount (@fee))).sum := by
  have same : sample p x.leaf x.visited=x :=
    component_ext p _ _ (Classical.choose_spec (component_exists (@centers) p x.leaf x.visited))
  unfold delta
  rw [dif_pos x.visited]
  dsimp only
  rw [same,(localWork_fee p x (@fee)).2,Nat.add_sub_cancel_left]

private noncomputable def fromVisit {J : Network p.frame.red p.frame.blue} {z : Fin J.nE→ℕ} {b : ℕ}
    (data : FrozenInput J z b) (nd : NoSleeves.NoDirect z) (reach : ActiveEmptySolve.Reach J z)
    (h : visit data∈components (@centers) p) : Component (@centers) p := by
  let x := sample p (visit data) h
  have same : x.leaf=visit data := Classical.choose_spec (component_exists (@centers) p (visit data) h)
  exact ⟨visit data,h,data,rfl,rfl,nd,reach,
    by have i := x.mass; rw [same] at i; exact i,
    by have i := x.price; rw [same] at i; exact i⟩

/-- At every physically selected callback, run the charged algorithm on that
callback's own network, capacity, frozen data and recursive continuation. -/
noncomputable def observedLeaves (next : FrameContinuation root N f) (fee : ReadFee) :
    MixedMeasuredFrame.Leaves p.frame.red p.frame.blue (ForkTagPotential.mass p.frame.graph p.frame.capacity)
      (score p.frame.graph p.frame.capacity) := by
  classical
  intro H d b old mass rank J z a data off reach room low
  if h : visit data∈components (@centers) p then
    exact localWork p (fromVisit p data off reach h) (@next) (@fee)
  else
    exact leavesAt (centers:=@centers) p (@next) H d b old mass rank J z a data off reach room low

noncomputable def finishObserved (next : FrameContinuation root N f) (fee : ReadFee) :
    RankedWarm.Finish p.frame.red p.frame.blue 2 (ForkTagPotential.mass p.frame.graph p.frame.capacity)
      (score p.frame.graph p.frame.capacity) ℕ :=
  fun H d b old mass rank =>
    let done : ConnectedUnder p.frame.red p.frame.blue 2
        (ScoreBound p.frame.red p.frame.blue (ForkTagPotential.mass H d) (score H d)) :=
      fun J z a data off reach low => observedLeaves (centers:=@centers) p (@next) (@fee)
        H d b old mass rank J z a data off reach low.1 low.2
    positiveRows (ScopedFrozenBins.Rounded.runUnder (by have := p.frame.largeRed; omega)
      (by have := p.frame.largeBlue; omega) (by decide : 0<2) H d b old done ⟨le_rfl,le_rfl⟩ fee)

noncomputable def finishFee (fee : ReadFee) : RoundedRankedWarm.EndpointFee p.frame.red p.frame.blue :=
  RoundedRankedWarm.dispatchFee (by have := p.frame.largeRed; omega)
    (by have := p.frame.largeBlue; omega) fee (delta (centers:=@centers) p (@fee))

/-- The observed continuation executes each component at its own native
arguments. Pointwise identifying its result with the marked continuation
transports the fee through peeling, bin gathering and path recovery. -/
theorem finishObserved_transport (fee : ReadFee) :
    let next := @continuation root N f (@centers)
    let pn : 0<p.frame.red := by have := p.frame.largeRed; omega
    let pm : 0<p.frame.blue := by have := p.frame.largeBlue; omega
    RoundedRankedWarm.FinishTransport (finishFee (centers:=@centers) p (@fee))
      (MixedMeasuredFrame.Rounded.finish pn pm p.frame.graph p.frame.capacity (leavesAt (centers:=@centers) p (@next)))
      (finishObserved (centers:=@centers) p (@next) (@fee)) := by
  let next := @continuation root N f (@centers)
  let pn : 0<p.frame.red := by have := p.frame.largeRed; omega
  let pm : 0<p.frame.blue := by have := p.frame.largeBlue; omega
  let leaves := leavesAt (centers:=@centers) p (@next)
  let tag := delta (centers:=@centers) p (@fee)
  have transport := RoundedRankedWarm.markedFinish_transport pn pm p.frame.graph p.frame.capacity leaves fee tag
  dsimp only
  intro H d b x mass rank
  let done : ConnectedUnder p.frame.red p.frame.blue 2 (ScoreBound p.frame.red p.frame.blue
      (ForkTagPotential.mass H d) (score H d)) :=
    fun J z a data off reach low => leaves H d b x mass rank J z a data off reach low.1 low.2
  let observed : ConnectedUnder p.frame.red p.frame.blue 2 (ScoreBound p.frame.red p.frame.blue
      (ForkTagPotential.mass H d) (score H d)) :=
    fun J z a data off reach low => observedLeaves (centers:=@centers) p (@next) (@fee)
      H d b x mass rank J z a data off reach low.1 low.2
  have callbacks : observed=countLeaves tag done := by
    funext J z a data off reach low
    by_cases hit : visit data∈components (@centers) p
    · let entry := fromVisit p data off reach hit
      have eq := localWork_fee p entry (@fee)
      have mark := delta_at p entry (@fee)
      change tag (visit data)=_ at mark
      change observedLeaves (centers:=@centers) p (@next) (@fee) H d b x mass rank J z a data off reach low.1 low.2=_
      rw [observedLeaves,dif_pos hit]
      exact (show localWork p entry (@next) (@fee) =
        ⟨(leafRun (@centers) p entry (@next)).value,(leafRun (@centers) p entry (@next)).ops+tag (visit data)⟩ from
        sameWork eq.1 (eq.2.trans (by rw [mark])))
    · change observedLeaves (centers:=@centers) p (@next) (@fee) H d b x mass rank J z a data off reach low.1 low.2=_
      rw [observedLeaves,dif_neg hit]
      simp only [countLeaves,tag,delta,dif_neg hit,Nat.add_zero]
      rfl
  change positiveRows (ScopedFrozenBins.Rounded.runUnder pn pm (by decide : 0<2) H d b x observed ⟨le_rfl,le_rfl⟩ fee)=_
  rw [callbacks]
  exact transport H d b x mass rank

/-- The fee at the warm frame's actual endpoint counts the shared bin
label and every component's actual prices, including repeated callbacks. -/
theorem finishFee_endpoint (fee : ReadFee) :
    let e := endpoint (@centers) p
    finishFee (centers:=@centers) p (@fee) e.graph e.cap e.base e.data=
      sharedCharge 2 e.graph e.cap fee+componentFeeSum (@centers) p (@fee) := by
  dsimp only
  change _+((components (@centers) p).map (delta (centers:=@centers) p (@fee))).sum=_
  congr 1
  unfold componentFeeSum
  rw [← List.attach_map_val]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨s,hit⟩ _
  let x := sample p s hit
  have leaf : x.leaf=s := Classical.choose_spec (component_exists (@centers) p s hit)
  exact (congrArg (delta (centers:=@centers) p (@fee)) leaf.symm).trans (delta_at p x (@fee))

end Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
