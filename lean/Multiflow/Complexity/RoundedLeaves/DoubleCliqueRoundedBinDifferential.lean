import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls

/-! Independently charge the actual shared label of a disconnected graph and
each of its invoked connected components. The exact identity includes direct
peeling, both compact recoveries, and every duplicate in the component list. -/
namespace Multiflow.DoubleClique.Island.ScopedFrozenBins.Rounded
open LiveCore GeneratorAssembly ForkGridPhase AlgorithmArithmeticSparse
open private noDirect splitWithin from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {V : Validity n m} [Hereditary V]

private theorem split_fee (hn : 0<n) (hm : 0<m) (finish : ConnectedUnder n m k V)
    (base : ℕ) (old : FrozenInput G c base) (nd : NoSleeves.NoDirect c) (bound : V G c) (extra : ℕ) :
    let real := splitWithin hn hm finish base old nd bound
    let metered := splitWithin hn hm finish base old nd bound extra
    metered.value=real.value ∧ metered.ops=real.ops+extra := by
  refine ⟨rfl,?_⟩
  dsimp only [splitWithin]
  omega

private theorem noDirect_fee (hn : 0<n) (hm : 0<m) (finish : ConnectedUnder n m k V)
    (base : ℕ) (old : FrozenInput G c base) (nd : NoSleeves.NoDirect c) (bound : V G c)
    (fee : LabelFee n m) :
    let real := noDirect hn hm finish base old nd bound
    let metered := noDirect hn hm finish base old nd bound fee
    metered.value=real.value ∧ metered.ops=real.ops+
      (if (FrozenConnectivity.measured G).value then 0 else fee G c) := by
  by_cases h : (FrozenConnectivity.measured G).value=true
  · simp only [noDirect,dif_pos h,if_pos h,Nat.add_zero,and_self]
  · have inc := split_fee hn hm finish base old nd bound (fee G c)
    simp only [noDirect,dif_neg h,if_neg h]
    exact ⟨inc.1,by rw [inc.2,Nat.add_assoc]⟩

def sharedCharge (k : ℕ) (G : Network n m) (c : Fin G.nE→ℕ) (fee : LabelFee n m) : ℕ :=
  let first := (DirectPeel.prepare G c k).value
  let T := (prepare G first.capacity).value
  if (FrozenConnectivity.measured T.graph).value then 0 else fee T.graph T.capacity

private theorem peeled_fee (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : ConnectedUnder n m k V)
    (base : ℕ) (old : FrozenInput G c base) (valid : V G c) (fee : LabelFee n m) :
    let real := runUnder hn hm hk G c base old finish valid
    let metered := runUnder hn hm hk G c base old finish valid fee
    metered.value=real.value ∧ metered.ops=real.ops+sharedCharge k G c fee := by
  let a := (DirectPeel.prepare G c k).value
  let T := (prepare G a.capacity).value
  let child := T.transport hn hm (a.unit old.normal.1) (fun v ord =>
    Or.inr ((a.degrees v ord).trans (old.normal.2 v ord)))
    (fun p mp v ord _ => old.core p (a.minimizers_eq ▸ mp) v ord)
    (a.cost hn hm hk old.attained) old.cut (a.frozen hn hm hk old.correct)
    (fun v j p => old.loopless v j (p.trans_le (a.le j)))
    (FrozenForkClosure.direct hn hm a old.attained (old.closed hn hm))
  have good : V T.graph T.capacity := Hereditary.restrict T (Hereditary.reduce a.le valid)
  let real := noDirect hn hm finish _ child (T.retainedNoDirect a.noDirect) good
  let marked := noDirect hn hm finish _ child (T.retainedNoDirect a.noDirect) good fee
  have eq := noDirect_fee hn hm finish _ child (T.retainedNoDirect a.noDirect) good fee
  have same : marked.value=real.value := eq.1
  have cost : marked.ops=real.ops+sharedCharge k G c fee := eq.2
  change a.recover hn hm hk (T.recover hn hm marked.value)=a.recover hn hm hk (T.recover hn hm real.value) ∧
    _+marked.ops+DirectWork.restoreCharge marked.value.val=_+real.ops+DirectWork.restoreCharge real.value.val+_
  rw [same,cost]
  exact ⟨rfl,by ac_rfl⟩

theorem dispatcher_exact (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : ConnectedUnder n m k V)
    (base : ℕ) (old : FrozenInput G c base) (valid : V G c)
    (fee : LabelFee n m) (mark : LeafVisit n m → ℕ) :
    let real := runUnder hn hm hk G c base old finish valid
    let measured := runUnder hn hm hk G c base old (countLeaves mark finish) valid fee
    measured.value=real.value ∧ measured.ops=real.ops+sharedCharge k G c fee+
      ((frameVisits hn hm k base old).map mark).sum := by
  have shared := peeled_fee hn hm hk (countLeaves mark finish) base old valid fee
  have leaves := frameVisits_exact hn hm hk mark finish base old valid
  exact ⟨shared.1.trans leaves.1,by
    rw [shared.2,leaves.2]
    ac_rfl⟩

end Multiflow.DoubleClique.Island.ScopedFrozenBins.Rounded

namespace Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
open GeneratorRootBits ScopedFrozenBins ScopedFrozenBins.Rounded BridgeMassOrder
open private binLabel from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits
open private continuation from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameVisits

/-- Meter the physical price and the arbitrary costs of selected components
against the endpoint and the continuation of this very recursive invocation. -/
theorem frame_dispatch_exact {root : RootCall} {N f : ℕ} (centers : MixedSharp.Classification)
    (p : Invocation root N (f+1)) (fee : ∀ {a b}, (H : Network a b) → (Fin H.nE→ℕ) → ℕ)
    (mark : LeafVisit p.frame.red p.frame.blue → ℕ) :
    let x := endpoint (@centers) p
    let leaves := frameLeaves (@centers) p.frame.largeRed p.frame.largeBlue p.frame.graph p.frame.capacity
      p.frame.normal p.short p.room p.history (@continuation root N f (@centers))
      x.graph x.cap x.base x.data x.massRoom x.cheaper
    let done : ConnectedUnder p.frame.red p.frame.blue 2
        (ScoreBound p.frame.red p.frame.blue (ForkTagPotential.mass x.graph x.cap) (score x.graph x.cap)) :=
      fun J z b d nd reach room => leaves J z b d nd reach room.1 room.2
    let hn : 0<p.frame.red := by have := p.frame.largeRed; omega
    let hm : 0<p.frame.blue := by have := p.frame.largeBlue; omega
    let good : ScoreBound p.frame.red p.frame.blue (ForkTagPotential.mass x.graph x.cap)
      (score x.graph x.cap) x.graph x.cap := ⟨le_rfl,le_rfl⟩
    let real := ScopedFrozenBins.Rounded.runUnder hn hm (by decide : 0<2) x.graph x.cap x.base x.data done good
    let tagged := ScopedFrozenBins.Rounded.runUnder hn hm (by decide : 0<2) x.graph x.cap x.base x.data (countLeaves mark done) good fee
    tagged.value=real.value ∧ tagged.ops=real.ops+
      ((binLabel (centers:=@centers) p).map (fun s => fee s.graph s.capacity)).sum+
      ((components (@centers) p).map mark).sum := by
  dsimp only
  have read : sharedCharge 2 (endpoint (@centers) p).graph (endpoint (@centers) p).cap fee =
      ((binLabel (centers:=@centers) p).map (fun s => fee s.graph s.capacity)).sum := by
    dsimp only [sharedCharge,binLabel]
    split <;> simp_all
  rw [←read]
  apply dispatcher_exact

end Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
