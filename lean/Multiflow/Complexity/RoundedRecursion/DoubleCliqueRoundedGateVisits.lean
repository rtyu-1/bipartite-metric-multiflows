import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedComponentVisits
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver
import Multiflow.Complexity.Pricing.DoubleCliquePricingRunWrites

/-! Bridge selection on an actual connected component and the pricing
work performed whenever the selected bridge tests one of its gates. -/
namespace Karzanov.DoubleClique.Island.RoundedMixed
open AlgorithmArithmeticSparse (Work)
open GeneratorAssembly LiveCore BridgeMassOrder
open private localRows from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

/-- Select the physical bridge after the midpoint test. The second
test is evaluated only if that midpoint test misses. -/
def localBridge (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ) (base : ℕ) :
    Option (BridgeBatchSearch.Cut G) :=
  if (MidpointLeafWork.probe G c ⟨0,by omega⟩ ⟨0,by omega⟩ base).value.hit=true then none
  else (BridgeBatchSearch.run G).hit

/-- A midpoint or a canonical leaf returns both its rows and its charge
independently of every recursive continuation. -/
theorem no_bridge_callbacks (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (base : ℕ) (data : FrozenInput G c base) (nd : NoSleeves.NoDirect c)
    (reach : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next other : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q)
    (miss : localBridge hn hm G c base=none) :
    localRows (@centers) hn hm base data nd reach empty next =
      localRows (@centers) hn hm base data nd reach empty other := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin m := ⟨0,by omega⟩
  cases mid : (MidpointLeafWork.probe G c a b base).value.hit with
  | true =>
    dsimp only [a,b] at mid
    simp [localRows,localRowsWithCalls,BridgeCallbackVisits.Receipt.quiet,mid]
  | false =>
    dsimp only [a,b] at mid
    have no : (BridgeBatchSearch.run G).hit=none := by
      simpa only [localBridge,mid,Bool.false_eq_true,if_false] using miss
    simp [localRows,localRowsWithCalls,BridgeCallbackVisits.Receipt.quiet,mid]
    split
    · rename_i cut eq
      simp [no] at eq
    · rfl

/-- When neither branch dispatches a bridge, the callback list is empty. -/
theorem no_bridge_calls (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (base : ℕ) (data : FrozenInput G c base) (nd : NoSleeves.NoDirect c)
    (reach : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q)
    (miss : localBridge hn hm G c base=none) :
    (localRowsWithCalls (@centers) hn hm base data nd reach empty next).calls=[] := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin m := ⟨0,by omega⟩
  cases mid : (MidpointLeafWork.probe G c a b base).value.hit with
  | true =>
    dsimp only [a,b] at mid
    simp [localRowsWithCalls,mid]
  | false =>
    dsimp only [a,b] at mid
    have no : (BridgeBatchSearch.run G).hit=none := by
      simpa only [localBridge,mid,Bool.false_eq_true,if_false] using miss
    simp [localRowsWithCalls,mid]
    split <;> simp_all

/-- On a bridge leaf the measured result is the selected cut's own rows
and the selected cut's own cost plus the two costs used to find it. -/
theorem bridge_callback (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (base : ℕ) (data : FrozenInput G c base) (nd : NoSleeves.NoDirect c)
    (reach : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q)
    (cut : BridgeBatchSearch.Cut G) (hit : localBridge hn hm G c base=some cut) :
    ∃ (grid : EulerBound n m 2) (single : minimizers G c={SaturatedCenter.pin G})
      (conn : NoSleeves.Connected c),
      let out := RoundedBridge.cutRowsWithCalls hn hm grid c data.normal nd single data.one conn cut
        (BridgeGateQueue.frozen_cached (by omega : 0<n) (by omega : 0<m) data) next
      let first := MidpointLeafWork.probe G c ⟨0,by omega⟩ ⟨0,by omega⟩ base
      localRows (@centers) hn hm base data nd reach empty next =
        ⟨out.actual.value,first.ops+(BridgeBatchSearch.run G).ops+out.actual.ops⟩ ∧
      (localRowsWithCalls (@centers) hn hm base data nd reach empty next).calls=out.calls := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin m := ⟨0,by omega⟩
  let select := MidpointLeafWork.probe G c a b base
  have mid : select.value.hit=false := by
    cases val : select.value.hit with
    | false => rfl
    | true =>
      dsimp only [select,a,b] at val
      simp [localBridge,val] at hit
  dsimp only [select,a,b] at mid
  have found : (BridgeBatchSearch.run G).hit=some cut := by
    simpa only [localBridge,mid,
      Bool.false_eq_true,if_false] using hit
  have conn := BridgeArchiveLeaf.connected_of_reach reach
  have unique := BridgeArchiveLeaf.unique (by omega : 0<n) (by omega : 0<m) base data nd conn empty
    (select.value.same.symm.trans mid)
  have grid : EulerBound n m 2 := eulerBound_iff_unitFour.mpr
    (AlgorithmCorrect.fromClassifiedCenter (by omega) (by omega) StrongBackendDispatch.solve
      StrongBackendDispatch.checked (centers hn hm))
  refine ⟨grid,unique,conn,?_⟩
  simp [localRows,localRowsWithCalls,BridgeCallbackVisits.Receipt.quiet,mid]
  split
  · rename_i cut' eq
    have same : cut'=cut := Option.some.inj (eq.symm.trans found)
    cases same
    exact ⟨rfl,BridgeCallbackVisits.Receipt.restore_calls ..⟩
  · rename_i eq
    simp [found] at eq

end Karzanov.DoubleClique.Island.RoundedMixed

namespace Karzanov.DoubleClique.RecursiveInputRegisters
open Island GeneratorRootBits BridgeMassOrder ScopedFrozenBins OptimizedPricing
open ScopedFrozenBins.Rounded (LeafVisit frameVisits frameVisit_input)
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- Each reached connected component inherits its original score. A gate
comparison contracts precisely this component's active graph and prices the
capacity on the selected bank. This covers every side and terminal the bridge
schedule can request, including failed comparisons. -/
theorem component_gate_input {frame : RootCall} {J : Network frame.red frame.blue}
    {z : Fin J.nE → ℕ} {p : ℕ} (data : LiveCore.FrozenInput J z p)
    (low : score J z≤score frame.graph frame.capacity)
    (finish : ConnectedUnder frame.red frame.blue 2
      (ScoreBound frame.red frame.blue (ForkTagPotential.mass J z) (score J z)))
    (x : LeafVisit frame.red frame.blue)
    (hx : x∈frameVisits (by have := frame.largeRed; omega) (by have := frame.largeBlue; omega) 2 p data)
    (cut : BridgeBatchSearch.Cut (shoreGraph x.graph)) (side : Bool)
    (t : Terminal (ActiveTerminals.prepare x.graph 3 3).value.red (ActiveTerminals.prepare x.graph 3 3).value.blue)
    (cached : Fin x.graph.nE → ℕ)
    (bank : cached=BridgeRouting.bankCapacity (G:=shoreGraph x.graph) x.capacity cut.edge cut.side side) :
    RootProbe frame (GateQuery.contract (shoreGraph x.graph) (gateVertex cut.edge side) t) cached := by
  obtain ⟨child,_,_,_,_,inherited⟩ := frameVisit_input _ _ (by decide : 0<2) finish _ data
    (And.intro le_rfl le_rfl) x hx
  rw [bank]
  exact .activeBank child (inherited.2.trans low) cut.edge cut.side side _ t

/-- Uniform bit lengths for the actual endpoint writes behind the bridge
gate callback. The extra charge after that endpoint belongs to label readout. -/
theorem component_gate_registers :
    ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
      (root : RootCall),
      (root ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
        root ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
      ∀ {frame : RootCall}, FrameHistory root frame →
      ∀ {J : Network frame.red frame.blue} {z : Fin J.nE → ℕ} {p : ℕ} (data : LiveCore.FrozenInput J z p),
      score J z≤score frame.graph frame.capacity →
      ∀ (finish : ConnectedUnder frame.red frame.blue 2
          (ScoreBound frame.red frame.blue (ForkTagPotential.mass J z) (score J z)))
        (x : LeafVisit frame.red frame.blue),
      x∈frameVisits (by have := frame.largeRed; omega) (by have := frame.largeBlue; omega) 2 p data →
      ∀ (cut : BridgeBatchSearch.Cut (shoreGraph x.graph)) (side : Bool)
        (t : Terminal (ActiveTerminals.prepare x.graph 3 3).value.red (ActiveTerminals.prepare x.graph 3 3).value.blue)
        (cached : Fin x.graph.nE → ℕ)
        (bank : cached=BridgeRouting.bankCapacity (G:=shoreGraph x.graph) x.capacity cut.edge cut.side side),
        let H := GateQuery.contract (shoreGraph x.graph) (gateVertex cut.edge side) t
        PricingRunWrites.Endpoint H cached (A*(InputPolynomial.input G c)^k) ∧
        ∀ pn pm, (RoundedBridge.gatePrice (G:=shoreGraph x.graph) pn pm x.capacity cut side t cached bank).ops =
          (PricingRunWrites.events H cached).length+128*(SparseNewton.QueryBudget.graphSize H)^2 := by
  obtain ⟨A,k,bounds⟩ := PricingRunWrites.original
  refine ⟨A,k,?_⟩
  intro n m hn hm G c root visited frame history J z p data low finish x hx cut side t cached bank
  have probe := component_gate_input data low finish x hx cut side t cached bank
  have endpoint := (bounds hn hm G c).2 root visited history probe
  refine ⟨endpoint,fun pn pm => ?_⟩
  rw [endpoint.1]
  rfl

end Karzanov.DoubleClique.RecursiveInputRegisters
