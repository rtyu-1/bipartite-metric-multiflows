import Multiflow.Existence.Bridges.DoubleCliqueBridgeForkPackets
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeTagForkPrice
import Multiflow.Optimization.Rounding.DoubleCliqueGridEncoding

/-! Interpret an accepted tagged-shore fork in the forked parent, keeping
the original gate and selecting the same two half-paths from its tag. -/
namespace Multiflow.DoubleClique.Island.BridgeTagForkWitness
open GeneratorAssembly EdgePriceQuery ForkValueScan OptimizedPricing BridgeSew
open BridgeTagForkPrice (tagged pull splitSupply)
open private optimal_value from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkValueScan
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v w : Fin G.nV} {t : Terminal n m}

theorem ceiling_tagged (b : Fin G.nE→ℕ) (ordinary : CutParity.Ordinary G w) :
    terminalCeiling (BridgeRepair.child G w t) (tagged b)=terminalCeiling G b+1 := by
  have degreeTag (z : Terminal n m) : degree (BridgeRepair.child G w t) (tagged b) (G.terminal z)=
      degree G b (G.terminal z)+(if t=z then 1 else 0) := by
    unfold degree
    change (∑ j : Fin (G.nE+1),_)=_
    rw [Fin.sum_univ_add]
    simp [tagged,BridgeRepair.child,ordinary z,G.terminal_injective.eq_iff]
  unfold terminalCeiling
  change (∑ z : Terminal n m,(degree (BridgeRepair.child G w t) (tagged b) (G.terminal z):ℝ))=_
  simp_rw [degreeTag]
  simp [Finset.sum_add_distrib]

theorem ceiling_split (P : FourFork G c v) :
    terminalCeiling (queryGraph P) (queryCapacity P)=terminalCeiling G c := by
  apply Finset.sum_congr rfl
  intro z _
  exact congrArg (fun q : ℕ => (q:ℝ)) (by simpa [(P.ordinary z).symm] using ForkCountRead.degree_at P (G.terminal z))

/-- Read whichever terminal was chosen by the small-shore schedule.
The larger shore need only supply a saturated two-grid solution. -/
def forGate (hn : 0<n) (hm : 0<m) (a : Fin G.nE→ℕ)
    (e : Fin G.nE) (g : Bool) (u : Terminal n m) (ord : CutParity.Ordinary G (gateVertex e g))
    (solution : BridgePacketTransfer.Full (BridgeRepair.child G (gateVertex e g) u) (tagged a)) :
    ShoreData G a (gateVertex e g) u := by
  have sat := (ceiling_iff_saturated solution.property.1).mp solution.property.2
  cases u with
  | inl z =>
    exact BridgeShoreRead.fromSaturatedCounts e (fun _ => z) (fun _ => ⟨0,hm⟩) g false a
      solution.val solution.property.1 sat (ceiling_tagged a ord)
  | inr z =>
    exact BridgeShoreRead.fromSaturatedCounts e (fun _ => ⟨0,hn⟩) (fun _ => z) g true a
      solution.val solution.property.1 sat (ceiling_tagged a ord)

theorem full_of_hit (hn : 0<n) (hm : 0<m) (grid : EulerBound n m 2)
    (b : Fin G.nE→ℕ) (far : v≠w) (Q : FourFork (BridgeRepair.child G w t) (tagged b) v)
    (localCap : ∀ j,(G.edge j).1=v ∨ (G.edge j).2=v → b j=c j)
    (even : InnerEuler (BridgeRepair.child G w t) (tagged b))
    (target : ((BoundedQuery.value (G:=queryGraph Q) hn hm (queryCapacity Q)):ℝ)=
      2*terminalCeiling (BridgeRepair.child G w t) (tagged b)) :
    let A := pull b far Q localCap
    Nonempty (BridgePacketTransfer.Full (BridgeRepair.child (queryGraph A) w t) (tagged (splitSupply A b))) := by
  let A := pull b far Q localCap
  let H := BridgeRepair.child (queryGraph A) w t
  let d := tagged (splitSupply A b)
  have eu : InnerEuler H d := by
    intro u ou
    rw [←BridgeTagForkPrice.degree_comm b far Q localCap]
    exact ForkCountRead.innerEuler Q even u ou
  obtain ⟨F,opt,gr⟩ := grid H d eu
  have valueEq := optimal_value (fun V => BoundedQuery.value (G:=V) hn hm) (fun V => BoundedQuery.exact_value (G:=V) hn hm)
    (pinned_minmax H hn hm) opt
  have cost := congrArg (fun z : ℕ => (z:ℝ)) (BridgeTagForkPrice.value_eq b far Q localCap hn hm)
  have ceil := (BridgeTagForkPrice.ceiling_comm b far Q localCap).symm.trans (ceiling_split Q)
  change (BoundedQuery.value (G:=H) hn hm d:ℝ)=2*value F at valueEq
  change (BoundedQuery.value (G:=queryGraph Q) hn hm (queryCapacity Q):ℝ)=(BoundedQuery.value (G:=H) hn hm d:ℝ) at cost
  change terminalCeiling H d=_ at ceil
  have value : value F=terminalCeiling H d := by linarith only [target,valueEq,cost,ceil]
  let ps := RawPaths.stockCounts 2 F
  have eq : interpret 2 ps=F := RawPaths.interpret_stockCounts (by decide) F gr
  exact ⟨⟨ps,eq.symm ▸ opt.1,(congrArg (fun S => Multiflow.DoubleClique.value S) eq).trans value⟩⟩

end Multiflow.DoubleClique.Island.BridgeTagForkWitness
