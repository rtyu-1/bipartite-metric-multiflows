import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeFastStep
import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCore

/-! The actual recursive callback receives positive, four-valent tagged
shore graphs. Compacting discards precisely zero-capacity edge slots,
preserves ordinary mass, and restores original path identifiers on return. -/
namespace Multiflow.DoubleClique.Island.BridgeCountCompact

open AlgorithmArithmeticSparse GeneratorAssembly BridgeRepair BridgeSew BridgeRouting BridgePacketRead
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

theorem ordinaryEdge_iff (T : LiveCore.View G c) (j : Fin T.graph.nE) :
    IsOrdinaryEdge T.graph j ↔ IsOrdinaryEdge G (T.edge j) := by
  have a := congrArg Prod.fst (T.endpoints j)
  have b := congrArg Prod.snd (T.endpoints j)
  change T.vertex (T.graph.edge j).1=(G.edge (T.edge j)).1 at a
  change T.vertex (T.graph.edge j).2=(G.edge (T.edge j)).2 at b
  change (CutParity.Ordinary T.graph _ ∧ CutParity.Ordinary T.graph _) ↔
    (CutParity.Ordinary G _ ∧ CutParity.Ordinary G _)
  rw [T.ordinary,T.ordinary,a,b]

theorem compact_mass (T : LiveCore.View G c) :
    ordinaryMass T.graph T.capacity = ordinaryMass G c := by
  classical
  unfold ordinaryMass
  simp_rw [ordinaryEdge_iff]
  exact T.sum_live (fun j => if IsOrdinaryEdge G j then c j else 0)
    (fun j h => by simp [h])

/-- Compact and solve one actual tagged child, preserving its original paid rows. -/
def tagged (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ) (normal : UnitFour G stock)
    (one : ∀ j, stock j=1)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d → (∀ j,d j=1) →
      ordinaryMass H d < ordinaryMass G stock → Work (Table H d))
    (g : Bool) (t : Terminal n m) : Work (Table (child G (gateVertex e g) t) (capacity stock e side (gateVertex e g) t)) := by
  let w := gateVertex e g
  let v := gateVertex e (!g)
  let d := capacity stock e side w t
  have join : G.Joins e v w := by cases g <;> simp [v,w,gateVertex,Network.Joins]
  have across : side v ≠ side w := by cases g <;> simp [v,w,gateVertex,sep,sep.symm]
  have unit (j : Fin (child G w t).nE) : d j ≤ 1 := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [d,capacity,Fin.addCases_left,one]
      split <;> decide
    · simp [d,capacity]
  have degrees (x : Fin (child G w t).nV) (ox : CutParity.Ordinary (child G w t) x) :
      degree (child G w t) d x=0 ∨ degree (child G w t) d x=4 := by
    rw [child_degree stock e v w t join (one e) side across closed x ox,normal.2 x ox]
    split <;> simp
  let prep := LiveCore.prepare (child G w t) d
  let T := prep.value
  have norm := T.normal unit degrees
  have smaller := (compact_mass T).trans_lt (child_smaller stock e w t (one e) ord side)
  let ans := recur T.graph T.capacity norm.1 norm.2 smaller
  let rows := ans.value.val
  let read := rows.length + (rows.map (fun z => z.1.steps.length)).sum
  exact ⟨T.recover (by omega) (by omega) ans.value,prep.ops+ans.ops+read⟩

/-- Instantiate the bridge step using strictly smaller unit-four inputs.
Both degrees and edge slots are physically compacted before recursion. -/
def run (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ) (normal : UnitFour G stock)
    (nd : NoSleeves.NoDirect stock) (single : minimizers G stock = {SaturatedCenter.pin G})
    (one : ∀ j, stock j=1) (conn : NoSleeves.Connected stock)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d → (∀ j,d j=1) →
      ordinaryMass H d < ordinaryMass G stock → Work (Table H d))
    (first : Bool) : Work (Table G stock) := by
  have even : InnerEuler G stock := fun v h => by rw [normal.2 v h]; decide
  exact BridgeFastStep.run hn hm stock nd even single one conn e ord side sep closed
    (tagged hn hm stock normal one e ord side sep closed recur) first

/-- The recursive work bounds apply to the actual compacted shores. -/
theorem run_work (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ) (normal : UnitFour G stock)
    (nd : NoSleeves.NoDirect stock) (single : minimizers G stock = {SaturatedCenter.pin G})
    (one : ∀ j, stock j=1) (conn : NoSleeves.Connected stock)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d → (∀ j,d j=1) →
      ordinaryMass H d < ordinaryMass G stock → Work (Table H d))
    (first : Bool) (limit : Bool→ℕ)
    (cost : ∀ g t,let ans := tagged hn hm stock normal one e ord side sep closed recur g t
      ans.ops+BridgeFastStep.childRead ans.value.val≤limit g)
    (rich : ∀g,BridgeRichCompact.budget G (∑j,bankCapacity stock e side g j)≤limit g) :
    (run hn hm stock normal nd single one conn e ord side sep closed recur first).ops≤
      BridgeFastStep.assemblyPrice G+6*BridgeFastStep.scalarPrice G+3*limit first+limit (!first) :=
  BridgeFastStep.run_work hn hm stock normal nd single one conn e ord side sep closed _ first limit cost rich

end Multiflow.DoubleClique.Island.BridgeCountCompact
