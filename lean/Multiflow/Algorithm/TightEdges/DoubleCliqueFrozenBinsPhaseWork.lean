import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPhysicalBudget
import Multiflow.Complexity.Recursion.DoubleCliqueOrdinaryBinWork

/-! Run the nonempty frozen-cut constructor on the actual connected children of
direct peeling and ordinary-component decomposition. Work from the empty-cut
continuation belongs to its own phase. -/
namespace Multiflow.DoubleClique.Island.FrozenBinsPhaseWork
open GeneratorAssembly CutParity LiveCore ForkGridPhase Frozen AlgorithmArithmeticSparse
open private one gather totals weighted Fold.childOps from Multiflow.Complexity.Recursion.DoubleCliqueOrdinaryBinWork
open private labelsReport from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

abbrev EmptyFinish (n m : ℕ) := (H : Network n m) → (d : Fin H.nE→ℕ) → (base : ℕ) →
  (data : FrozenInput H d base) → NoSleeves.NoDirect d →
  (∀ u v,Ordinary H u → Ordinary H v → Relation.ReflTransGen (OrdinaryLink H d) u v) →
  data.cut=[] → Answer H d 2

def connected (hn : 2≤n) (hm : 2≤m) (empty : EmptyFinish n m) :
    BinWork.MeteredFinish n m 2 := fun H d base data nd conn =>
  if live : data.cut≠[] then
    let B : Frozen.Instance n m := ⟨H,d,data.one,data.core,data.cut,data.correct⟩
    let out := PhysicalBlock.measured B data.normal conn live hn hm nd
    ⟨out.paths,out.edgeOps+out.siteOps+out.localOps+out.portProbes+out.parseOps+out.walkOps+out.fragmentOps+out.setupOps+out.indexOps⟩
  else ⟨empty H d base data nd conn (Decidable.of_not_not live),0⟩

private abbrev rate (S : ℕ) := 310000*(PersistentCost.query S*ForkPhaseSchedule.multiplier S)

theorem connected_work (hn : 2≤n) (hm : 2≤m) (empty : EmptyFinish n m) (base : ℕ)
    (data : FrozenInput G c base) (nd : NoSleeves.NoDirect c) (conn) (S : ℕ)
    (room : PhysicalBlock.compactScope G≤S) :
    (connected hn hm empty G c base data nd conn).ops≤rate S*G.nE+rate S := by
  unfold connected
  split
  next live =>
    let B : Frozen.Instance n m := ⟨G,c,data.one,data.core,data.cut,data.correct⟩
    have bound := PhysicalBlock.measured_indexed_work_shared B data.normal conn live hn hm nd S room
    exact bound.trans_eq (by unfold rate;change 310000*(1+G.nE)*_= _;ring)
  next => exact Nat.zero_le _

private theorem compact_sizes {d : Fin G.nE→ℕ} (T : View G d) :
    T.graph.nV≤G.nV ∧ T.graph.nE≤G.nE := by
  exact ⟨by simpa using Fintype.card_le_of_injective _ T.vertex.injective,
    by simpa using Fintype.card_le_of_injective _ T.edge.injective⟩

private theorem ids_edges (B : OrdinaryBins.Bins G c) : B.ids.length≤G.nE := by
  classical
  have incl : B.ids.toFinset⊆Finset.univ.image B.owner := by
    intro q h
    obtain ⟨e,_,eq⟩ := (B.membership q).mp (List.mem_toFinset.mp h)
    exact Finset.mem_image.mpr ⟨e,Finset.mem_univ e,eq⟩
  simpa only [List.toFinset_card_of_nodup B.distinct,Finset.card_univ,Fintype.card_fin] using
    (Finset.card_le_card incl).trans Finset.card_image_le

theorem bins_work (hn : 2≤n) (hm : 2≤m) (empty : EmptyFinish n m) (base : ℕ)
    (data : FrozenInput G c base) (nd : NoSleeves.NoDirect c) (S : ℕ) (room : PhysicalBlock.compactScope G≤S) :
    (BinWork.run (by omega) (by omega) (connected hn hm empty) base data nd).childOps≤rate S*(2*G.nE) := by
  let B := (OrdinaryBins.prepare G c).value
  let price := labelsReport (by omega : 0<n) (by omega : 0<m) c
  let pin : price.value∈minimizers G c := OptimizedPricing.BoundedQuery.labels_minimize (by omega) (by omega) c
  let a := one (by omega : 0<n) (by omega : 0<m) (connected hn hm empty) B price.value pin data nd
  let size (q) := (prepare G (B.mask q)).value.graph.nE
  have each (q) : (a q).childOps≤rate S*size q+rate S := by
    let T := (prepare G (B.mask q)).value
    obtain ⟨v,e⟩ := compact_sizes T
    have ambient : PhysicalBlock.compactScope T.graph≤S := by
      unfold PhysicalBlock.compactScope at room ⊢
      omega
    exact connected_work hn hm empty _ _ _ _ S ambient
  change Fold.childOps (gather B a B.ids)≤_
  rw [(totals _ _ _).2.1]
  have bound := weighted _ size (rate S) (rate S) each B.ids
  rw [show (B.ids.map size).sum=G.nE from component_edges B data.one] at bound
  exact bound.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (ids_edges B)) _).trans_eq (by ring))

def withoutDirect (hn : 2≤n) (hm : 2≤m) (empty : EmptyFinish n m) :
    DirectWork.MeteredFinish n m 2 := fun H d base data nd =>
  if conn : FrozenConnectivity.check H=true then
    connected hn hm empty H d base data nd
      ((FrozenConnectivity.check_iff d (fun i => by rw [data.one]; decide)).mp conn)
  else
    let split := BinWork.run (by omega) (by omega) (connected hn hm empty) base data nd
    ⟨split.answer,split.childOps⟩

theorem withoutDirect_work (hn : 2≤n) (hm : 2≤m) (empty : EmptyFinish n m) (base : ℕ)
    (data : FrozenInput G c base) (nd : NoSleeves.NoDirect c) (S : ℕ) (room : PhysicalBlock.compactScope G≤S) :
    (withoutDirect hn hm empty G c base data nd).ops≤rate S*(2*G.nE+1) := by
  unfold withoutDirect
  split
  next h =>
    apply (connected_work hn hm empty base data nd _ S room).trans
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega : G.nE≤2*G.nE)) _
  next =>
    exact (bins_work hn hm empty base data nd S room).trans (Nat.mul_le_mul_left _ (by omega))

structure Report (G : Network n m) (c : Fin G.nE→ℕ) where
  answer : Answer G c 2
  frozenOps : ℕ

def run (hn : 2≤n) (hm : 2≤m) (empty : EmptyFinish n m) (base : ℕ) (data : FrozenInput G c base) :
    Report G c :=
  let out := DirectWork.run (by omega) (by omega) (by decide) (withoutDirect hn hm empty) base data
  ⟨out.answer,out.childOps⟩

theorem run_work (hn : 2≤n) (hm : 2≤m) (empty : EmptyFinish n m) (base : ℕ)
    (data : FrozenInput G c base) (S : ℕ) (room : PhysicalBlock.compactScope G≤S) :
    (run hn hm empty base data).frozenOps ≤
      310000*(2*G.nE+1)*(PersistentCost.query S*ForkPhaseSchedule.multiplier S) := by
  let first := (DirectPeel.prepare G c 2).value
  let T := (prepare G first.capacity).value
  obtain ⟨v,e⟩ := compact_sizes T
  have ambient : PhysicalBlock.compactScope T.graph≤S := by
    unfold PhysicalBlock.compactScope at room ⊢
    omega
  calc
    _ ≤ rate S*(2*T.graph.nE+1) := withoutDirect_work hn hm empty _ _ _ S ambient
    _ ≤ rate S*(2*G.nE+1) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold rate; ring

end Multiflow.DoubleClique.Island.FrozenBinsPhaseWork
