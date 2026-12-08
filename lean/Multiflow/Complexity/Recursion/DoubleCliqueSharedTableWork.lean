import Multiflow.Complexity.Recursion.DoubleCliqueShortcutTableWork
import Multiflow.Existence.Reassembly.DoubleCliqueSharedSlotFlow

/-! Materialize every edge's shared-slot pack once. Per-class numerators
then read the turns of this physical parent without rebuilding the pack. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly SparseTurns StockLanes AlgorithmArithmeticSparse
open private lots chanIndex slot from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels
open private amount from Multiflow.Existence.Reassembly.DoubleCliqueSharedSlotFlow
open private filled from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G) (p : Fin G.nE → Fin 2)
private abbrev Slots := SharedSlot G D ps p
private abbrev Turns := List (Turn (Option (Channel n m)) (Slots G D ps p))

/-- Slots are emitted in parent-edge and local ordinal order. -/
structure SharedTable (pos : 0<D) where
  slots : List (Slots G D ps p)
  slots_eq : slots=List.ofFn (@finSigmaFinEquiv G.nE (shared G D ps p)).symm
  turns : Vector (Turns G D ps p) G.nE
  turns_eq (e : Fin G.nE) : turns[e.val]=(edgeInput G D pos ps p e).packing.turns

def SharedTable.flow {pos : 0<D} (a : SharedTable G D ps p pos) (s : Slots G D ps p) (c : Class n m) : ℤ :=
  let xs := a.turns[s.1.val]
  (amount xs s (c,false) : ℤ)-amount xs s (c,true)

theorem SharedTable.flow_eq {pos : 0<D} (a : SharedTable G D ps p pos) :
    a.flow G D ps p=slotFlow G D pos ps p := by
  funext s c;simp [flow,a.turns_eq,slotFlow]

private def deferredPack (pos : 0<D) (num : Axis G → ℕ) (numEq : num=numerator G (ReserveCore.tails D ps))
    (sized : Fin G.nE → ℕ) (sizedEq : sized=shared G D ps p) (e : Fin G.nE) :
    SharedEdge (Channel n m) (Slots G D ps p) := by
  let fs := lots chanIndex.symm (fun i => num (e,chanIndex.symm i)%D)
  let ls := List.ofFn fun j : Fin (sized e) =>
    (⟨⟨e,j.cast (congrFun sizedEq e)⟩,D,pos⟩ : Lot (Slots G D ps p))
  have fEq : fs=(edgeInput G D pos ps p e).fragments := by simp only [fs,numEq,edgeInput]
  have lEq : ls=(edgeInput G D pos ps p e).lanes := by subst sized;rfl
  exact ⟨fs,ls,by rw [fEq,lEq];exact (edgeInput G D pos ps p e).fits⟩

private theorem deferredPack_eq (pos : 0<D) (num : Axis G → ℕ) (numEq : num=numerator G (ReserveCore.tails D ps))
    (sized : Fin G.nE → ℕ) (sizedEq : sized=shared G D ps p) (e : Fin G.nE) :
    deferredPack G D ps p pos num numEq sized sizedEq e=edgeInput G D pos ps p e := by
  subst sized;subst num;rfl

private theorem turns_le (pos : 0<D) (e : Fin G.nE) :
    (edgeInput G D pos ps p e).packing.turns.length≤4*LaneClass.count n m+2 := by
  let a := edgeInput G D pos ps p e
  have h := a.packing.size
  have xs := (edgeInputs_spec G D pos ps p).2 a (List.mem_ofFn.mpr ⟨e,rfl⟩)
  have pad : (filled a).length≤a.fragments.length+1 := by
    unfold filled
    dsimp only
    split
    · change (a.fragments.map _).length+1≤_
      simp
    · change (a.fragments.map _).length≤_
      simp
  change a.packing.turns.length≤_
  omega

/-- The parity bits supplied here can be cached by the generator's
caller. Edge loads use the shared per-direction numerator table. -/
private def buildSharedTable (pos : 0<D) (num : Axis G → ℕ) (numEq : num=numerator G (ReserveCore.tails D ps))
    (bits : Fin G.nE → Fin 2) (bitsEq : bits=p) : {r : Work (SharedTable G D ps p pos) // r.ops ≤ 128*(LaneClass.count n m+1)*(G.nE+1)^2} := by
  let C := LaneClass.count n m
  let sizes := Vector.ofFn fun e : Fin G.nE =>
    let used := ∑ j : Channel n m, num (e,j)
    let q := used ⌈/⌉ D
    let cap := if q%2=(bits e).val then q else q+1
    cap-∑ j : Channel n m, num (e,j)/D
  let size (e : Fin G.nE) := sizes[e.val]
  have sizeEq : size=shared G D ps p := by
    funext e
    simp only [size,sizes,Vector.getElem_ofFn,numEq,edge_numerators,bitsEq,shared,ReserveCore.core]
  let all := FullLanePairing.enumerate (shared G D ps p) size sizeEq
  let packs := Vector.ofFn fun e : Fin G.nE =>
    let a := (deferredPack G D ps p pos num numEq size sizeEq e).packing
    (a.turns,a.arithOps)
  let turns := Vector.ofFn fun e : Fin G.nE => packs[e.val].1
  let matched := ∑ e : Fin G.nE, packs[e.val].2
  let entries : SharedTable G D ps p pos := ⟨all.value,FullLanePairing.enumerate_eq ..,turns,by
    intro e
    simp only [turns,packs,Vector.getElem_ofFn]
    rw [deferredPack_eq]⟩
  let E := G.nE
  let work : Work (SharedTable G D ps p pos) := ⟨entries,all.ops+48*(C+1)*(G.nE+1)+matched⟩
  refine ⟨work,?_⟩
  have f : (∑ e, size e)≤(2*C+1)*E := by
    rw [sizeEq]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => shared_le G D pos ps p e)).trans_eq (by simp [C,E,Nat.mul_comm])
  have each (e : Fin G.nE) : packs[e.val].2 ≤ 12*C+6 := by
    simp only [packs,Vector.getElem_ofFn]
    rw [deferredPack_eq]
    apply (edgeInput G D pos ps p e).packing.cost.trans
    exact (Nat.mul_le_mul_left 3 (turns_le G D ps p pos e)).trans_eq (by dsimp [C];ring)
  have greedy : matched ≤ (12*C+6)*E :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => each e)).trans_eq (by simp [E,Nat.mul_comm])
  have enum : all.ops=8*(E+1)^2+8*(E+1)*((∑ e,size e)+1) := rfl
  change all.ops+48*(C+1)*(E+1)+matched≤128*(C+1)*(E+1)^2
  rw [enum]
  have b := Nat.mul_le_mul_left (8*(E+1)) (Nat.add_le_add_right f 1)
  nlinarith only [b,greedy,Nat.zero_le (C*E^2),Nat.zero_le (C*E),Nat.zero_le (E^2),Nat.zero_le E,Nat.zero_le C]

def sharedTable (pos : 0<D) (num : Axis G → ℕ) (numEq : num=numerator G (ReserveCore.tails D ps))
    (bits : Fin G.nE → Fin 2) (bitsEq : bits=p) : Work (SharedTable G D ps p pos) :=
  (buildSharedTable G D ps p pos num numEq bits bitsEq).val

theorem sharedTable_work (pos : 0<D) (num : Axis G → ℕ) (numEq : num=numerator G (ReserveCore.tails D ps))
    (bits : Fin G.nE→Fin 2) (bitsEq : bits=p) :
    (sharedTable G D ps p pos num numEq bits bitsEq).ops≤128*(LaneClass.count n m+1)*(G.nE+1)^2 :=
  (buildSharedTable G D ps p pos num numEq bits bitsEq).property

theorem SharedTable.flow_scan {pos : 0<D} (a : SharedTable G D ps p pos) (s : Slots G D ps p) :
    (a.turns[s.1.val]).length≤4*LaneClass.count n m+2 := by rw [a.turns_eq];exact turns_le .. 

end Multiflow.DoubleClique.GeneratorChannels
