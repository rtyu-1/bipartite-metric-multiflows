import Multiflow.Algorithm.CapacityDecomposition.DoubleCliquePhysicalUnitPiece
import Multiflow.Algorithm.Certificates.DoubleCliqueSharpUnitMethod
import Multiflow.Algorithm.Certificates.DoubleCliqueWeightedOutput
import Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction

/-! Assemble the sharp original-edge solution and the counters from the same
physical unit-graph calls. The reported charges cover preparation, fork and
color pricing, and their inverse path reads. -/
namespace Multiflow.DoubleClique.ConeTagGrid
open Island CapacityRays GeneratorChannels GeneratorAssembly CapacityReduction SparseCapacityReduction
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
variable {n m k p : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

structure Report (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) where
  answer : {ps : Counts G // Optimal G c (interpret k ps) ∧ OnGrid k (interpret k ps)}
  prepareOps : ℕ
  scanOps : ℕ
  readOps : ℕ
  originalReadOps : ℕ
  finishOps : ℕ
  outputOps : ℕ
  switchOps : ℕ

private def pieceSpec (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) : Report G g.capacity k := by
  let pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  let tail := ReserveCore.tails g.den g.paths
  if zero : RawPaths.rewardUnits tail = 0 then
    have best : Optimal G g.residual (interpret k ([] : Counts G)) := by
      refine ⟨⟨by simp [interpret],by simp [interpret,load]⟩, fun F fit => ?_⟩
      have h := (g.residual_spec adm).1.2 F fit
      rw [RawPaths.value_interpret,zero,Nat.cast_zero,zero_div] at h
      simpa [interpret,value] using h
    exact ⟨⟨ReserveCore.restore g.den k g.paths [],ReserveCore.restore_correct pos hk
      (g.optimal adm).1 g.parity (fun _ => rfl) best⟩,0,0,0,0,0,0,0⟩
  else
    let rows := unitRows g
    let H := FourGraph G g rows
    let d := FourCap G g rows
    have four := (piece_four_spec g adm).1
    let child := SharpUnitMethod.run hn hm hk leaf H d four
    have start := forwardCounts_spec G g.den g.paths g.parity pos
    let original := physicalPieceRead g adm hk rows child.answer start.1 start.2.2
    exact ⟨original.1,
      0,child.scanOps,child.readOps,original.2,child.finishOps,0,0⟩

def piece (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) : Report G g.capacity k :=
  let r := physicalUnitPiece hn hm hk method g adm
  ⟨r.answer,0,r.scanOps,r.readOps,r.originalReadOps,r.finishOps,0,r.switchOps⟩

/-- Replacing the old functional graph by one materialized table preserves
the physical rows and every previously recorded arithmetic charge. -/
theorem piece_eq (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (method : SharpUnitMethod.Method hn hm k)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    piece hn hm hk method g adm = {pieceSpec hn hm hk method g adm with
      switchOps := (physicalUnitPiece hn hm hk method g adm).switchOps} := by
  by_cases z : RawPaths.rewardUnits (ReserveCore.tails g.den g.paths)=0
  · obtain ⟨a,h⟩ := physicalUnitPiece_closed hn hm hk method g adm z
    simp only [piece,pieceSpec,dif_pos z,Report.mk.injEq,Subtype.ext_iff]
    simp only [Prod.mk.injEq] at h
    simp_all only [and_self,true_and,and_true]
  · obtain ⟨a,h⟩ := physicalUnitPiece_live hn hm hk method g adm z
    simp only [piece,pieceSpec,dif_neg z,Report.mk.injEq]
    simp only [Prod.mk.injEq] at h
    simp_all only [and_self,true_and,and_true]

/-- Keep the compressed coefficient beside its one solved child. -/
def entries (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :=
  r.pieces.map fun w =>
    let out := piece hn hm hk leaf w.piece adm
    (w.copies,out.answer.val,out.scanOps,out.readOps,out.originalReadOps,out.finishOps,out.switchOps)

@[noinline] def assemble (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) : Report G c k := by
  let table := entries hn hm hk leaf r adm
  let raw := table.flatMap fun w => multiply w.1 w.2.1
  let written := WeightedOutput.join (fun w => w.1) (fun w => w.2.1) table
  have written_eq : written.1=RawPaths.positiveCounts raw := (WeightedOutput.join_spec _ _ table).1
  let method : FrameSolver.PieceMethod G l k := fun g => (piece hn hm hk leaf g adm).answer
  have eq : raw = r.solve method := by simp [raw,table,entries,ConeRun.solve,List.flatMap_map,method]
  have valid := (r.solve_correct method adm hk).1
  exact ⟨⟨written.1,written_eq.symm ▸ RawPaths.positiveCounts_optimal (eq.symm ▸ valid),
      grid_interpret k hk _⟩,0,(table.map (fun w => w.2.2.1)).sum,(table.map (fun w => w.2.2.2.1)).sum,
      (table.map (fun w => w.2.2.2.2.1)).sum,(table.map (fun w => w.2.2.2.2.2.1)).sum,written.2,(table.map (fun w => w.2.2.2.2.2.2)).sum⟩

@[noinline] def fromPrepared (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    (P : PreparedCone G c l) (adm : Admissible G l) : Report G c k :=
  let result := assemble (S:=P.setup.value) hn hm hk leaf P.generators adm
  {result with prepareOps := P.ops}

def solveEuler (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) (a : Fractional G) (ok : a.check c=true) : Report G c k :=
  fromPrepared hn hm hk leaf (prepareCone c eu a ok) (admissible a ok)

end Multiflow.DoubleClique.ConeTagGrid
