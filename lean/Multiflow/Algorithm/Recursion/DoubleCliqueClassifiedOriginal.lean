import Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedWarmBridge
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliquePhysicalUnitPiece
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalSharpPhases
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongSparseSpectrum

/-! Sharp physical counts from an original input and a reached-center
classification. Each generator is solved once by the terminating mixed
bridge driver. The original LP, sparse reduction, path reads, and writes
return their observed costs beside the same certificate. -/
namespace Multiflow.DoubleClique.ClassifiedOriginal
open Island CapacityRays GeneratorChannels GeneratorAssembly CapacityReduction SparseCapacityReduction
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
variable {n m p k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {l : Fin G.nE→ℝ}

structure Charges where
  initialOps : ℕ := 0
  prepareOps : ℕ := 0
  generatorPrepOps : ℕ := 0
  unitOps : ℕ := 0
  originalReadOps : ℕ := 0
  switchOps : ℕ := 0
  outputOps : ℕ := 0
  doublingOps : ℕ := 0

structure Report (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) extends Charges where
  answer : GridReweight.Output G c k

def Charges.ops (r : Charges) := r.initialOps+r.prepareOps+r.generatorPrepOps+r.unitOps+r.originalReadOps+r.switchOps+r.outputOps+r.doublingOps

/-- A physical unit solver returns its own observed arithmetic charge
together with the half-grid path counts. -/
abbrev UnitMethod (n m : ℕ) := (H : Network n m) → (d : Fin H.nE→ℕ) →
  UnitFour H d → AlgorithmArithmeticSparse.Work (Island.ForkGridPhase.Answer H d 2)

private def unitSolver (solve : UnitMethod n m) : FourSolver n m 2 := fun H d normal =>
  let r := solve H d normal
  ⟨r.value,0,0,r.ops⟩

private def pieceWith (solve : UnitMethod n m)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) : Report G g.capacity 2 :=
  let physical := physicalUnitPieceWith (by decide : 0<2) (unitSolver solve) g adm
  {answer:=physical.answer,unitOps:=physical.finishOps,originalReadOps:=physical.originalReadOps,
   switchOps:=physical.switchOps,generatorPrepOps:=physical.prepOps}

@[noinline] private def assembleWith (solve : UnitMethod n m)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) : Report G c 2 := by
  let reports := r.pieces.map fun w =>
    let a := pieceWith solve w.piece adm
    (w.copies,a.answer.val,a.unitOps,a.originalReadOps,a.switchOps,a.generatorPrepOps)
  let written := WeightedOutput.join (fun w => w.1) (fun w => w.2.1) reports
  let method : FrameSolver.PieceMethod G l 2 := fun g => (pieceWith solve g adm).answer
  have same : reports.flatMap (fun w => multiply w.1 w.2.1) = r.solve method := by
    simp [reports,ConeRun.solve,List.flatMap_map,method]
  have ok := (r.solve_correct method adm (by decide : 0<2)).1
  have found := (WeightedOutput.join_spec (fun w => w.1) (fun w => w.2.1) reports).1
  exact {
    answer := ⟨written.1,found.symm ▸ RawPaths.positiveCounts_optimal (same.symm ▸ ok),grid_interpret 2 (by decide) _⟩
    unitOps := (reports.map (fun w => w.2.2.1)).sum
    originalReadOps := (reports.map (fun w => w.2.2.2.1)).sum
    switchOps := (reports.map (fun w => w.2.2.2.2.1)).sum
    generatorPrepOps := (reports.map (fun w => w.2.2.2.2.2)).sum
    outputOps := written.2 }

/-- Solve the original integral inner-Eulerian capacities on the half grid. -/
def eulerWith (solve : UnitMethod n m)
    (G : Network n m) (c : Fin G.nE→ℕ) (even : InnerEuler G c) : Report G c 2 :=
  let cert := StrongBackendDispatch.certified G c
  let check := GridReweight.attempt (by decide : 0<2) c cert.value.val cert.value.property
  let opening := cert.ops+check.ops
  match check.value with
  | some answer => {answer:=answer,initialOps:=opening}
  | none =>
    let a := initial G cert.value.val
    have valid := check_initial G c _ cert.value.property
    let P := prepareCone c even a valid
    let r := assembleWith (S:=P.setup.value) solve P.generators (admissible a valid)
    {r with initialOps:=opening,prepareOps:=P.ops}

/-- Solve the original arbitrary capacities on the quarter grid by one
physical doubling pass, sharing the returned path list. -/
def generalWith (solve : UnitMethod n m)
    (G : Network n m) (c : Fin G.nE→ℕ) : Report G c 4 := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have eq : d=doubleCapacity (G:=G) c := StrongSparseSpectrum.doubledTable_eq c
  let r := eulerWith solve G d (eq.symm ▸ innerEuler_doubleCapacity c)
  exact ⟨{r.toCharges with doublingOps:=G.nE},⟨r.answer.val,
    from_doubled 2 (by decide) c r.answer.val (eq ▸ r.answer.property.1)⟩⟩

def euler (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (G : Network n m) (c : Fin G.nE→ℕ) (even : InnerEuler G c) : Report G c 2 :=
  eulerWith (ClassifiedWarmBridge.solve hn hm classify) G c even

def general (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (G : Network n m) (c : Fin G.nE→ℕ) : Report G c 4 :=
  generalWith (ClassifiedWarmBridge.solve hn hm classify) G c

end Multiflow.DoubleClique.ClassifiedOriginal
