import Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueConeOutputRows

/-! Original-input costs incurred before and after the actual recursive unit solves. -/
namespace Multiflow.DoubleClique.ClassifiedOriginal
open Island CapacityRays GeneratorChannels CapacityReduction SparseCapacityReduction RawPaths
open GeneratorAssembly hiding assemble
open private bounded_rows copied_positive from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueConeOutputRows
open private readCompressedCounts_eq from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
open private pieceWith unitSolver assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
variable {n m p k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {l : Fin G.nE→ℝ}

private theorem piece_external (solve : UnitMethod n m)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    let r := pieceWith solve g adm
    r.originalReadOps≤ConeReadVolume.pieceBudget G 2 ∧ r.answer.val.length≤ConeTagGrid.outputBudget G 2 := by
  let solver := unitSolver solve
  let hk : 0<2 := by decide
  let pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  let a := physicalUnitPieceWith hk solver g adm
  change a.originalReadOps≤_ ∧ a.answer.val.length≤_
  have paths : g.paths.length≤G.nE := by simpa [GeneratorCore.Piece.paths,GeneratorCore.counts] using
    (CapacityRays.stock_count g.rays).trans g.sparse
  by_cases z : rewardUnits (ReserveCore.tails g.den g.paths)=0
  · obtain ⟨out,fees⟩ := physicalUnitPieceWith_closed hk solver g adm z
    have zero : a.originalReadOps=0 := congrArg (fun s => s.2.2.1) fees
    rw [zero,show a.answer.val=_ from out]
    simpa [ReserveCore.restore,ReserveCore.whole,multiply,ConeTagGrid.outputBudget] using
      paths.trans (Nat.le_add_right G.nE (2*(G.nE*(G.nE+1))))
  · let rows := unitRows g
    let child := solver _ _ (piece_four_spec g adm).1
    let start := forwardCounts_spec G g.den g.paths g.parity pos
    let old := physicalPieceRead g adm hk rows child.answer start.1 start.2.2
    let back := StockLanes.recoverCompact _ rows (positiveCounts child.answer.val)
    let ps := positiveCounts back
    obtain ⟨out,fees⟩ := physicalUnitPieceWith_live hk solver g adm z
    have fee : a.originalReadOps=old.2 := congrArg (fun s => s.2.2.1) fees
    constructor
    · rw [fee]; exact physicalPieceRead_work g adm hk rows child.answer start.1 start.2.2
    · rw [show a.answer=old.1 from out]
      have ok := StockLanes.recoverCompact_optimal _ rows g.den pos (piece_compressed_euler G g adm)
        (unitRows_optimal g adm) (positiveCounts child.answer.val) (positiveCounts_optimal child.answer.property)
      have fit := (readCompressed_feasible G g.den g.paths g.parity pos ps (positiveCounts_optimal ok.1).1).1
      have positive : ∀ z∈readCompressedCounts G g.den g.paths g.parity ps,0<z.2 := by
        rw [readCompressedCounts_eq]
        exact copied_positive _ _ (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
      have tail := bounded_rows g adm hk _ positive fit
      change (ReserveCore.restore g.den 2 g.paths (readCompressedCounts G g.den g.paths g.parity ps)).length≤_
      simpa [ConeTagGrid.outputBudget,ReserveCore.restore,ReserveCore.whole,multiply] using Nat.add_le_add paths tail

theorem assembleWith_external (solve : UnitMethod n m)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    let a := assembleWith solve r adm
    let s := 1+G.nV+G.nE
    let N := inputSize G
    a.originalReadOps≤64*3*s^3*(1+Nat.clog 2 s) ∧ a.outputOps≤2*G.nE*ConeTagGrid.outputBudget G 2 ∧
    a.switchOps≤switchCoefficient 2*N^4*(1+Nat.clog 2 N)^10 := by
  let fee := fun w : WeightedPiece S => (pieceWith solve w.piece adm).originalReadOps
  let paths := fun w : WeightedPiece S => (pieceWith solve w.piece adm).answer.val
  have bound (xs : List (WeightedPiece S)) :
      (xs.map fee).sum ≤ xs.length*ConeReadVolume.pieceBudget G 2 ∧
      (xs.flatMap fun w => multiply w.copies (paths w)).length ≤ xs.length*ConeTagGrid.outputBudget G 2 := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      obtain ⟨f,sz⟩ := piece_external solve w.piece adm
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,List.flatMap_cons,List.length_append,multiply,List.length_map]
      exact ⟨(Nat.add_le_add f ih.1).trans_eq (Nat.add_comm ..),(Nat.add_le_add sz ih.2).trans_eq (Nat.add_comm ..)⟩
  obtain ⟨f,sz⟩ := bound r.pieces
  constructor
  · simpa only [assembleWith,List.map_map,Function.comp_def,fee] using
      f.trans ((Nat.mul_le_mul_right _ (r.size S)).trans (ConeReadVolume.total_piece_budget G 2))
  constructor
  · simp only [assembleWith,WeightedOutput.join_spec,List.flatMap_map,Function.comp_def]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (sz.trans (Nat.mul_le_mul_right _ (r.size S)))
  · simpa only [assembleWith,pieceWith,List.map_map,Function.comp_def] using
      switch_cone_with_bound (by decide : 0<2) (unitSolver solve) r adm

theorem assembleWith_generator_prep (solve : UnitMethod n m)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) (height : S.f.d≤2^(G.nE*(1+Nat.clog 2 G.nE))) :
    let N := inputSize G
    (assembleWith solve r adm).generatorPrepOps≤prepCoefficient*N^4*(1+Nat.clog 2 N)^3 := by
  simpa only [assembleWith,pieceWith,List.map_map,Function.comp_def] using
    prep_cone_bound (by decide : 0<2) (unitSolver solve) r adm height

def overheadCoefficient := 161000000000000000210+161000000000041001213+192+6+switchCoefficient 2+prepCoefficient

def overheadBudget (G : Network n m) :=
  let s := 3+G.nV+G.nE
  overheadCoefficient*(s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^11)+32

/-- The only unsummed part of the original Eulerian bound is the actual
recursive charge for the normalized generators. -/
theorem eulerWith_work (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m)
    (G : Network n m) (c : Fin G.nE→ℕ) (eu : InnerEuler G c) :
    let r := eulerWith solve G c eu
    r.toCharges.ops ≤ r.unitOps+overheadBudget G := by
  let cert := StrongBackendDispatch.certified G c
  let check := GridReweight.attempt (by decide : 0<2) c cert.value.val cert.value.property
  let a := initial G cert.value.val
  have ok := check_initial G c _ cert.value.property
  let P := prepareCone c eu a ok
  let t := assembleWith (S:=P.setup.value) solve P.generators (admissible a ok)
  let s := 3+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let W := s^4*(s.sqrt+1)*L^11
  let first := 161000000000000000210
  let init := 161000000000041001213
  have sp : 0<s := by dsimp [s];omega
  have lp : 0<L := by dsimp [L];omega
  have raised : s^4*(s.sqrt+1)*L^6≤W := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (by decide))
  have early := GridReweight.original_work (by omega : 0<n) (by omega : 0<m) (by decide : 0<2) G c
  change cert.ops+check.ops≤first*s^4*(s.sqrt+1)*L^6+16 at early
  have start := initial_positive_cone_work (by omega : 0<n) (by omega : 0<m) c eu
  change cert.ops+P.ops≤ init*s^4*(s.sqrt+1)*L^6+16 at start
  have opening : cert.ops+check.ops≤first*W+16 := early.trans (by
    rw [show first*s^4*(s.sqrt+1)*L^6=first*(s^4*(s.sqrt+1)*L^6) by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ raised) 16)
  have prepare : P.ops≤ init*W+16 := (Nat.le_add_left _ _).trans (start.trans (by
    rw [show init*s^4*(s.sqrt+1)*L^6=init*(s^4*(s.sqrt+1)*L^6) by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ raised) 16))
  obtain ⟨read,out,switches⟩ := assembleWith_external (S:=P.setup.value) solve P.generators (admissible a ok)
  have tiny : 1+G.nV+G.nE≤s := by dsimp [s];omega
  have nfit : inputSize G≤s := by dsimp [s,inputSize];omega
  have cube : s^3≤s^4*(s.sqrt+1) := (Nat.pow_le_pow_right sp (by decide : 3≤4)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have high : L≤L^11 := by simpa only [pow_one] using Nat.pow_le_pow_right lp (by decide : 1≤11)
  have dim : (1+G.nV+G.nE)^3≤s^4*(s.sqrt+1) := (Nat.pow_le_pow_left tiny 3).trans cube
  have logread : 1+Nat.clog 2 (1+G.nV+G.nE)≤L^11 := (Nat.add_le_add_left (Nat.clog_mono_right 2 tiny) 1).trans high
  have readFee : t.originalReadOps≤192*W := read.trans (by
    rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul dim logread))
  have e : G.nE≤s := by dsimp [s];omega
  have es : G.nE+1≤s := by dsimp [s];omega
  have ee : s≤s^2 := by simpa only [pow_one] using Nat.pow_le_pow_right sp (by decide : 1≤2)
  have rows : ConeTagGrid.outputBudget G 2≤3*s^2 := by
    unfold ConeTagGrid.outputBudget
    have b := Nat.add_le_add (e.trans ee) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul e es))
    nlinarith only [b]
  have outFee : t.outputOps≤6*W := out.trans (by
    have cost := Nat.mul_le_mul (Nat.mul_le_mul_left 2 e) rows
    have top : s^3≤W := cube.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ lp))
    nlinarith only [cost,Nat.mul_le_mul_left 6 top])
  have logsw : (1+Nat.clog 2 (inputSize G))^10≤L^11 :=
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 nfit) 1) 10).trans (Nat.pow_le_pow_right lp (by decide))
  have switchFee : t.switchOps≤switchCoefficient 2*W := switches.trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.pow_le_pow_left nfit 4).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) logsw))
  have gen := assembleWith_generator_prep (S:=P.setup.value) solve P.generators (admissible a ok)
    (CapacityReduction.frameReport_modulus c eu a ok)
  have logprep : (1+Nat.clog 2 (inputSize G))^3≤L^11 :=
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 nfit) 1) 3).trans (Nat.pow_le_pow_right lp (by decide))
  have genFee : t.generatorPrepOps≤prepCoefficient*W := gen.trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.pow_le_pow_left nfit 4).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) logprep))
  change _ ≤ _+overheadBudget G
  rw [show overheadBudget G=first*W+init*W+192*W+6*W+switchCoefficient 2*W+prepCoefficient*W+32 by
    dsimp only [overheadBudget,overheadCoefficient,first,init,W,s,L];ring]
  unfold eulerWith
  dsimp only
  split
  · change cert.ops+check.ops+0+0+0+0+0+0+0≤0+_;omega
  · change cert.ops+check.ops+P.ops+t.generatorPrepOps+t.unitOps+t.originalReadOps+t.switchOps+t.outputOps+0≤t.unitOps+_;omega

/-- Doubling the capacities adds exactly one operation per original edge. -/
theorem generalWith_work (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m)
    (G : Network n m) (c : Fin G.nE→ℕ) :
    let r := generalWith solve G c
    r.toCharges.ops ≤ r.unitOps+overheadBudget G+G.nE := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  let even := (StrongSparseSpectrum.doubledTable_eq c).symm ▸ innerEuler_doubleCapacity c
  let r := eulerWith solve G d even
  have h : r.toCharges.ops≤r.unitOps+overheadBudget G := eulerWith_work hn hm solve G d even
  unfold Charges.ops at h
  change r.initialOps+r.prepareOps+r.generatorPrepOps+r.unitOps+r.originalReadOps+r.switchOps+r.outputOps+G.nE≤r.unitOps+overheadBudget G+G.nE
  omega

theorem assemble_external (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    let a := assembleWith (ClassifiedWarmBridge.solve hn hm classify) r adm
    let s := 1+G.nV+G.nE
    let N := inputSize G
    a.originalReadOps≤64*3*s^3*(1+Nat.clog 2 s) ∧ a.outputOps≤2*G.nE*ConeTagGrid.outputBudget G 2 ∧
    a.switchOps≤switchCoefficient 2*N^4*(1+Nat.clog 2 N)^10 :=
  assembleWith_external (ClassifiedWarmBridge.solve hn hm classify) r adm

theorem assemble_generator_prep (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) (height : S.f.d≤2^(G.nE*(1+Nat.clog 2 G.nE))) :
    let N := inputSize G
    (assembleWith (ClassifiedWarmBridge.solve hn hm classify) r adm).generatorPrepOps≤prepCoefficient*N^4*(1+Nat.clog 2 N)^3 :=
  assembleWith_generator_prep (ClassifiedWarmBridge.solve hn hm classify) r adm height

theorem euler_work (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (G : Network n m) (c : Fin G.nE→ℕ) (eu : InnerEuler G c) :
    let r := euler hn hm classify G c eu
    r.toCharges.ops ≤ r.unitOps+overheadBudget G :=
  eulerWith_work (by omega) (by omega) (ClassifiedWarmBridge.solve hn hm classify) G c eu

theorem general_work (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (G : Network n m) (c : Fin G.nE→ℕ) :
    let r := general hn hm classify G c
    r.toCharges.ops ≤ r.unitOps+overheadBudget G+G.nE :=
  generalWith_work (by omega) (by omega) (ClassifiedWarmBridge.solve hn hm classify) G c

end Multiflow.DoubleClique.ClassifiedOriginal
