import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPoleUnit
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedSolveWork

/-! Prepare each positive generator once, solve its live unit residual on the
integral grid, and join the resulting counts at their original multiplicities. -/
namespace Multiflow.DoubleClique.RoundedTwoPole
open Island CapacityRays GeneratorChannels GeneratorAssembly CapacityReduction SparseCapacityReduction RawPaths
open AlgorithmArithmeticSparse (Work)
open private readCompressedCounts_eq from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
open private bounded_rows copied_positive from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueConeOutputRows
open private join_rows from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorReturnedRows
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
variable {r q : ℕ} [NeZero r] {G : Network 2 r} {c : Fin G.nE→ℕ} {l : Fin G.nE→ℝ}

private abbrev piece (g : GeneratorCore.Piece G l) (adm : Admissible G l) :=
  physicalUnitPieceWith (by decide : 0<1) RoundedTwoPoleUnit.solver g adm

private theorem piece_reads (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    let a := piece g adm
    a.originalReadOps≤ConeReadVolume.pieceBudget G 1 ∧ a.answer.val.length≤ConeTagGrid.outputBudget G 1 ∧
      a.scanOps=0 ∧ a.readOps=0 := by
  let solver := RoundedTwoPoleUnit.solver (r:=r)
  let hk : 0<1 := by decide
  let pos := GeneratorCore.commonDen_pos (CapacityRays.rationalStock g.rays)
  let a := piece g adm
  have paths : g.paths.length≤G.nE := by simpa [GeneratorCore.Piece.paths,GeneratorCore.counts] using
    (CapacityRays.stock_count g.rays).trans g.sparse
  by_cases z : rewardUnits (ReserveCore.tails g.den g.paths)=0
  · obtain ⟨out,fees⟩ := physicalUnitPieceWith_closed hk solver g adm z
    have zero : a.originalReadOps=0 := congrArg (fun s => s.2.2.1) fees
    refine ⟨zero.le.trans (Nat.zero_le _),?_,congrArg Prod.fst fees,congrArg (fun s => s.2.1) fees⟩
    rw [show a.answer.val=_ from out]
    simpa [ReserveCore.restore,ReserveCore.whole,multiply,ConeTagGrid.outputBudget] using
      paths.trans (Nat.le_add_right G.nE (1*(G.nE*(G.nE+1))))
  · let rows := unitRows g
    let child := solver _ _ (piece_four_spec g adm).1
    let start := forwardCounts_spec G g.den g.paths g.parity pos
    let old := physicalPieceRead g adm hk rows child.answer start.1 start.2.2
    let ps := positiveCounts (StockLanes.recoverCompact _ rows (positiveCounts child.answer.val))
    obtain ⟨out,fees⟩ := physicalUnitPieceWith_live hk solver g adm z
    have count : a.originalReadOps=old.2 := congrArg (fun s => s.2.2.1) fees
    refine ⟨count.le.trans (physicalPieceRead_work g adm hk rows child.answer start.1 start.2.2),?_,
      congrArg Prod.fst fees,congrArg (fun s => s.2.1) fees⟩
    rw [show a.answer=old.1 from out]
    have ok := StockLanes.recoverCompact_optimal _ rows g.den pos (piece_compressed_euler G g adm)
      (unitRows_optimal g adm) (positiveCounts child.answer.val) (positiveCounts_optimal child.answer.property)
    have fit := (readCompressed_feasible G g.den g.paths g.parity pos ps (positiveCounts_optimal ok.1).1).1
    have positive : ∀z∈readCompressedCounts G g.den g.paths g.parity ps,0<z.2 := by
      rw [readCompressedCounts_eq]
      exact copied_positive _ _ (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    have tail := bounded_rows g adm hk _ positive fit
    change (ReserveCore.restore g.den 1 g.paths (readCompressedCounts G g.den g.paths g.parity ps)).length≤_
    simpa [ConeTagGrid.outputBudget,ReserveCore.restore,ReserveCore.whole,multiply] using Nat.add_le_add paths tail

structure Entry (G : Network 2 r) where
  copies : ℕ
  paths : Counts G
  unit : ℕ
  read : ℕ
  switch : ℕ
  prep : ℕ

def entries {S : Start G c l q} (run : ConeRun S) (adm : Admissible G l) : List (Entry G) :=
  run.pieces.map fun w =>
    let out := piece w.piece adm
    ⟨w.copies,out.answer.val,out.finishOps,out.originalReadOps,out.switchOps,out.prepOps⟩

@[noinline] def assemble {S : Start G c l q} (run : ConeRun S) (adm : Admissible G l) :
    ClassifiedOriginal.Report G c 1 := by
  let table := entries run adm
  let written := WeightedOutput.join Entry.copies Entry.paths table
  let method : FrameSolver.PieceMethod G l 1 := fun g => (piece g adm).answer
  have same : table.flatMap (fun w => multiply w.copies w.paths)=run.solve method := by
    simp only [table,entries,List.flatMap_map,Function.comp_def,ConeRun.solve,method]
  have optimal := (run.solve_correct method adm (by decide : 0<1)).1
  have eq := (WeightedOutput.join_spec Entry.copies Entry.paths table).1
  exact { answer := ⟨written.1,eq.symm ▸ RawPaths.positiveCounts_optimal (same.symm ▸ optimal),
            grid_interpret 1 (by decide) _⟩
          unitOps := (table.map Entry.unit).sum
          originalReadOps := (table.map Entry.read).sum
          switchOps := (table.map Entry.switch).sum
          generatorPrepOps := (table.map Entry.prep).sum
          outputOps := written.2 }

theorem assemble_rows {S : Start G c l q} (run : ConeRun S) (adm : Admissible G l) :
    (assemble run adm).answer.val.length≤3*G.nE^2 := by
  let table := entries run adm
  have joined := join_rows table Entry.copies Entry.paths (3*G.nE) (by
    intro entry h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact GeneratorReturnedRows.physical_rows w.piece adm (by decide : 0<1) RoundedTwoPoleUnit.solver)
  have num : table.length≤G.nE := by simpa only [table,entries,List.length_map] using run.size S
  exact joined.trans ((Nat.mul_le_mul_right _ num).trans_eq (by ring))

private theorem aggregate_reads {S : Start G c l q} (run : ConeRun S) (adm : Admissible G l) :
    let s := 1+G.nV+G.nE
    let a := assemble run adm
    a.originalReadOps≤128*s^3*(1+Nat.clog 2 s) ∧ a.outputOps≤2*G.nE*ConeTagGrid.outputBudget G 1 := by
  let table := entries run adm
  have caps (e : Entry G) (h : e∈table) : e.read≤ConeReadVolume.pieceBudget G 1 ∧
      e.paths.length≤ConeTagGrid.outputBudget G 1 := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact ⟨(piece_reads w.piece adm).1,(piece_reads w.piece adm).2.1⟩
  have sum (xs : List (Entry G)) (sub : ∀ e∈xs,e∈table) :
      (xs.map Entry.read).sum≤xs.length*ConeReadVolume.pieceBudget G 1 ∧
      (xs.flatMap (fun e => multiply e.copies e.paths)).length≤xs.length*ConeTagGrid.outputBudget G 1 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have top := caps x (sub x List.mem_cons_self)
      have rec := ih fun e h => sub e (List.mem_cons_of_mem _ h)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,List.flatMap_cons,List.length_append,
        multiply,List.length_map]
      exact ⟨(Nat.add_le_add top.1 rec.1).trans_eq (Nat.add_comm ..),(Nat.add_le_add top.2 rec.2).trans_eq (Nat.add_comm ..)⟩
  obtain ⟨read,out⟩ := sum table (fun _ h => h)
  have num : table.length≤G.nE := by simpa only [table,entries,List.length_map] using run.size S
  refine ⟨read.trans ((Nat.mul_le_mul_right _ num).trans (ConeReadVolume.total_piece_budget G 1)),?_⟩
  change (WeightedOutput.join Entry.copies Entry.paths table).2≤_
  rw [(WeightedOutput.join_spec Entry.copies Entry.paths table).2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (out.trans (Nat.mul_le_mul_right _ num))

def scale (G : Network 2 r) :=
  let N := inputSize G
  N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^13

def coneCoefficient := GeneratorUnitRate.coefficient RoundedTwoPoleUnit.coefficient 6 + switchCoefficient 1 +
  prepCoefficient + 128 + 4

private theorem amount {S : Start G c l q} (run : ConeRun S) (adm : Admissible G l)
    (height : S.f.d≤2^(G.nE*(1+Nat.clog 2 G.nE))) :
    (assemble run adm).toCharges.ops≤coneCoefficient*scale G := by
  let a := assemble run adm
  let N := inputSize G
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 N
  have fit : s≤N := by dsimp [N,s,inputSize];omega
  have pos : 0<N := by dsimp [N,inputSize];omega
  have lp : 0<L := by dsimp [L];omega
  have log : 1+Nat.clog 2 s≤L := Nat.add_le_add_left (Nat.clog_mono_right 2 fit) 1
  have grow {i j : ℕ} (hi : i≤4) (hj : j≤13) : N^i*L^j≤scale G :=
    Nat.mul_le_mul ((Nat.pow_le_pow_right pos hi).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      (Nat.pow_le_pow_right lp hj)
  have unit : a.unitOps≤GeneratorUnitRate.coefficient RoundedTwoPoleUnit.coefficient 6*scale G := by
    simpa only [a,assemble,entries,List.map_map,Function.comp_def,scale,Nat.mul_assoc]
      using RoundedTwoPoleUnit.generator_work run adm
  have sw : a.switchOps≤switchCoefficient 1*scale G := by
    have eq := switch_cone_with_bound (by decide : 0<1) RoundedTwoPoleUnit.solver run adm
    have raw : a.switchOps≤switchCoefficient 1*N^4*L^10 := by
      simpa only [a,assemble,entries,List.map_map,Function.comp_def] using eq
    exact raw.trans ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (grow (by decide) (by decide))))
  have prep : a.generatorPrepOps≤prepCoefficient*scale G := by
    have eq := prep_cone_bound (by decide : 0<1) RoundedTwoPoleUnit.solver run adm height
    have raw : a.generatorPrepOps≤prepCoefficient*N^4*L^3 := by
      simpa only [a,assemble,entries,List.map_map,Function.comp_def] using eq
    exact raw.trans ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (grow (by decide) (by decide))))
  have fs := aggregate_reads run adm
  have read : a.originalReadOps≤128*scale G := by
    have b := Nat.mul_le_mul (Nat.pow_le_pow_left fit 3) log
    exact fs.1.trans ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (b.trans (by simpa using grow (i:=3) (j:=1) (by decide) (by decide)))))
  have e : G.nE≤N := by dsimp [N,inputSize];omega
  have ep : G.nE+1≤N := by dsimp [N,inputSize];omega
  have paths : ConeTagGrid.outputBudget G 1≤2*N^2 := by
    have a := Nat.mul_le_mul e ep
    have b := e.trans (Nat.le_self_pow (by decide : 2≠0) N)
    dsimp [ConeTagGrid.outputBudget]
    nlinarith only [a,b]
  have output : a.outputOps≤4*scale G := by
    have b := Nat.mul_le_mul (Nat.mul_le_mul_left 2 e) paths
    have cube : N^3≤scale G := by simpa using grow (i:=3) (j:=0) (by decide) (by decide)
    exact fs.2.trans (b.trans ((by ring : 2*N*(2*N^2)=4*N^3).le.trans (Nat.mul_le_mul_left _ cube)))
  change 0+0+a.generatorPrepOps+a.unitOps+a.originalReadOps+a.switchOps+a.outputOps+0≤_
  simp only [coneCoefficient,Nat.add_mul]
  omega

end Multiflow.DoubleClique.RoundedTwoPole
