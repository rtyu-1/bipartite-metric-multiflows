import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorRootBits
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedSolveWork

/-! Instrument the large-arity backend inside the original solver. A fee may
depend on the complete submitted network and capacities. Measured unit work
increases once for every occurrence, including repeated generator children. -/
namespace Multiflow.DoubleClique.GeneratorRootBits
open Island Island.EdgePriceQuery CapacityRays CapacityReduction SparseCapacityReduction GeneratorChannels
open GeneratorAssembly ClassifiedOriginal RawPaths
open private unitSolver pieceWith assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private indexed_eq from Multiflow.Algorithm.Recursion.DoubleCliquePositiveArity
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
variable {n m p : ℕ} {G : Network n m} {l : Fin G.nE→ℝ} {c : Fin G.nE→ℕ}

/-- Charge the actual call to the large solver on its submitted graph. -/
def observe (backend : PositiveArity.Large) (fee : RootCall→ℕ) : PositiveArity.Large :=
  fun {_ _} ha hb J d norm =>
    let result := backend ha hb J d norm
    ⟨result.value,result.ops+fee ⟨_,_,ha,hb,J,d,norm⟩⟩

private theorem pad_meter (hn : 0<n) (hm : 0<m) (H : Network n m) (d : Fin H.nE→ℕ) (normal : UnitFour H d)
    (backend : PositiveArity.Large) (fee : RootCall→ℕ) :
    let plain := PositiveArity.unit hn hm (@backend) H d normal
    let metered := PositiveArity.unit hn hm (observe (@backend) fee) H d normal
    metered.value=plain.value ∧ metered.ops=plain.ops+fee (dispatch hn hm H d normal) := by
  by_cases wide : 3≤n ∧ 3≤m
  · simp only [PositiveArity.unit,dispatch,dif_pos wide,observe,true_and]
  · simp only [PositiveArity.unit,dispatch,dif_neg wide,indexed_eq,observe,true_and]
    omega

private theorem piece_meter (hn : 0<n) (hm : 0<m) (v : GeneratorCore.Piece G l) (adm : Admissible G l)
    (backend : PositiveArity.Large) (fee : RootCall→ℕ) :
    let unit := PositiveArity.unit hn hm (@backend)
    let charged := PositiveArity.unit hn hm (observe (@backend) fee)
    (pieceWith charged v adm).unitOps=(pieceWith unit v adm).unitOps+
      ((pieceCall hn hm v adm).toList.map fee).sum := by
  let solve := PositiveArity.unit hn hm (@backend)
  let watch := PositiveArity.unit hn hm (observe (@backend) fee)
  let hk : 0<2 := by decide
  by_cases zero : rewardUnits (ReserveCore.tails v.den v.paths)=0
  · have closed (u : UnitMethod n m) : (pieceWith u v adm).unitOps=0 :=
      congrArg (fun s => s.2.2.2.1) (physicalUnitPieceWith_closed hk (unitSolver u) v adm zero).2
    simp only [closed,pieceCall,if_pos zero,Option.toList_none,List.map_nil,List.sum_nil,Nat.add_zero]
  · let H := FourGraph G v (unitRows v)
    let d := FourCap G v (unitRows v)
    let normal := (piece_four_spec v adm).1
    have live (u : UnitMethod n m) : (pieceWith u v adm).unitOps=(u H d normal).ops :=
      congrArg (fun s => s.2.2.2) (physicalUnitPieceWith_live hk (unitSolver u) v adm zero).2
    simp only [live,pieceCall,if_neg zero,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact (pad_meter hn hm H d normal (@backend) fee).2

private theorem assemble_meter (hn : 0<n) (hm : 0<m) {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l)
    (backend : PositiveArity.Large) (fee : RootCall→ℕ) :
    let unit := PositiveArity.unit hn hm (@backend)
    let charged := PositiveArity.unit hn hm (observe (@backend) fee)
    (assembleWith charged r adm).unitOps=(assembleWith unit r adm).unitOps+((onCone hn hm r adm).map fee).sum := by
  let work (u : UnitMethod n m) (w : WeightedPiece S) := (pieceWith u w.piece adm).unitOps
  let live (w : WeightedPiece S) := pieceCall hn hm w.piece adm
  let unit := PositiveArity.unit hn hm (@backend)
  let charged := PositiveArity.unit hn hm (observe (@backend) fee)
  have all (xs : List (WeightedPiece S)) : (xs.map (work charged)).sum=(xs.map (work unit)).sum+
      ((xs.filterMap live).map fee).sum := by
    induction xs with
    | nil => rfl
    | cons w xs ih =>
      have head : work charged w=work unit w+((live w).toList.map fee).sum := piece_meter hn hm w.piece adm (@backend) fee
      cases v : live w <;> simp only [v,Option.toList_none,Option.toList_some,List.map_nil,List.map_cons,List.sum_nil,
        List.sum_cons,Nat.add_zero,List.filterMap_cons] at head ⊢ <;> omega
  simpa only [assembleWith,List.map_map,Function.comp_def,onCone,work,live] using all r.pieces

/-- Inspect the unit-work field of this particular generator before and
after charging one per large callback. Its submitting graph is retained
only if the callback actually increased this field. -/
private def measuredPiece (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large)
    (v : GeneratorCore.Piece G l) (adm : Admissible G l) : Option RootCall :=
  let before := pieceWith (PositiveArity.unit hn hm (@backend)) v adm
  let after := pieceWith (PositiveArity.unit hn hm (observe (@backend) (fun _ => 1))) v adm
  if before.unitOps < after.unitOps then some (dispatch hn hm (FourGraph G v (unitRows v))
    (FourCap G v (unitRows v)) (piece_four_spec v adm).1) else none

private theorem measured_piece_eq (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large)
    (v : GeneratorCore.Piece G l) (adm : Admissible G l) :
    measuredPiece hn hm (@backend) v adm=pieceCall hn hm v adm := by
  have delta := piece_meter hn hm v adm (@backend) (fun _ => 1)
  unfold measuredPiece
  dsimp only
  by_cases dead : rewardUnits (ReserveCore.tails v.den v.paths)=0
  · simp only [pieceCall,if_pos dead,Option.toList_none,List.map_nil,List.sum_nil,Nat.add_zero] at delta ⊢
    rw [delta,if_neg (Nat.lt_irrefl _)]
  · simp only [pieceCall,if_neg dead,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at delta ⊢
    rw [delta,if_pos (Nat.lt_succ_self _)]

/-- Preserve the order of the actual generator table, testing each occurrence's
own incremental charge. An already successful opening grid returns immediately. -/
def measuredFinishCalls (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large)
    (c : Fin G.nE→ℕ) (even : InnerEuler G c) (cert : {a : Answer G // a.check c=true}) : List RootCall :=
  match (GridReweight.attempt (by decide : 0<2) c cert.val cert.property).value with
  | some _ => []
  | none =>
    let a := initial G cert.val
    let ok := check_initial G c _ cert.property
    let run := prepareCone c even a ok
    run.generators.pieces.filterMap (fun w => measuredPiece hn hm (@backend) w.piece (admissible a ok))

theorem finish_list (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large)
    (c : Fin G.nE→ℕ) (even : InnerEuler G c) (cert : {a : Answer G // a.check c=true}) :
    measuredFinishCalls hn hm (@backend) c even cert=finishCalls hn hm G c even cert := by
  unfold measuredFinishCalls finishCalls
  dsimp only
  cases h : (GridReweight.attempt (by decide : 0<2) c cert.val cert.property).value <;> simp only [onCone,measured_piece_eq]

def measuredGeneralCalls (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large) (c : Fin G.nE→ℕ) : List RootCall :=
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  let even : InnerEuler G d := by dsimp only [d]; rw [StrongSparseSpectrum.doubledTable_eq]; exact innerEuler_doubleCapacity c
  measuredFinishCalls hn hm (@backend) d even (RoundedOriginalSolver.certificate hn hm d)

theorem general_list (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large) (c : Fin G.nE→ℕ) :
    measuredGeneralCalls hn hm (@backend) c=generalCalls hn hm G c := finish_list hn hm (@backend) _ _ _

private theorem piece_value (hn : 0<n) (hm : 0<m) (v : GeneratorCore.Piece G l) (adm : Admissible G l)
    (backend : PositiveArity.Large) (fee : RootCall→ℕ) :
    (pieceWith (PositiveArity.unit hn hm (observe (@backend) fee)) v adm).answer.val =
      (pieceWith (PositiveArity.unit hn hm (@backend)) v adm).answer.val := by
  let F := unitSolver (PositiveArity.unit hn hm (observe (@backend) fee))
  let U := unitSolver (PositiveArity.unit hn hm (@backend))
  by_cases zero : rewardUnits (ReserveCore.tails v.den v.paths)=0
  · exact (physicalUnitPieceWith_closed (by decide : 0<2) F v adm zero).1.trans
      (physicalUnitPieceWith_closed (by decide : 0<2) U v adm zero).1.symm
  · let H := FourGraph G v (unitRows v)
    let d := FourCap G v (unitRows v)
    let normal := (piece_four_spec v adm).1
    have same : (F H d normal).answer=(U H d normal).answer := (pad_meter hn hm H d normal (@backend) fee).1
    have lhs := (physicalUnitPieceWith_live (by decide : 0<2) F v adm zero).1
    have rhs := (physicalUnitPieceWith_live (by decide : 0<2) U v adm zero).1
    refine congrArg Subtype.val (lhs.trans (Eq.trans ?_ rhs.symm))
    rw [same]

private theorem assemble_value (hn : 0<n) (hm : 0<m) {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l)
    (backend : PositiveArity.Large) (fee : RootCall→ℕ) :
    (assembleWith (PositiveArity.unit hn hm (observe (@backend) fee)) r adm).answer.val =
      (assembleWith (PositiveArity.unit hn hm (@backend)) r adm).answer.val := by
  rw [FinalOutputBits.assembled_eq,FinalOutputBits.assembled_eq]
  apply congrArg (fun (rows : List (ℕ × Route G × ℕ)) => RawPaths.positiveCounts (rows.map (fun z : ℕ × Route G × ℕ => (z.2.1,z.1*z.2.2))))
  unfold FinalOutputBits.writerInputs
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro w _
  rw [piece_value hn hm w.piece adm (@backend) fee]

theorem finish_value (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (even : InnerEuler G c)
    (cert : {a : Answer G // a.check c=true}) (backend : PositiveArity.Large) (fee : RootCall→ℕ) :
    (RoundedOriginalSolver.finish (PositiveArity.unit hn hm (observe (@backend) fee)) G c even cert).val =
      (RoundedOriginalSolver.finish (PositiveArity.unit hn hm (@backend)) G c even cert).val := by
  unfold RoundedOriginalSolver.finish
  dsimp only
  split
  · rfl
  · exact assemble_value hn hm _ _ (@backend) fee

theorem finish_meter (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (even : InnerEuler G c)
    (cert : {a : Answer G // a.check c=true}) (backend : PositiveArity.Large) (fee : RootCall→ℕ) :
    (GridFinishWork.run (PositiveArity.unit hn hm (observe (@backend) fee)) c even cert).unitOps =
      (GridFinishWork.run (PositiveArity.unit hn hm (@backend)) c even cert).unitOps +
        ((finishCalls hn hm G c even cert).map fee).sum := by
  unfold GridFinishWork.run finishCalls
  dsimp only
  cases h : (GridReweight.attempt (by decide : 0<2) c cert.val cert.property).value with
  | some x => rfl
  | none => exact assemble_meter hn hm _ _ (@backend) fee

theorem euler_meter (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (even : InnerEuler G c)
    (backend : PositiveArity.Large) (fee : RootCall→ℕ) :
    (RoundedSolveWork.euler hn hm (PositiveArity.unit hn hm (observe (@backend) fee)) c even).unitOps =
      (RoundedSolveWork.euler hn hm (PositiveArity.unit hn hm (@backend)) c even).unitOps +
        ((finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)).map fee).sum := by
  have h := finish_meter hn hm c even (RoundedOriginalSolver.certificate hn hm c) (@backend) fee
  unfold RoundedSolveWork.euler
  dsimp only
  rw [(RoundedSolveWork.atLabel ..).property,RoundedSolveWork.price_label]
  exact h

theorem general_meter (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (backend : PositiveArity.Large) (fee : RootCall→ℕ) :
    (RoundedSolveWork.general hn hm (PositiveArity.unit hn hm (observe (@backend) fee)) c).unitOps =
      (RoundedSolveWork.general hn hm (PositiveArity.unit hn hm (@backend)) c).unitOps +
        ((generalCalls hn hm G c).map fee).sum := euler_meter hn hm _ _ (@backend) fee

end Multiflow.DoubleClique.GeneratorRootBits
