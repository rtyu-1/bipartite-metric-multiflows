import Multiflow.Algorithm.CapacityDecomposition.DoubleCliquePhysicalUnitPiece
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueSquareBound

/-! Run the public generator adapter on two half-weight copies of the same
physical edge. Its positive tail is one full-lane shortcut. The callback
checks the child graph numerically and returns distinct receipt values. -/
namespace PreparedUnitCheck
open Multiflow.DoubleClique Island GeneratorAssembly GeneratorChannels GeneratorCore CapacityRays RawPaths

private abbrev G : Network 2 2 where
  nV := 4
  nE := 2
  edge := fun _ => (0,1)
  terminal := finSumFinEquiv
  terminal_injective := finSumFinEquiv.injective

private def direct : Route G := ⟨.inl 0,.inl 1,by decide,[(0,1)],⟨Or.inl rfl,rfl⟩,by decide,by simp⟩
private def cap : Fin G.nE→ℕ := ![1,0]
private def price : Fin G.nE→ℝ := fun _ => 2
private theorem admissible : Admissible G price := by
  have h := OutputCheck.checkLengths_sound G 1 (by decide) (fun _ => 2) (by decide)
  simpa [price] using h

private def half : Piece G price where
  capacity := cap
  euler := by unfold InnerEuler;decide
  rays := [(.path direct,1/2),(.path direct,1/2)]
  sparse := by decide
  nonnegative := by intro z h;simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h;subst z;norm_num
  represented_eq := by intro e;fin_cases e <;> norm_num [represented,Ray.column,Route.uses,direct,cap]
  tight := by
    intro z h _
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h
    subst z
    norm_num [Ray.Tight,pathLength,Fin.sum_univ_two,price,direct,Multiflow.DoubleClique.dist,Route.uses]

private def rows : List Record := [⟨0,1,1,[0]⟩]

private def solver : FourSolver 2 2 1 := fun H d four => by
  let toll (e : Fin H.nE) := if e.val=0 then 2 else 0
  if ok : OutputCheck.check H d 1 rows 1 toll=true then
    let parsed := (parse H rows).getD []
    have best : Optimal H d (interpret 1 parsed) := by
      obtain ⟨ps,somePs,_,fit,adm,price⟩ := OutputCheck.check_primal_dual H d 1 rows 1 toll ok
      simpa only [parsed,somePs,Option.getD_some] using optimal_of_dual adm fit price
    exact ⟨⟨parsed,best⟩,23,29,31⟩
  else
    have eu : InnerEuler H d := fun v ordinary => by rw [four.2 v ordinary];exact ⟨2,rfl⟩
    let r := ForkGridPhase.solve (by decide) (by decide) (fun X c _ even base cert =>
      BoundedGridSearch.solveAtValue (by decide) c base cert (LineFlow.eulerBound_two_two X c even)) H d four.1 eu
    exact ⟨r.answer,r.scalarOps,r.readOps,0⟩

private def answer := physicalUnitPieceWith (by decide : 0<1) solver half admissible
#guard half.den=2
#guard (answer.scanOps,answer.readOps,answer.finishOps)=(23,29,31)
#guard (positiveCounts answer.answer.val).map render=rows
#guard (List.finRange G.nE).map (loadUnits answer.answer.val)=[1,0]
#guard rewardUnits answer.answer.val=2
#guard answer.prepOps>0 ∧ answer.switchOps>0 ∧ answer.originalReadOps>0

end PreparedUnitCheck
