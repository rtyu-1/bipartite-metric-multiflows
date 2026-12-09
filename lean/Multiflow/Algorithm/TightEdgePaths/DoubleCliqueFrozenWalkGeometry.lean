import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkPorts

/-! The submitted number table decodes every genuine local path: remove a
paid first/last stub and retain a private terminal stub. The remaining walk
uses precisely the original edges of that segment, in their input order. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open CutParity CutParity.Recovery LocalStocks PortGeometry Sewing
open private physical_dictionary from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkPorts
variable {n m a : ℕ} {G : Network n m} {U : Finset (Fin G.nV)}

private def gateOf (arm : Arm G U) (paid : Bool) :=
  if paid then arm.gate.val else arm.outside

private def span (P : Segment G U) (first last : Bool) :
    Walk G (gateOf P.first first) (gateOf P.last last) := by
  cases first <;> cases last
  · exact .cons P.first.edge P.first.joins.symm P.toOutside
  · exact .cons P.first.edge P.first.joins.symm P.core.original
  · exact P.toOutside
  · exact P.core.original

private theorem append_steps {u v t : Fin G.nV} (w : Walk G u v) (z : Walk G v t) :
    (w.append z).steps = w.steps ++ z.steps := by
  induction w with
  | nil => rfl
  | cons _ _ _ ih => simp [Walk.append,Walk.steps,ih]

private theorem core_ids {u v : ↥U} (w : CoreWalk G U u v) :
    w.original.steps.map (fun z => z.1.val) = w.keys.map (fun z => z.1.val) := by
  induction w with
  | nil => rfl
  | step _ _ _ _ ih => simp [CoreWalk.original,CoreWalk.keys,Walk.steps,ih]

private def kept (P : Segment G U) (first last : Bool) : List (Copies G) :=
  (if first then [] else [P.first.key]) ++ P.core.keys ++ (if last then [] else [P.last.key])

private theorem span_ids (P : Segment G U) (first last : Bool) :
    (span P first last).steps.map (fun z => z.1.val) =
      (kept P first last).map (fun z => z.1.val) := by
  cases first <;> cases last <;>
    simp [span,kept,Segment.toOutside,Walk.steps,append_steps,core_ids,Arm.key]

variable (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)

private noncomputable def segment (i : Fin a) := D.nativeSegment (index i)

private theorem endpoint_id (i : Fin a) (s : Bool) :
    (physicalInput B D index).id (i,s) = some (copyId B.G ((segment B D index i).arm s).key).val :=
  physical_id B D index (i,s)

private theorem rendered (i : Fin a) :
    ((physicalInput B D index).rows i).edges =
    (segment B D index i).keys.map (fun k => (copyId B.G k).val) := by
  let r := ((D.stock (index i).1).get (index i).2).1
  have h := congrArg (List.map Fin.val) (segmentOf_spec r).2.2
  simpa only [List.map_map,Function.comp_def] using h

private theorem trim_correct (i : Fin a) :
    let A := physicalInput B D index
    let P := segment B D index i
    A.internalIds i = (kept P (pricedSleeve B.c P.first.edge) (pricedSleeve B.c P.last.edge)).map
      (fun k => (copyId B.G k).val) := by
  dsimp only
  let P := segment B D index i
  rw [Input.internalIds,rendered,endpoint_id,endpoint_id]
  simp only [Option.any_some,Segment.arm,(physical_dictionary B D index _).2]
  have list (x y : ℕ) (mid : List ℕ) (f l : Bool) :
      (let ids := x :: (mid ++ [y])
       let inside := if f then ids.tail else ids
       if l then inside.dropLast else inside) =
        (if f then [] else [x]) ++ mid ++ (if l then [] else [y]) := by
    cases f <;> cases l <;> simp only [Bool.false_eq_true,if_false,if_true,List.nil_append,
      List.cons_append,List.append_nil,List.tail_cons,List.dropLast_concat]
    rw [← List.cons_append,List.dropLast_concat]
  simp only [Segment.keys,kept,List.map_cons,List.map_append,apply_ite (List.map _),List.map_nil]
  apply list

private theorem decode (ks : List (Copies B.G)) :
    (ks.map (fun k => (copyId B.G k).val)).mapM
      (fun j => ((physicalInput B D index).original j).map Fin.val) = some (ks.map (fun k => k.1.val)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp [List.mapM_cons,(physical_dictionary B D index k).1,ih]

theorem physical_body (i : Fin a) : ((physicalInput B D index).body i).isSome = true := by
  let P := segment B D index i
  let f := pricedSleeve B.c P.first.edge
  let l := pricedSleeve B.c P.last.edge
  let w := span P f l
  apply Input.body_some_of_walk _ i w
  rw [Input.originalIds,trim_correct,decode]
  exact congrArg some (span_ids P f l).symm

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
