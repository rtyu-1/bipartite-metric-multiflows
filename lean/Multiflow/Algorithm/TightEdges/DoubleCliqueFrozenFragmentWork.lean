import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkVolume
import Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork

/-! Decode each submitted fragment on the original graph exactly once.
The lookup table stores its typed walk and the charge for trimming the
two stubs, reading copy IDs, following edges and constructing its walk. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace
open Sewing Multiflow.AlgorithmArithmeticCG
open private walk from Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork
open private Input.ofSteps Input.properties RawPaths.traceIds from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReader
open private Trace.finish Trace.steps Trace.walks Trace.numbers from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
open private walk_price from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkVolume
variable {n m a : ℕ} {G : Network n m}

private def mapIds (A : Input G a) : (xs : List ℕ) →
    {r : BoundedWork (Option (List ℕ)) (2*xs.length) //
      r.value=xs.mapM (fun j => (A.original j).map Fin.val)}
  | [] => ⟨⟨some [],0,by simp⟩,rfl⟩
  | x::xs => match h : A.original x with
    | none => ⟨⟨none,1,by simp;omega⟩,by simp [List.mapM_cons,h]⟩
    | some e =>
      let r := mapIds A xs
      ⟨⟨r.val.value.map (e.val::·),2+r.val.ops,by have := r.val.ops_le;simp;omega⟩,by
        rw [r.property,List.mapM_cons,h]
        simp only [Option.map_some,Option.bind_some]
        cases xs.mapM (fun j => (A.original j).map Fin.val) <;> rfl⟩

private theorem sameLength {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f=some ys) : ys.length=xs.length := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (Option.map List.length) h.symm
  | cons x xs ih =>
    cases head : f x with
    | none => simp [List.mapM_cons,head] at h
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [List.mapM_cons,head,tail] at h
      | some zs =>
        obtain rfl : y::zs=ys := by simpa [List.mapM_cons,head,tail] using h
        simp [ih _ tail]

private theorem trimmed (A : Input G a) (i : Fin a) :
    (A.internalIds i).length≤(A.rows i).edges.length ∧
      (A.rows i).edges.length≤(A.internalIds i).length+2 := by
  unfold Input.internalIds
  dsimp only
  split <;> split <;> simp [List.length_dropLast,List.length_tail] <;> omega

private def decoded (A : Input G a) (i : Fin a) :
    {r : BoundedWork (Option (Walk G (A.gate (i,false)) (A.gate (i,true)))) (9*(A.rows i).edges.length+6) //
      r.value=A.body i} := by
  let ids := A.internalIds i
  let raw := (A.rows i).edges.length
  let trimCost := 3+2*raw
  let r := mapIds A ids
  have upper : ids.length≤raw := (trimmed A i).1
  have mapped : r.val.ops≤2*raw := r.val.ops_le.trans (Nat.mul_le_mul_left _ upper)
  match eq : r.val.value with
  | none =>
    exact ⟨⟨none,trimCost+r.val.ops,by dsimp only [trimCost];omega⟩,by
      have h : A.originalIds i=none := r.property.symm.trans eq
      simp [Input.body,h]⟩
  | some es =>
    have h : A.originalIds i=some es := r.property.symm.trans eq
    have len : es.length≤raw := (sameLength _ ids es h).le.trans upper
    let z := walk G (A.gate (i,false)) es
    have work := z.val.ops_le.trans (Nat.mul_le_mul_left _ len)
    match seen : z.val.value with
    | none =>
      exact ⟨⟨none,trimCost+r.val.ops+z.val.ops,by dsimp only [trimCost];omega⟩,by
        have gone : RawPaths.traceIds G (A.gate (i,false)) es=none := z.property.symm.trans seen
        simp [Input.body,h,gone]⟩
    | some t =>
      have good : RawPaths.traceIds G (A.gate (i,false)) es=some t := z.property.symm.trans seen
      by_cases fin : Trace.finish t=A.gate (i,true)
      · let w := (Input.ofSteps (Trace.steps t) (Trace.walks t)).castEnd fin
        have steps : (Trace.steps t).length=es.length := by simpa using congrArg List.length (Trace.numbers t)
        exact ⟨⟨some w,trimCost+r.val.ops+z.val.ops+es.length+1,by dsimp only [trimCost];omega⟩,
          by simp [Input.body,h,good,fin,w]⟩
      · exact ⟨⟨none,trimCost+r.val.ops+z.val.ops+1,by dsimp only [trimCost];omega⟩,
          by simp [Input.body,h,good,fin]⟩

private theorem raw_length (A : Input G a) (ok : A.valid=true) (i : Fin a) :
    (A.rows i).edges.length≤(A.diagram ok).fragmentCost (fun _ => 1) i+2 := by
  let D := A.diagram ok
  let w := D.inside i
  have read : A.body i=some w := (Option.some_get ((Input.properties A ok).1 i)).symm
  obtain ⟨es,mapped,walked⟩ := A.body_ids read
  have short := sameLength _ (A.internalIds i) es mapped
  have len : w.steps.length=es.length := by simpa using congrArg List.length walked
  have trim := (trimmed A i).2
  change (D.inside i).steps.length=es.length at len
  change _≤D.fragmentCost (fun _ => 1) i+2
  unfold Diagram.fragmentCost
  rw [walk_price]
  omega

structure Fragments (A : Input G a) (ok : A.valid=true) where
  diagram : Diagram G a
  same : diagram=A.diagram ok
  ops : ℕ
  bound : ops≤9*WalkMass (A.diagram ok)+24*a

private def replaceWalks (D : Diagram G a) (rs : (i : Fin a) → Walk G (D.gate (i,false)) (D.gate (i,true))) :=
  {D with inside := rs}

def cacheFragments (A : Input G a) (ok : A.valid=true) : Fragments A ok := by
  let D := A.diagram ok
  let table := Vector.ofFn (fun i : Fin a =>
    let d := decoded A i
    let exists' : d.val.value.isSome=true := by rw [d.property];exact (Input.properties A ok).1 i
    ((⟨i,d.val.value.get exists'⟩ : (i : Fin a) × Walk G (A.gate (i,false)) (A.gate (i,true))),d.val.ops))
  have keys (i : Fin a) : table[i.val].1.1=i := by simp [table]
  let entry (i : Fin a) : (j : Fin a) × Walk G (A.gate (j,false)) (A.gate (j,true)) := ⟨i,D.inside i⟩
  have items (i : Fin a) : table[i.val].1=entry i := by
    simp only [table,Vector.getElem_ofFn,Fin.eta,entry]
    apply congrArg (Sigma.mk i)
    apply Option.some.inj
    change some ((decoded A i).val.value.get _)=some ((A.body i).get _)
    simpa only [Option.some_get] using (decoded A i).property
  let get (i : Fin a) (p : (j : Fin a) × Walk G (A.gate (j,false)) (A.gate (j,true))) (h : p.1=i) :
      Walk G (A.gate (i,false)) (A.gate (i,true)) := h ▸ p.2
  let rs (i : Fin a) := get i table[i.val].1 (keys i)
  have values : rs=D.inside := by
    funext i
    have eq (p) (h : p=entry i) (key : p.1=i) : get i p key=D.inside i := by subst p;rfl
    exact eq _ (items i) (keys i)
  refine ⟨replaceWalks D rs,by rw [values];rfl,∑ i : Fin a,table[i.val].2,?_⟩
  have bounds (i : Fin a) := (decoded A i).val.ops_le.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (raw_length A ok i)) 6)
  simp only [table,Vector.getElem_ofFn,Fin.eta]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bounds i)).trans_eq
  simp only [WalkMass,Nat.mul_add,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
