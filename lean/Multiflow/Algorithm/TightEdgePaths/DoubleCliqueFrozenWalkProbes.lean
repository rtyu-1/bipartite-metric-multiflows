import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkSize

/-! Candidate inspections in the executable sleeve search, including failed
comparisons before the first hit. The report counts validation, the outer
open-end tests, and the seam tests in both orientations of traversed chains.
It counts endpoint candidates, excluding ID decoding and loop erasure. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

variable {n m a : ℕ} {G : Network n m}

private def findCount {α : Type} (pred : α → Bool) : List α → Option α × ℕ
  | [] => (none,0)
  | x::xs => if pred x then (some x,1) else
      let tail := findCount pred xs
      (tail.1,1+tail.2)

private theorem findCount_spec {α : Type} (pred : α → Bool) (xs : List α) :
    (findCount pred xs).1 = xs.find? pred ∧ (findCount pred xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [findCount]
  | cons x xs ih =>
    cases h : pred x <;> simp [findCount,List.find?_cons,h,ih.1,Nat.add_comm]
    omega

private theorem ends_length (a : ℕ) : (ends a).length = 2*a := by
  have len (xs : List (Fin a)) : (xs.flatMap fun i => [(i,false),(i,true)]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih,Nat.mul_add,Nat.add_comm]; omega
  simpa [ends] using len (List.finRange a)

namespace Input
variable (A : Input G a)

def mateWithCount (p : End a) : Option (Fin G.nE × End a) × ℕ :=
  match A.id p with
  | none => (none,0)
  | some k =>
    if !A.paid k then (none,0) else
    match A.original k with
    | none => (none,0)
    | some e =>
      let res := findCount (fun q => q != p && A.id q == some k) (ends a)
      (res.1.map (e,·),res.2)

theorem mateWithCount_spec (p : End a) :
    (A.mateWithCount p).1 = A.mate p ∧ (A.mateWithCount p).2 ≤ 2*a := by
  cases h : A.id p with
  | none => simp [mateWithCount,mate,h]
  | some k =>
    cases paid : A.paid k with
    | false => simp [mateWithCount,mate,h,paid]
    | true =>
      cases orig : A.original k with
      | none => simp [mateWithCount,mate,h,paid,orig]
      | some e =>
        let pred := fun q => q != p && A.id q == some k
        have res := findCount_spec pred (ends a)
        have limit : (findCount pred (ends a)).2 ≤ 2*a := by simpa [ends_length] using res.2
        change _ ∧ _
        have endpointList : (List.finRange a).flatMap (fun i => [(i,false),(i,true)]) = ends a := rfl
        have predicate : (fun q => q != p && A.id q == some k) = pred := rfl
        cases found : (ends a).find? pred <;>
          simp [mateWithCount,mate,h,paid,orig,endpointList,predicate,res.1,found,limit]

open private validPort validPair from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReader
open private terminalAt from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

private def allCount {α : Type} (test : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (true,0)
  | x::xs =>
    let front := test x
    if front.1 then
      let tail := allCount test xs
      (tail.1,front.2+tail.2)
    else (false,front.2)

private theorem allCount_spec {α : Type} (test : α → Bool × ℕ) (pred : α → Bool)
    (cost : ℕ) (h : ∀ x, (test x).1 = pred x ∧ (test x).2 ≤ cost) (xs : List α) :
    (allCount test xs).1 = xs.all pred ∧ (allCount test xs).2 ≤ xs.length * cost := by
  induction xs with
  | nil => simp [allCount]
  | cons x xs ih =>
    have hx := h x
    cases yes : (test x).1 <;> simp [allCount,yes,←hx.1,yes,ih.1,Nat.add_mul] <;> omega

private def portCheck (p : End a) : Bool × ℕ :=
  match A.id p with
  | none => (false,0)
  | some k => if A.paid k then
      let m := A.mateWithCount p
      (m.1.isSome,m.2)
    else ((terminalAt G (A.gate p).val).isSome,0)

private theorem portCheck_spec (p : End a) :
    (A.portCheck p).1 = validPort A p ∧ (A.portCheck p).2 ≤ 2*a := by
  cases id : A.id p with
  | none => simp [portCheck,validPort,id]
  | some k =>
    cases h : A.paid k <;> simp [portCheck,validPort,id,h,(A.mateWithCount_spec p).1,(A.mateWithCount_spec p).2]

private def pairCheck (p : End a) : Bool × ℕ :=
  let m := A.mateWithCount p
  match m.1 with
  | none => (true,m.2)
  | some (e,q) => if G.edge e = (A.gate p,A.gate q) ∨ G.edge e = (A.gate q,A.gate p) then
      let back := A.mateWithCount q
      (decide (back.1 = some (e,p) ∧ p ≠ q),m.2+back.2)
    else (false,m.2)

private theorem pairCheck_spec (p : End a) :
    (A.pairCheck p).1 = validPair A p ∧ (A.pairCheck p).2 ≤ 4*a := by
  have first := A.mateWithCount_spec p
  cases hm : (A.mateWithCount p).1 with
  | none => simp [pairCheck,validPair,←first.1,hm]; omega
  | some z =>
    obtain ⟨e,q⟩ := z
    have back := A.mateWithCount_spec q
    by_cases adj : G.Joins e (A.gate p) (A.gate q)
    · simp [pairCheck,validPair,←first.1,hm,adj,show (G.edge e = (A.gate p,A.gate q) ∨ _) from adj,back.1]
      omega
    · simp [pairCheck,validPair,←first.1,hm,adj,show ¬ (G.edge e = (A.gate p,A.gate q) ∨ _) from adj]
      omega

private def checkEnd (p : End a) : Bool × ℕ :=
  let port := A.portCheck p
  if port.1 then
    let pair := A.pairCheck p
    (pair.1,port.2+pair.2)
  else (false,port.2)

private theorem checkEnd_spec (p : End a) : (A.checkEnd p).1 = (validPort A p && validPair A p) ∧
    (A.checkEnd p).2 ≤ 6*a := by
  have port := A.portCheck_spec p
  have pair := A.pairCheck_spec p
  cases h : (A.portCheck p).1 <;> simp [checkEnd,h,←port.1,h,pair.1] <;> omega

private def checkRow (i : Fin a) : Bool × ℕ :=
  if (A.rows i).units == 1 && (A.body i).isSome then
    allCount (fun b => A.checkEnd (i,b)) [false,true]
  else (false,0)

/-- Boolean validation short-circuits at the first bad row or end. -/
def validationWithCount : Bool × ℕ :=
  allCount A.checkRow (List.finRange a)

theorem validationWithCount_spec :
    A.validationWithCount.1 = A.valid ∧ A.validationWithCount.2 ≤ a*(12*a) := by
  let row := fun i => ((A.rows i).units == 1 && (A.body i).isSome) &&
    ([false,true].all fun b => validPort A (i,b) && validPair A (i,b))
  have spec (i : Fin a) : (A.checkRow i).1 = row i ∧ (A.checkRow i).2 ≤ 12*a := by
    have h := allCount_spec (fun b => A.checkEnd (i,b)) _ (6*a) (fun b => A.checkEnd_spec (i,b)) [false,true]
    cases test : ((A.rows i).units == 1 && (A.body i).isSome) <;> simp [checkRow,row,test,h.1]
    simpa [← Nat.mul_assoc] using h.2
  simpa [validationWithCount,valid,row] using allCount_spec A.checkRow row (12*a) spec (List.finRange a)

open private measuredEnd from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkWork

/-- Replay the exact early-stop comparison cost of the seam queried at
each list fragment in the already traversed itinerary. -/
private def chainProbes {ok : A.valid = true} {p t : End a} :
    Chain (A.diagram ok) p t → ℕ
  | .last p _ => (A.mateWithCount (flip p)).2
  | .next (p := p) _ _ tail => (A.mateWithCount (flip p)).2 + chainProbes tail

private theorem chainProbes_le {ok : A.valid = true} {p t : End a} (c : Chain (A.diagram ok) p t) :
    A.chainProbes c ≤ c.atoms.length * (2*a) := by
  induction c with
  | last p _ => simpa [chainProbes,Chain.atoms] using (A.mateWithCount_spec (flip p)).2
  | @next p _ _ _ _ tail ih =>
    simp only [chainProbes,Chain.atoms,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact (Nat.add_le_add (A.mateWithCount_spec (flip p)).2 ih).trans_eq (Nat.add_comm ..)

private def endProbe (ok : A.valid = true) (p : End a) : Option RawPaths.Record × ℕ :=
  let start := A.mateWithCount p
  if free : start.1 = none then
    let j := A.journey ok p ((A.mateWithCount_spec p).1.symm.trans free)
    let row := if number p < number j.finish then
      (j.emit A).map fun r => RawPaths.render (r,1)
    else none
    (row,start.2 + A.chainProbes j.path)
  else (none,start.2)

private theorem endProbe_spec (ok : A.valid = true) (p : End a) :
    (A.endProbe ok p).1 = A.select ok p ∧
    (A.endProbe ok p).2 ≤ (1+(measuredEnd A ok p).2)*(2*a) := by
  have start := A.mateWithCount_spec p
  by_cases free : A.mate p = none
  · have good := start.1.trans free
    have bound := A.chainProbes_le (A.journey ok p free).path
    simp [endProbe,select,measuredEnd,good,free,Nat.add_mul]
    exact Nat.add_le_add start.2 bound
  · have bad : (A.mateWithCount p).1 ≠ none := fun h => free (start.1.symm.trans h)
    simp [endProbe,select,measuredEnd,bad,free,start.2]

/-- Emit precisely the stock reader's rows, alongside the number of endpoint
candidates inspected during validation, outer queries and journey tracing.
The proof of an accepted validation is erased. The cost of a traced chain
is read from its actual visited fragments. -/
def runAllProbeReport : Option (List RawPaths.Record) × ℕ :=
  let tested := A.validationWithCount
  if good : tested.1 = true then
    let ok := A.validationWithCount_spec.1.symm.trans good
    let measured := (ends a).map (A.endProbe ok)
    (some (measured.filterMap Prod.fst),tested.2 + (measured.map Prod.snd).sum)
  else (none,tested.2)

theorem runAllProbeReport_rows : A.runAllProbeReport.1 = A.runAll := by
  unfold runAllProbeReport runAll
  by_cases ok : A.valid = true
  · have good := A.validationWithCount_spec.1.trans ok
    simp only [dif_pos good,dif_pos ok]
    simp [List.filterMap_map,ends,Function.comp_def,fun p => (A.endProbe_spec ok p).1]
  · have bad : A.validationWithCount.1 ≠ true := fun h => ok (A.validationWithCount_spec.1.symm.trans h)
    simp [bad,ok]

theorem runAllProbeReport_bound : A.runAllProbeReport.2 ≤ 20*a^2 := by
  have validation := A.validationWithCount_spec.2
  by_cases ok : A.valid = true
  · have good := A.validationWithCount_spec.1.trans ok
    let cost (p : End a) := (A.endProbe ok p).2
    let visits (p : End a) := (measuredEnd A ok p).2
    have sum (ps : List (End a)) : (ps.map cost).sum ≤ (ps.length + (ps.map visits).sum)*(2*a) := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        have step := Nat.add_le_add (A.endProbe_spec ok p).2 ih
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        change cost p + _ ≤ _
        calc
          _ ≤ (1+visits p)*(2*a) + (ps.length+(ps.map visits).sum)*(2*a) := step
          _ = _ := by ring
    have walked := A.runAllCounted_visits
    have visitBound : ((ends a).map visits).sum ≤ 2*a := by
      simpa only [runAllCounted,dif_pos ok,List.map_map,Function.comp_def,visits] using walked
    have total := sum (ends a)
    rw [ends_length] at total
    have work := total.trans (Nat.mul_le_mul_right (2*a) (Nat.add_le_add_left visitBound (2*a)))
    simp only [runAllProbeReport,dif_pos good,List.map_map,Function.comp_def]
    change A.validationWithCount.2 + ((ends a).map cost).sum ≤ _
    nlinarith
  · have bad : A.validationWithCount.1 ≠ true := fun h => ok (A.validationWithCount_spec.1.symm.trans h)
    simp only [runAllProbeReport,dif_neg bad]
    nlinarith

end Input

open CutParity CutParity.Recovery LocalStocks PortGeometry

/-- On the actual normalized parent the submitted table has at most twice
as many rows as there are physical edges. -/
theorem physical_probe_bound (B : Instance n m) (D : LocalStocks B.G B.c)
    (index : Fin a ≃ D.Record) (atom : D.Atomic)
    (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2)) (nd : NoSleeves.NoDirect B.c) :
    (physicalInput B D index).runAllProbeReport.2 ≤ 80*B.G.nE^2 := by
  have size := expanded_rows_capacity B D index atom sat nd
  simp only [B.one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at size
  have bounded := (physicalInput B D index).runAllProbeReport_bound.trans
    (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left size 2))
  nlinarith only [bounded]

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
