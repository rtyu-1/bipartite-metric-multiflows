import Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledCountRead
import Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork
import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork

/-! Meter both possible orientations of a pooled path and the actual
checked parse on the underlying graph. A successful first orientation
short-circuits the second one. Parallel physical slots are preserved. -/
namespace Multiflow.DoubleClique.Pooling
open RawPaths GeneratorAssembly Multiflow.AlgorithmArithmeticCG
open private Fits starts trial trialIds trialRow from Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledCountRead
open private Trace Trace.finish trace from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
open private walk route_bound terminals_bound cost_at_vertices from Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork
variable {n m p q : ℕ} (G : Network n m) (tag : Terminal n m→Terminal p q)

private def orientBound (l : ℕ) := 9*l+12+n+m+RawParseWork.rowBound n m l

private def orient (r : Route (network G tag)) (u : Fin G.nV) :
    {x : Work (Option {s : Route G // Fits G tag r s}) //
      x.value=trial G tag r u ∧ x.ops≤orientBound (n:=n) (m:=m) r.steps.length} := by
  let ids := r.steps.map fun a => a.1.val
  let first := walk G u ids
  have sz : ids.length=r.steps.length := List.length_map _
  have firstBound : first.val.ops≤4*r.steps.length := first.val.ops_le.trans_eq (congrArg (4*·) sz)
  match ff : first.val.value with
  | none =>
    refine ⟨⟨none,first.val.ops+1⟩,?_,by dsimp only;unfold orientBound;omega⟩
    have failed := first.property.symm.trans ff
    change none=(trace G u ids).bind _
    rw [failed]
    rfl
  | some path =>
    let row : Record := ⟨u.val,(Trace.finish path).val,1,ids⟩
    let scan := RawParseWork.readWithWork G row
    have ok := (RawParseWork.read_spec G row).1
    have bound := (RawParseWork.read_spec G row).2
    change scan.ops≤n+m+RawParseWork.rowBound n m ids.length at bound
    rw [sz] at bound
    let charge := first.val.ops+scan.ops+5*r.steps.length+8
    have total : charge≤orientBound (n:=n) (m:=m) r.steps.length := by dsimp [charge,orientBound];omega
    let candidate : Option {s : Route G // Fits G tag r s} := scan.value.bind fun out =>
      if pass : Fits G tag r out.val.1 then some ⟨out.val.1,pass⟩ else none
    refine ⟨⟨candidate,charge⟩,?_,total⟩
    have success := first.property.symm.trans ff
    change trace G u ids=some path at success
    change scan.value = RawPaths.read G row at ok
    unfold trial trialIds
    change candidate = (trace G u ids).bind _
    rw [success]
    change candidate=trialRow G tag r row
    simp only [candidate,ok,trialRow,bind,pure]

private def tryStarts (r : Route (network G tag)) :
    (vs : List (Fin G.nV)) →
    {x : Work (Option {s : Route G // Fits G tag r s}) //
      x.value=vs.findSome? (trial G tag r) ∧ x.ops≤vs.length*(orientBound (n:=n) (m:=m) r.steps.length+1)}
  | [] => ⟨⟨none,0⟩,rfl,by simp⟩
  | u::vs => by
    let head := orient G tag r u
    match hh : head.val.value with
    | some a =>
      refine ⟨⟨some a,head.val.ops+1⟩,?_,?_⟩
      · simp only [List.findSome?,←head.property.1,hh]
      · dsimp only
        have := head.property.2
        rw [List.length_cons,Nat.succ_mul]
        omega
    | none =>
      let tail := tryStarts r vs
      refine ⟨⟨tail.val.value,head.val.ops+1+tail.val.ops⟩,?_,?_⟩
      · simp only [List.findSome?,←head.property.1,hh,tail.property.1]
      · dsimp only
        have := head.property.2
        have := tail.property.2
        rw [List.length_cons,Nat.succ_mul]
        omega

/-- The returned route is exactly the existing original-ID reader's route. -/
def readRouteWithWork (r : Route (network G tag)) : Work {s : Route G // Fits G tag r s} := by
  let vs := starts G (r.steps.map Prod.fst)
  let out := tryStarts G tag r vs
  have ok : out.val.value=some (readRoute G tag r) := out.property.1.trans (Option.some_get _).symm
  exact ⟨out.val.value.get (by simp [ok]),r.steps.length+out.val.ops+3⟩

theorem readRouteWithWork_eq (r : Route (network G tag)) :
    (readRouteWithWork G tag r).value=readRoute G tag r := by
  apply Option.some.inj
  exact (Option.some_get _).trans ((tryStarts G tag r _).property.1.trans (Option.some_get _).symm)

private theorem old_length (r : Route (network G tag)) : r.steps.length≤G.nV := by
  have same := (readRoute G tag r).property.2.2
  have length := congrArg List.length same
  simp only [List.length_map] at length
  exact length ▸ route_bound G (readRoute G tag r).val

theorem readRouteWithWork_bound (r : Route (network G tag)) :
    (readRouteWithWork G tag r).ops≤72*(G.nV+1)^2 := by
  let vs := starts G (r.steps.map Prod.fst)
  have first := (tryStarts G tag r vs).property.2
  have two : vs.length≤2 := by
    have small (xs : List (Fin G.nE)) : (starts G xs).length≤2 := by cases xs <;> simp [starts]
    exact small _
  have fees := first.trans (Nat.mul_le_mul_right _ two)
  have size := old_length G tag r
  have term := terminals_bound G
  have read := cost_at_vertices G size
  change r.steps.length+(tryStarts G tag r vs).val.ops+3≤_
  unfold orientBound at fees
  nlinarith

/-- Scale integral or half-grid rows while mapping both physical terminals
and all ordered edge IDs. -/
def readCountsWithWork (scale : ℕ) : Counts (network G tag) → Work (Counts G)
  | [] => ⟨[],0⟩
  | (a,w)::qs =>
    let r := readRouteWithWork G tag a
    let tail := readCountsWithWork scale qs
    ⟨(r.value.val,scale*w)::tail.value,r.ops+2+tail.ops⟩

theorem readCountsWithWork_eq (scale : ℕ) (qs : Counts (network G tag)) :
    (readCountsWithWork G tag scale qs).value =
      qs.map (fun z => ((readRoute G tag z.1).val,scale*z.2)) := by
  induction qs with
  | nil => rfl
  | cons z qs ih => simp only [readCountsWithWork,readRouteWithWork_eq,ih,List.map_cons]

theorem readCountsWithWork_ops (scale : ℕ) (qs : Counts (network G tag)) :
    (readCountsWithWork G tag scale qs).ops≤qs.length*(72*(G.nV+1)^2+2) := by
  induction qs with
  | nil => simp [readCountsWithWork]
  | cons z qs ih =>
    change (readRouteWithWork G tag z.1).ops+2+(readCountsWithWork G tag scale qs).ops≤_
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (qs.length*_) _]
    exact Nat.add_le_add (Nat.add_le_add_right (readRouteWithWork_bound G tag _) _) ih

open Island.CornerReadWork
open private rows_le edge_cap from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork

theorem readCountsWithWork_unit {k : ℕ} (hk : 0<k) (scale : ℕ) (qs : Counts (network G tag))
    (pos : ∀ x∈qs,0<x.2) {d : Fin G.nE→ℕ} (unit : ∀ e,d e≤1)
    (fit : Feasible (network G tag) d (interpret k qs)) :
    (readCountsWithWork G tag scale qs).ops ≤ (k*G.nE)*(72*(G.nV+1)^2+2) := by
  have mass : visits (CornerCopyRead.copies qs)≤k*G.nE := by
    rw [visits_eq_load hk]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => edge_cap hk qs unit fit j)
  have len := (rows_le qs pos).trans ((copies_length _).trans mass)
  exact (readCountsWithWork_ops G tag scale qs).trans (Nat.mul_le_mul_right _ len)

end Multiflow.DoubleClique.Pooling
