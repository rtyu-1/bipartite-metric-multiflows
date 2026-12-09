import Multiflow.Existence.Reassembly.Stems
import Multiflow.Optimization.Pricing.AlgorithmArithmeticRepack

/-! Read prescribed routes back onto the original supply graph. The first
and last edge have private stem indices. Every other edge and arrival
vertex has its original index. The reader returns those indices and the
number of index comparisons it made. -/
namespace Multiflow.DoubleTriangleRouteRead

open Stems
open private oldStep projectStock project_amount project_load project_commodity from Multiflow.Existence.Reassembly.Stems

variable {G : Instance}

private def scan (G : Instance) :
    List (Fin (G.nE+6) × Fin (G.nV+6)) → List (Fin G.nE × Fin G.nV) × ℕ
  | [] => ([],0)
  | (e,v)::xs =>
    let tail := scan G xs
    if he : e.val<G.nE then
      if hv : v.val<G.nV then
        ((⟨e.val,he⟩,⟨v.val,hv⟩)::tail.1,tail.2+2)
      else (tail.1,tail.2+2)
    else (tail.1,tail.2+1)

private theorem old_cons (s : Fin G.nE × Fin G.nV) (xs) :
    scan G (oldStep s :: xs) = (s::(scan G xs).1,(scan G xs).2+2) := by
  obtain ⟨e,v⟩ := s
  change (if he : e.val<G.nE then
      if hv : v.val<G.nV then ((⟨e.val,he⟩,⟨v.val,hv⟩)::(scan G xs).1,(scan G xs).2+2)
      else ((scan G xs).1,(scan G xs).2+2)
    else ((scan G xs).1,(scan G xs).2+1)) = _
  simp only [dif_pos e.isLt,dif_pos v.isLt]

private theorem fresh_cons (a : Fin 6) (v : Fin (G.nV+6)) (xs) :
    scan G ((fresh G.nE a,v)::xs) = ((scan G xs).1,(scan G xs).2+1) := by
  have high : ¬(fresh G.nE a).val<G.nE := by change ¬G.nE+a.val<G.nE; omega
  simp only [scan,dif_neg high]

private theorem body (a : Fin 6) (xs : List (Fin G.nE × Fin G.nV)) :
    scan G (xs.map oldStep ++ [(fresh G.nE a,fresh G.nV a)]) =
      (xs,2*xs.length+1) := by
  induction xs with
  | nil => rw [List.map_nil,List.nil_append,fresh_cons]; rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.cons_append,old_cons,ih,List.length_cons]
    congr 1

private theorem read_extend (q : Route G) :
    scan G (extend q).steps = (q.steps,2*q.steps.length+2) := by
  change scan G ((fresh G.nE (startTag q.commodity),old (G.source q.commodity)) ::
    (q.steps.map oldStep ++ [(fresh G.nE (endTag q.commodity),fresh G.nV (endTag q.commodity))])) = _
  rw [fresh_cons,body]

private theorem read_spec (p : Route (attach G)) :
    scan G p.steps = ((project p).steps,2*(project p).steps.length+2) := by
  calc
    _ = scan G (extend (project p)).steps := congrArg (fun r : Route (attach G) => scan G r.steps) (extend_project p).symm
    _ = _ := read_extend _

/-- All data in the returned route are computed using the input label and
an index scan. Existence of the inverse to stem extension is used only
in the erased walk and simplicity proofs. -/
def route (p : Route (attach G)) : Route G × ℕ :=
  let read := scan G p.steps
  have steps : read.1=(project p).steps := congrArg Prod.fst (read_spec p)
  let q : Route G := {
    commodity := p.commodity
    steps := read.1
    walksTo := by rw [steps,←project_commodity p]; exact (project p).walksTo
    simple := by rw [steps,←project_commodity p]; exact (project p).simple }
  (q,read.2)

private theorem route_eq {a b : Route G} (hk : a.commodity=b.commodity)
    (hs : a.steps=b.steps) : a=b := by
  obtain ⟨left,xs,hw,hn⟩ := a
  obtain ⟨right,ys,hw',hn'⟩ := b
  change left=right at hk
  change xs=ys at hs
  subst right
  subst ys
  rfl

theorem route_spec (p : Route (attach G)) :
    (route p).1 = project p ∧ (route p).2 = 2*(project p).steps.length+2 := by
  constructor
  · exact route_eq (project_commodity p).symm (congrArg Prod.fst (read_spec p))
  · exact congrArg Prod.snd (read_spec p)

/-- Preserve each input numerator, including zero, and account for the
comparison cost of each individual scan. -/
def stock : NatStock (attach G) → NatStock G × ℕ
  | [] => ([],0)
  | (p,w)::xs =>
    let r := route p
    let tail := stock xs
    ((r.1,w)::tail.1,r.2+tail.2)

private theorem stock_project (F : NatStock (attach G)) :
    (stock F).1 = projectStock F := by
  induction F with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨p,w⟩ := pair
    simp only [stock,projectStock,List.map_cons,(route_spec p).1] at *
    rw [ih]

theorem stock_spec (F : NatStock (attach G)) :
    (∀ k,(stock F).1.amount k=F.amount k) ∧
    (∀ e,(stock F).1.load e=F.load (old e)) ∧
    (stock F).1.length=F.length ∧ (stock F).2≤(2*G.nE+2)*F.length := by
  refine ⟨fun k => (congrArg (fun P : NatStock G => P.amount k) (stock_project F)).trans (project_amount F k),
    fun e => (congrArg (fun P : NatStock G => P.load e) (stock_project F)).trans (project_load F e),?_,?_⟩
  · rw [stock_project,projectStock,List.length_map]
  · induction F with
    | nil => simp [stock]
    | cons row rows ih =>
      obtain ⟨p,w⟩ := row
      have len := AlgorithmArithmetic.Repack.routeArcs_length (project p)
      simp only [AlgorithmArithmetic.Repack.routeArcs,List.length_map] at len
      simp only [stock,(route_spec p).2,List.length_cons,Nat.mul_succ]
      omega

end Multiflow.DoubleTriangleRouteRead
