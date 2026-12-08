import Multiflow.Model.TerminalMetrics.DoubleCliquePadding
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase

/-! Bounded-size isolated terminal padding with direct inverses on the
physical vertex and terminal names. Projecting a route keeps the complete
original edge list and visits each vertex exactly once. -/
namespace Multiflow.DoubleClique.PositivePadding
open GeneratorAssembly Island
variable {n m p q u v : ℕ} {G : Network n m}

structure View (G : Network n m) (p q : ℕ) extends Padding G p q where
  backVertex : Fin size → Fin G.nV
  backTag : Terminal p q → Terminal n m
  vertex_id : ∀ i,backVertex (vertex i)=i
  tag_id : ∀ t,backTag (tag t)=t
  covers : ∀ i,(∃ j,vertex j=i) ∨ (∃ t,site t=i)

def extendLeft (hn : 0<n) (G : Network n m) : View G (n+1) m where
  toPadding := addLeft G
  backVertex := Fin.cases (G.terminal (.inl ⟨0,hn⟩)) id
  backTag t := match t with
    | .inl i => .inl (Fin.cases ⟨0,hn⟩ id i)
    | .inr j => .inr j
  vertex_id _ := rfl
  tag_id t := by cases t <;> rfl
  covers i := Fin.cases (.inr ⟨.inl 0,rfl⟩) (fun j => .inl ⟨j,rfl⟩) i

def reverse (G : Network n m) : View G m n where
  toPadding := swapParts G
  backVertex := id
  backTag := Sum.swap
  vertex_id _ := rfl
  tag_id t := by cases t <;> rfl
  covers i := .inl ⟨i,rfl⟩

def View.then (A : View G p q) (B : View A.toPadding.network u v) : View G u v where
  size := B.size
  vertex := A.vertex.trans B.vertex
  tag := A.tag.trans B.tag
  site := B.site
  commute t := (B.commute (A.tag t)).trans (congrArg B.vertex (A.commute t))
  oldSite t x eq := by
    obtain ⟨s,rfl⟩ := B.oldSite t (A.vertex x) eq
    obtain ⟨r,rfl⟩ := A.oldSite s x (B.vertex.injective ((B.commute s).symm.trans eq))
    exact ⟨r,rfl⟩
  metric s t := (B.metric (A.tag s) (A.tag t)).trans (A.metric s t)
  backVertex i := A.backVertex (B.backVertex i)
  backTag t := A.backTag (B.backTag t)
  vertex_id i := (congrArg A.backVertex (B.vertex_id (A.vertex i))).trans (A.vertex_id i)
  tag_id t := by simp only [Function.Embedding.trans_apply,B.tag_id,A.tag_id]
  covers i := by
    rcases B.covers i with ⟨j,rfl⟩|h
    · rcases A.covers j with ⟨j,rfl⟩|⟨s,rfl⟩
      · exact .inl ⟨j,rfl⟩
      · exact .inr ⟨B.tag s,B.commute s⟩
    · exact .inr h

/-- Two isolated terminals of each color suffice for every positive arity.
One exchange keeps the construction symmetric and has no vertex cost. -/
def raise (hn : 0<n) (hm : 0<m) (G : Network n m) : View G (m+2) (n+2) :=
  let A := extendLeft hn G
  let B := A.then (extendLeft (Nat.zero_lt_succ _) A.toPadding.network)
  let S := B.then (reverse B.toPadding.network)
  let C := S.then (extendLeft hm S.toPadding.network)
  C.then (extendLeft (Nat.zero_lt_succ _) C.toPadding.network)

theorem raise_size (hn : 0<n) (hm : 0<m) (G : Network n m) : (raise hn hm G).size=G.nV+4 := rfl

namespace View
variable (D : View G p q)

private def lower (a : Fin G.nE×Fin D.size) : Fin G.nE×Fin G.nV := (a.1,D.backVertex a.2)

private theorem steps (x : Route G) : ((D.toPadding.route x).steps.map D.lower)=x.steps := by
  simp [Padding.route,Padding.step,lower,List.map_map,Function.comp_def,D.vertex_id]

def read (r : Route D.toPadding.network) : Route G := by
  refine ⟨D.backTag r.src,D.backTag r.dst,?_,r.steps.map D.lower,?_,?_,?_⟩
  all_goals obtain ⟨x,rfl⟩ := D.toPadding.route_surjective r
  · simpa only [Padding.route,D.tag_id] using x.distinct
  · rw [D.steps];simpa only [Padding.route,D.tag_id] using x.walksTo
  · rw [D.steps];simpa only [Padding.route,D.tag_id] using x.simple
  · rw [D.steps];exact x.interior

private theorem read_forward (x : Route G) : D.read (D.toPadding.route x)=x := by
  cases x with
  | mk s t apart xs walk simple inside =>
    simp [read,Padding.route,D.tag_id,lower,Padding.step,List.map_map,Function.comp_def,D.vertex_id]

private theorem forward_read (r : Route D.toPadding.network) : D.toPadding.route (D.read r)=r := by
  obtain ⟨x,rfl⟩ := D.toPadding.route_surjective r
  rw [D.read_forward]

theorem normal (c : Fin G.nE→ℕ) (old : UnitFour G c) : UnitFour D.toPadding.network c := by
  refine ⟨old.1,?_⟩
  intro j ord
  rcases D.covers j with ⟨i,rfl⟩|⟨t,eq⟩
  · have orig : CutParity.Ordinary G i := fun t h => ord (D.tag t) ((congrArg D.vertex h).trans (D.commute t).symm)
    simpa only [degree,Padding.network,Function.Embedding.apply_eq_iff_eq] using old.2 i orig
  · exact (ord t eq.symm).elim

/-- All new labels disappear from supported paths. The physical output is
an original graph route with the same multiplicity. -/
def answer {k : ℕ} (c : Fin G.nE→ℕ) (r : ForkGridPhase.Answer D.toPadding.network c k) :
    ForkGridPhase.Answer G c k := by
  let rows := r.val.map (fun z => (D.read z.1,z.2))
  have identity : D.toPadding.stock (interpret k rows)=interpret k r.val := by
    simp [Padding.stock,interpret,rows,List.map_map,Function.comp_def,D.forward_read]
  have opt : Optimal D.toPadding.network c (D.toPadding.stock (interpret k rows)) := identity ▸ r.property
  exact ⟨rows,(D.toPadding.feasible c _).mp opt.1,fun J valid => (D.toPadding.values J).symm.trans_le
    ((opt.2 _ ((D.toPadding.feasible c J).mpr valid)).trans_eq (D.toPadding.values _))⟩

end View
end Multiflow.DoubleClique.PositivePadding
