import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Orient an undirected edge list by removing one maximal trail at a time.
Only its endpoints can have nonzero divergence, and neither endpoint occurs
in the residual graph. This gives divergence at most one at every vertex. -/
namespace Multiflow.DoubleClique.LineFlow

variable {V E : Type} [DecidableEq V]

def contribution (tail head : E → V) (z : E × Bool) (v : V) : ℤ :=
  (if tail z.1 = v then (if z.2 then (1:ℤ) else -1) else 0) -
  (if head z.1 = v then (if z.2 then (1:ℤ) else -1) else 0)

def signedSum (tail head : E → V) (rs : List (E × Bool)) (v : V) : ℤ :=
  (rs.map (fun z => contribution tail head z v)).sum

private def mark (u v : V) : ℤ := if u = v then 1 else 0

private theorem step (tail head : E → V) (e : E) (b : Bool) (v : V) :
    contribution tail head (e,b) v =
      mark (if b then tail e else head e) v - mark (if b then head e else tail e) v := by
  cases b <;> by_cases ht : tail e = v <;> by_cases hh : head e = v <;>
    simp [contribution,mark,ht,hh]

private def Free (tail head : E → V) (v : V) (es : List E) :=
  ∀ e ∈ es, tail e ≠ v ∧ head e ≠ v

private inductive Pick (tail head : E → V) (v : V) (es : List E)
  | none (free : Free tail head v es)
  | found (e : E) (b : Bool) (rest : List E)
      (atStart : (if b then tail e else head e) = v)
      (perm : (e :: rest).Perm es)

private structure PickRead (tail head : E → V) (v : V) (es : List E) where
  value : Pick tail head v es
  ops : ℕ
  bound : ops ≤ 5*(es.length+1)

private def pick (tail head : E → V) (v : V) : (es : List E) → PickRead tail head v es
  | [] => ⟨.none (by simp [Free]),1,by norm_num⟩
  | e :: es => by
    if h : tail e = v then exact ⟨.found e true es h (.refl _),2,by simp; omega⟩
    else if k : head e = v then exact ⟨.found e false es k (.refl _),3,by simp; omega⟩
    else
      let next := pick tail head v es
      have bound : 5+next.ops≤5*((e::es).length+1) := by
        have := next.bound; simp only [List.length_cons]; omega
      match next.value with
      | .none free => exact ⟨.none (by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨h,k⟩
          · exact free _ hf),5+next.ops,bound⟩
      | .found f b rest start perm => exact ⟨.found f b (e :: rest) start
          ((List.Perm.swap ..).trans (perm.cons e)),5+next.ops,bound⟩

private structure Trail (tail head : E → V) (s : V) (es : List E) where
  edges : List (E × Bool)
  finish : V
  rest : List E
  perm : (edges.map Prod.fst ++ rest).Perm es
  flow : ∀ v, signedSum tail head edges v = mark s v - mark finish v
  free : Free tail head finish rest
  ops : ℕ
  bound : ops ≤ 9*(es.length+1)^2

private def grow (tail head : E → V) (s : V) (es : List E) : Trail tail head s es :=
  let trial := pick tail head s es
  match trial.value with
  | .none free => ⟨[],s,es,.refl _,fun v => by simp [signedSum],free,trial.ops+1,by
      nlinarith only [trial.bound,Nat.zero_le (es.length^2)]⟩
  | .found e b rest start perm =>
    have shorter : rest.length < es.length := by
      simpa only [← perm.length_eq,List.length_cons] using Nat.lt_succ_self rest.length
    let more := grow tail head (if b then head e else tail e) rest
    ⟨(e,b)::more.edges,more.finish,more.rest,(more.perm.cons e).trans perm,
      fun v => by
        change contribution tail head (e,b) v + signedSum tail head more.edges v = _
        rw [step,start,more.flow]
        omega, more.free,trial.ops+more.ops+3,by
          have eq := perm.length_eq
          simp only [List.length_cons] at eq
          have seek := trial.bound
          rw [←eq] at seek ⊢
          nlinarith only [seek,more.bound]⟩
termination_by es.length

private def reverseDirs (es : List (E × Bool)) := es.map (fun z => (z.1,!z.2))

private theorem reverse_edges (es : List (E × Bool)) :
    (reverseDirs es).map Prod.fst = es.map Prod.fst := by simp [reverseDirs,List.map_map,Function.comp_def]

private theorem reverse_flow (tail head : E → V) (es : List (E × Bool)) (v : V) :
    signedSum tail head (reverseDirs es) v = - signedSum tail head es v := by
  induction es with
  | nil => simp [reverseDirs,signedSum]
  | cons z zs ih =>
    obtain ⟨e,b⟩ := z
    change contribution tail head (e,!b) v + signedSum tail head (reverseDirs zs) v =
      -(contribution tail head (e,b) v + signedSum tail head zs v)
    rw [ih,step,step]
    cases b <;> simp <;> omega

private theorem free_flow {tail head : E → V} {v : V} (rs : List (E × Bool))
    (h : Free tail head v (rs.map Prod.fst)) : signedSum tail head rs v = 0 := by
  induction rs with
  | nil => rfl
  | cons z zs ih =>
    have hz := h z.1 (by simp)
    have rest := ih (fun e he => h e (by simp [he]))
    change contribution tail head z v + signedSum tail head zs v = _
    simp [contribution,hz,rest]

structure OrientationRead (tail head : E → V) (es : List E) where
  val : List (E × Bool)
  property : (val.map Prod.fst).Perm es ∧ ∀ v, |signedSum tail head val v| ≤ 1
  ops : ℕ
  bound : ops ≤ 32*(es.length+1)^3

/-- Both maximal trail searches use the same edge sequence that forms the
returned direction table. Count all endpoint tests and list construction
in these searches, as well as both appends and the reversal. -/
def orientEdgesWithWork (tail head : E → V) (es : List E) : OrientationRead tail head es :=
  match es with
  | [] => ⟨[],⟨.refl _,fun _ => by simp [signedSum]⟩,1,by norm_num⟩
  | e :: xs => by
    let right := grow tail head (head e) xs
    let left := grow tail head (tail e) right.rest
    have sizeR := right.perm.length_eq
    have sizeL := left.perm.length_eq
    have shorter : left.rest.length < (e :: xs).length := by
      simp only [List.length_append,List.length_map,List.length_cons] at sizeR sizeL ⊢
      omega
    let other := orientEdgesWithWork tail head left.rest
    let rest := other.val
    let rs := (e,true) :: (right.edges ++ reverseDirs left.edges ++ rest)
    have rp : (right.edges.map Prod.fst ++ (left.edges.map Prod.fst ++ rest.map Prod.fst)).Perm xs :=
      (((other.property.1.append_left _).trans left.perm).append_left _).trans right.perm
    refine ⟨rs,⟨?_,?_⟩,right.ops+left.ops+other.ops+4*(right.edges.length+left.edges.length+1),?_⟩
    · simpa only [rs,List.map_cons,List.map_append,reverse_edges,List.append_assoc] using rp.cons e
    · intro v
      have total : signedSum tail head rs v =
          (mark left.finish v - mark right.finish v) + signedSum tail head rest v := by
        change contribution tail head (e,true) v +
          signedSum tail head (right.edges ++ reverseDirs left.edges ++ rest) v = _
        have add (a b : List (E × Bool)) : signedSum tail head (a ++ b) v =
            signedSum tail head a v + signedSum tail head b v := by simp [signedSum]
        rw [add,add,reverse_flow,step,right.flow,left.flow]
        simp
        omega
      rw [total]
      have residual : ∀ w ∈ rest.map Prod.fst, w ∈ left.rest := fun w hw =>
        other.property.1.mem_iff.mp hw
      have clearL : Free tail head left.finish (rest.map Prod.fst) :=
        fun w hw => left.free w (residual w hw)
      have clearR : Free tail head right.finish (rest.map Prod.fst) :=
        fun w hw => right.free w (left.perm.mem_iff.mp (List.mem_append_right _ (residual w hw)))
      by_cases hl : left.finish = v
      · have zero := free_flow rest (hl ▸ clearL)
        simp only [mark,hl,if_true,zero,add_zero]
        split <;> decide
      · by_cases hr : right.finish = v
        · have zero := free_flow rest (hr ▸ clearR)
          simp [mark,hl,hr,zero]; decide
        · simpa [mark,hl,hr] using other.property.2 v
    · simp only [List.length_map,List.length_append] at sizeR sizeL
      have lr : left.rest.length ≤ xs.length := by omega
      have rr : right.rest.length ≤ xs.length := by omega
      have limbs : right.edges.length+left.edges.length+1≤xs.length+1 := by omega
      have sq := Nat.pow_le_pow_left (Nat.add_le_add_right rr 1) 2
      have cube := Nat.pow_le_pow_left (Nat.add_le_add_right lr 1) 3
      simp only [List.length_cons]
      nlinarith only [right.bound,left.bound,other.bound,sq,cube,limbs,Nat.zero_le (xs.length^2)]
termination_by es.length

/-- The direction bit records travel from tail to head. Distinct physical
edges retain their labels even when their endpoints agree. -/
def orientEdges (tail head : E → V) (es : List E) :
    {rs : List (E × Bool) // (rs.map Prod.fst).Perm es ∧ ∀ v, |signedSum tail head rs v| ≤ 1} :=
  let w := orientEdgesWithWork tail head es
  ⟨w.val,w.property⟩

end Multiflow.DoubleClique.LineFlow
