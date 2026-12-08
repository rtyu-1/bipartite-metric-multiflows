import Multiflow.Results.FixedDemands.DoubleCliqueTriangle

/-! Orient an actual six-terminal metric row for the prescribed-demand
reader. Physical edge numbers and multiplicity are unchanged. If the
opposite orientation is required, one pass records each edge with its
previous vertex and prepends it to the result. -/
namespace Multiflow.DoubleTriangleMetricRead

open Gamma
open private walk_iff from Multiflow.Results.FixedDemands.DoubleCliqueTriangle
variable {G : Instance}
private abbrev Step (G : Instance) := Fin G.nE × Fin G.nV

private def backward (u : Fin G.nV) : List (Step G) → List (Step G)
  | [] => []
  | (e,v)::xs => backward v xs ++ [(e,u)]

private def move (u : Fin G.nV) : List (Step G) → List (Step G) → ℕ → List (Step G) × ℕ
  | [],acc,work => (acc,work)
  | (e,v)::xs,acc,work => move v xs ((e,u)::acc) (work+1)

private theorem move_value (xs : List (Step G)) (u : Fin G.nV) (acc : List (Step G)) (work : ℕ) :
    move u xs acc work=(backward u xs ++ acc,work+xs.length) := by
  induction xs generalizing u acc work with
  | nil => simp [move,backward]
  | cons pair xs ih =>
    obtain ⟨e,v⟩ := pair
    simp only [move,ih,backward,List.append_assoc,List.cons_append,List.nil_append,List.length_cons]
    congr 1
    omega

private theorem backward_walk (u v : Fin G.nV) (xs : List (Step G)) (walk : G.WalksTo u xs v) :
    G.WalksTo v (backward u xs) u ∧
    v::(backward u xs).map Prod.snd=(u::xs.map Prod.snd).reverse ∧
    (backward u xs).map Prod.fst=(xs.map Prod.fst).reverse := by
  induction xs generalizing u with
  | nil =>
    change u=v at walk
    subst u
    exact ⟨rfl,rfl,rfl⟩
  | cons s xs ih =>
    obtain ⟨e,w⟩ := s
    obtain ⟨edge,tail⟩ := walk
    obtain ⟨rev,vertices,edges⟩ := ih w tail
    refine ⟨Gamma.walk_append _ _ rev (show G.WalksTo w [(e,u)] u from ⟨edge.symm,rfl⟩),?_,?_⟩
    · change v::(backward w xs ++ [(e,u)]).map Prod.snd=(u::w::xs.map Prod.snd).reverse
      rw [List.map_append,List.reverse_cons]
      change (v::(backward w xs).map Prod.snd)++[u]=(w::xs.map Prod.snd).reverse++[u]
      rw [vertices]
    · simp only [backward,List.map_append,List.map_cons,List.map_nil,List.reverse_cons,edges]

private def reverseRead (u v : Fin G.nV) (xs : List (Step G)) (hw : G.WalksTo u xs v)
    (nd : (u::xs.map Prod.snd).Nodup) :
    {r : List (Step G) × ℕ // G.WalksTo v r.1 u ∧ (v::r.1.map Prod.snd).Nodup ∧
      (∀e,(r.1.map Prod.fst).contains e=(xs.map Prod.fst).contains e) ∧ r.2=xs.length} := by
  refine ⟨move u xs [] 0,?_⟩
  obtain ⟨rev,vertices,edges⟩ := backward_walk u v xs hw
  simp only [move_value,List.append_nil,Nat.zero_add]
  refine ⟨rev,by rw [vertices]; exact List.nodup_reverse.mpr nd,?_,True.intro⟩
  intro e
  rw [edges,Bool.eq_iff_iff]
  simp only [List.contains_iff_mem,List.mem_reverse]

/-! The target data stay executable even when mathematical correctness is
proved by a disjunction. The direction bit is computed from the two actual
terminal indices before either walk proof is used. -/
private def same (h : Bool) (s t : Fin 3) (ne : s≠t) (xs : List (Step G))
    (hw : G.WalksTo (G.terminal h s) xs (G.terminal h t))
    (nd : (G.terminal h s::xs.map Prod.snd).Nodup) :
    {r : Route G × ℕ // (∀e,r.1.uses e=(xs.map Prod.fst).contains e) ∧ r.2≤xs.length} := by
  let k : Commodity := ⟨h,bankPair s t⟩
  if forward : (bankPair s t).left=s then
    have right : (bankPair s t).right=t := by
      rcases bankPair_ends s t ne with eq | eq
      · exact eq.2
      · exact False.elim (ne (forward.symm.trans eq.1))
    let p : Route G := ⟨k,xs,by simpa only [Instance.source,Instance.target,k,forward,right] using hw,
      by simpa only [Instance.source,k,forward] using nd⟩
    exact ⟨(p,0),fun _ => rfl,Nat.zero_le _⟩
  else
    have order : (bankPair s t).left=t ∧ (bankPair s t).right=s :=
      (bankPair_ends s t ne).resolve_left (fun eq => forward eq.1)
    let r := reverseRead _ _ xs hw nd
    let p : Route G := ⟨k,r.val.1,
      by simpa only [Instance.source,Instance.target,k,order.1,order.2] using r.property.1,
      by simpa only [Instance.source,k,order.1] using r.property.2.1⟩
    exact ⟨(p,r.val.2),r.property.2.2.1,r.property.2.2.2.le⟩

structure Read (p : DoubleClique.Route (DoubleClique.Triangle.network G)) where
  answer : {r : FreeRoute G // r.reward=2*DoubleClique.dist p.src p.dst ∧ ∀e,r.uses e=p.uses e}
  reverseSteps : ℕ
  stepBound : reverseSteps≤p.steps.length

def inspect (p : DoubleClique.Route (DoubleClique.Triangle.network G)) : Read p := by
  obtain ⟨s,t,ne,xs,walk,nd,interior⟩ := p
  have hw := (walk_iff G xs _ _).mp walk
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      have diff : i≠j := fun eq => ne (congrArg Sum.inl eq)
      let r := same false i j diff xs hw nd
      exact ⟨⟨.same r.val.1,by simp [FreeRoute.reward,DoubleClique.dist,diff],r.property.1⟩,r.val.2,r.property.2⟩
    | inr j =>
      exact ⟨⟨.cross ⟨i,j,xs,hw,nd⟩,rfl,fun _ => rfl⟩,0,Nat.zero_le _⟩
  | inr i =>
    cases t with
    | inl j =>
      let r := reverseRead _ _ xs hw nd
      exact ⟨⟨.cross ⟨j,i,r.val.1,r.property.1,r.property.2.1⟩,rfl,r.property.2.2.1⟩,
        r.val.2,r.property.2.2.2.le⟩
    | inr j =>
      have diff : i≠j := fun eq => ne (congrArg Sum.inr eq)
      let r := same true i j diff xs hw nd
      exact ⟨⟨.same r.val.1,by simp [FreeRoute.reward,DoubleClique.dist,diff],r.property.1⟩,r.val.2,r.property.2⟩

def free (p : DoubleClique.Route (DoubleClique.Triangle.network G)) := (inspect p).answer

/-- Bound the reversal by physical edges even when vertex numbering also
includes arbitrarily many isolated vertices. -/
theorem reverse_bound (p : DoubleClique.Route (DoubleClique.Triangle.network G)) :
    (inspect p).reverseSteps ≤ G.nE := by
  have walk := (walk_iff G p.steps _ _).mp p.walksTo
  have nd := Gamma.edges_nodup p.steps walk p.simple
  exact (inspect p).stepBound.trans (by
    simpa only [List.length_map,Fintype.card_fin] using nd.length_le_card)

end Multiflow.DoubleTriangleMetricRead
