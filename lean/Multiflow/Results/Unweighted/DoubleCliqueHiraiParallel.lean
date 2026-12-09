import Multiflow.Results.Unweighted.DoubleCliqueHiraiSplit
import Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel

/-! A forward fork split for the two-clique transfer. If the first arm of
each row has the same external endpoint, identify the removed vertex with
that endpoint. Paths transport in both directions without changing their
terminal pairs, including paths passing through another terminal. -/
namespace Multiflow.DoubleClique.HiraiSplit
open HiraiPaths Island Sewing
variable {n m : ℕ} {G : Network n m} {v : Fin G.nV}

namespace Parallel
variable (D : FourFork G (fun _ => 1) v) (u : Fin G.nV) (away : u ≠ v)
    (common : ∀ i, D.neighbor (i,false) = u)

private noncomputable def survivor (x : Fin G.nV) (hx : x ≠ v) : Fin D.network.nV :=
  Fintype.equivFin (ForkRows.Survivor v) ⟨x,hx⟩

private noncomputable def imageV (x : Fin G.nV) : Fin D.network.nV :=
  if hx : x = v then survivor D u away else survivor D x hx

private def left (j : Fin G.nE) : Fin D.network.nE := j.castAdd 2
private def right (i : Fin 2) : Fin D.network.nE := i.natAdd G.nE

private theorem kept_edge {j : Fin G.nE} (h : ForkRows.kept (v := v) j) :
    D.network.edge (left D j) =
      (survivor D (G.edge j).1 h.1,survivor D (G.edge j).2 h.2) := by
  simp [left,FourFork.network,ForkRows.network,ForkRows.leg,ForkRows.oldLeg,h,survivor]

include common in
private theorem chord_edge (i : Fin 2) :
    D.network.edge (right D i) =
      (survivor D u away,survivor D (D.neighbor (i,true)) (D.away _)) := by
  simp [right,FourFork.network,ForkRows.network,ForkRows.leg,ForkRows.chord,FourFork.asRows,survivor,common]

private noncomputable def moveWalk {x y x' y' : Fin D.network.nV} (w : Walk D.network x y)
    (hx : x = x') (hy : y = y') : Walk D.network x' y' := hx ▸ hy ▸ w

private theorem price_move {x y x' y' : Fin D.network.nV} (w : Walk D.network x y)
    (hx : x = x') (hy : y = y') (l : Fin D.network.nE → ℕ) :
    (moveWalk D w hx hy).price l = w.price l := by subst x' y'; rfl

private def toll (j : Fin G.nE) (e : Fin D.network.nE) : ℕ :=
  (if ForkRows.kept (v := v) j ∧ left D j = e then 1 else 0) +
    ∑ i, if D.arm (i,true) = j ∧ right D i = e then 1 else 0

private theorem notKept (i) : ¬ForkRows.kept (v := v) (D.arm i) := by
  rcases D.joined i with h|h <;> simp [ForkRows.kept,h]

include common in
private theorem arm_walk (i : Fin 2 × Bool) :
    ∃ w : Walk D.network (imageV D u away v) (imageV D u away (D.neighbor i)),
      ∀ f, w.price (fun y => if y=f then 1 else 0) = toll D (D.arm i) f := by
  classical
  obtain ⟨i,b⟩ := i
  cases b with
  | false =>
    have eq : imageV D u away v = imageV D u away (D.neighbor (i,false)) := by
      simp [imageV,common,away]
    refine ⟨moveWalk D (.nil _) rfl eq,fun f => ?_⟩
    simp [price_move,Walk.price,toll,notKept]
  | true =>
    have j : D.network.Joins (right D i) (imageV D u away v) (imageV D u away (D.neighbor (i,true))) := by
      apply Or.inl
      simpa [imageV,D.away] using chord_edge D u away common i
    refine ⟨.cons (right D i) j (.nil _),fun f => ?_⟩
    unfold toll
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [Walk.price,notKept]

include common in
private theorem crossed (j : Fin G.nE) :
    ∃ w : Walk D.network (imageV D u away (G.edge j).1) (imageV D u away (G.edge j).2),
      ∀ f, w.price (fun y => if y=f then 1 else 0) = toll D j f := by
  classical
  by_cases kept : ForkRows.kept (v := v) j
  · have near : D.network.Joins (left D j) (imageV D u away (G.edge j).1) (imageV D u away (G.edge j).2) := by
      exact Or.inl (by simpa [imageV,kept.1,kept.2] using kept_edge D kept)
    have notArm (i : Fin 2) : D.arm (i,true) ≠ j := fun eq => notKept D (i,true) (eq ▸ kept)
    exact ⟨.cons (left D j) near (.nil _),fun f => by simp [Walk.price,toll,kept,notArm]⟩
  · obtain ⟨i,eq⟩ := D.cover j (by decide) (by by_contra! neg; exact kept neg)
    subst j
    obtain ⟨w,his⟩ := arm_walk D u away common i
    rcases D.joined i with xy | yx
    · refine ⟨moveWalk D w (congrArg (imageV D u away) (congrArg Prod.fst xy).symm)
          (congrArg (imageV D u away) (congrArg Prod.snd xy).symm),?_⟩
      intro f
      rw [price_move,his]
    · refine ⟨moveWalk D w.reverse (congrArg (imageV D u away) (congrArg Prod.fst yx).symm)
          (congrArg (imageV D u away) (congrArg Prod.snd yx).symm),?_⟩
      intro f
      rw [price_move,Walk.price_reverse,his]

private noncomputable def forward : WalkExpansion D.network G where
  vertex := imageV D u away
  terminal t := by
    simp [imageV,Ne.symm (D.ordinary t),survivor,FourFork.network,ForkRows.network]
  edge j := (crossed D u away common j).choose

private theorem disjoint (j : Fin G.nE) (i : Fin 2) : left D j ≠ right D i := by
  intro eq
  have hh := congrArg Fin.val eq
  change j.val = G.nE + i.val at hh
  omega

private theorem forward_budget (f : Fin D.network.nE) :
    ∑ j, (1 : ℕ) * (forward D u away common).traversals j f ≤ D.capacity f := by
  classical
  have rule (j : Fin G.nE) (k : Fin D.network.nE) :
      (forward D u away common).traversals j k = toll D j k :=
    (crossed D u away common j).choose_spec k
  have leq (i j : Fin G.nE) : left D i = left D j ↔ i=j :=
    ⟨fun eq => Fin.ext (congrArg (fun k : Fin (G.nE+2) => k.val) eq),congrArg _⟩
  have req (i j : Fin 2) : right D i = right D j ↔ i=j := by
    refine ⟨fun eq => Fin.ext ?_,congrArg _⟩
    have := congrArg Fin.val eq
    simpa [right] using this
  simp only [one_mul,rule]
  refine Fin.addCases (fun j => ?_) (fun i => ?_) f
  · change (∑ k, toll D k (left D j)) ≤ _
    have one (k : Fin G.nE) : toll D k (left D j) = if k=j then (if ForkRows.kept (v:=v) j then 1 else 0) else 0 := by
      by_cases h : k=j <;> simp_all [toll,leq,Ne.symm (disjoint D _ _)]
    simp [one,FourFork.capacity,ForkRows.capacity]
  · change (∑ k, toll D k (right D i)) ≤ _
    have one (k : Fin G.nE) : toll D k (right D i) = if k=D.arm (i,true) then 1 else 0 := by
      unfold toll
      rw [Fin.sum_univ_two]
      fin_cases i <;> simp [disjoint D,req,eq_comm]
    simp [one,FourFork.capacity,ForkRows.capacity]

include u away common in
/-- At parallel arms the physical full split is lossless in both directions,
without any dual certificate. The path table may pass through other terminals. -/
theorem indicator_iff (k : ℕ) : IndicatorGrid D.network D.capacity k ↔ IndicatorGrid G (fun _ => 1) k := by
  constructor
  · rintro ⟨F,valid,best,grid⟩
    obtain ⟨Q,qv,eq,qg⟩ := restore_fork D valid
    refine ⟨Q,qv,fun H hv => ?_,qg _ grid⟩
    obtain ⟨R,rv,re,_⟩ := transport (forward D u away common) (forward_budget D u away common) hv
    rw [eq,←re commodity]
    exact best R rv
  · rintro ⟨F,valid,best,grid⟩
    obtain ⟨Q,qv,eq,qg⟩ := transport (forward D u away common) (forward_budget D u away common) valid
    refine ⟨Q,qv,fun H hv => ?_,qg _ grid⟩
    obtain ⟨R,rv,re,_⟩ := restore_fork D hv
    rw [eq,←re commodity]
    exact best R rv

end Parallel

theorem reduce_parallel {v : Fin G.nV} (normal : UnitFour G (fun _ => 1))
    (ordinary : ∀ t, v ≠ G.terminal t) (noLoop : ∀ e : Fin G.nE, G.edge e ≠ (v,v))
    (parallel : ParallelAt G (fun _ => 1) v) :
    ∃ D : FourFork G (fun _ => 1) v, D.network.nV < G.nV ∧
      ∀ k, IndicatorGrid G (fun _ => 1) k ↔ IndicatorGrid D.network D.capacity k := by
  obtain ⟨D,u,away,common⟩ := FourFork.exists_common_neighbor normal ordinary (fun e _ => noLoop e) parallel
  exact ⟨D,D.fewer_vertices,fun k => (Parallel.indicator_iff D u away common k).symm⟩

end Multiflow.DoubleClique.HiraiSplit
