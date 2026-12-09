import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchPhase
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTaggedPartners

/-! Orient every path incident to a given terminal with that terminal
first. This preserves the scalar, all physical edge loads and every
rational denominator. Thus a permanently mixed slot must be ordinary. -/
namespace Multiflow.DoubleClique.Island.FrozenColorCache
open CornerColorLedger
open private grid_max from Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagValue
variable {n m : ℕ} {G : Network n m}

private def backward (u : Fin G.nV) : PhysicalSteps G → PhysicalSteps G
  | [] => []
  | (e,x)::xs => backward x xs++[(e,u)]

private theorem backwards {u v : Fin G.nV} (xs : PhysicalSteps G) (walk : G.WalksTo u xs v) :
    G.WalksTo v (backward u xs) u ∧ (backward u xs).map Prod.fst=(xs.map Prod.fst).reverse ∧
      v::(backward u xs).map Prod.snd=(u::xs.map Prod.snd).reverse := by
  induction xs generalizing u with
  | nil => change u=v at walk;subst v;exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨path,edges,vertices⟩ := ih walk.2
    have j : G.Joins x.1 x.2 u := Or.symm walk.1
    have append {a b w : Fin G.nV} (ps : PhysicalSteps G) (h : G.WalksTo a ps b)
        (e : Fin G.nE) (step : G.Joins e b w) : G.WalksTo a (ps++[(e,w)]) w := by
      induction ps generalizing a with
      | nil => change a=b at h;subst a;exact ⟨step,rfl⟩
      | cons q ps rec => exact ⟨h.1,rec h.2⟩
    refine ⟨append _ path _ j,?_,?_⟩
    · simp [backward,edges]
    · simp only [backward,List.map_append,List.map_cons,List.map_nil,List.reverse_cons]
      change (v::(backward x.2 xs).map Prod.snd)++[u]=_
      rw [vertices,List.reverse_cons]

private def reverse (p : Route G) : Route G := by
  have walk := (backwards p.steps p.walksTo).1
  have vertices := (backwards p.steps p.walksTo).2.2
  refine ⟨p.dst,p.src,p.distinct.symm,backward (G.terminal p.src) p.steps,walk,?_,?_⟩
  · rw [vertices];exact List.nodup_reverse.mpr p.simple
  · intro v mem
    have eq := congrArg (fun xs : List (Fin G.nV) => xs.tail.dropLast) vertices
    have nonempty : p.steps.map Prod.snd≠[] := by
      intro h
      have empty : p.steps=[] := List.map_eq_nil_iff.mp h
      have w := p.walksTo
      rw [empty] at w
      exact p.distinct (G.terminal_injective w)
    simp only [List.tail_cons,List.tail_reverse,List.dropLast_reverse,List.dropLast_cons_of_ne_nil nonempty] at eq
    apply p.interior v
    rw [eq] at mem
    simpa using mem

private theorem reverse_uses (p : Route G) (e : Fin G.nE) : (reverse p).uses e=p.uses e := by
  change ((backward _ p.steps).map Prod.fst).contains e=(p.steps.map Prod.fst).contains e
  rw [(backwards p.steps p.walksTo).2.1];simp

private def toward (s : Terminal n m) (p : Route G) : Route G := if p.dst=s then reverse p else p

private theorem toward_uses (s : Terminal n m) (p : Route G) (e : Fin G.nE) : (toward s p).uses e=p.uses e := by
  unfold toward;split <;> first | exact reverse_uses p e | rfl

private theorem toward_value (s : Terminal n m) (p : Route G) : dist (toward s p).src (toward s p).dst=dist p.src p.dst := by
  unfold toward
  split
  · change dist p.dst p.src=dist p.src p.dst
    cases p.src <;> cases p.dst <;> simp [dist,eq_comm]
  · rfl

private theorem toward_arm (s : Terminal n m) (e : Fin G.nE) (v : Fin G.nV) (arm : G.Joins e v (G.terminal s))
    (p : Route G) (use : p.uses e=true) : (toward s p).src=s := by
  rcases end_of_used_arm p arm use with h|h
  · rw [toward,if_neg (fun eq => p.distinct (h.symm.trans eq.symm))];exact h.symm
  · rw [toward,if_pos h.symm];exact h.symm

theorem no_terminal_arm (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (e : Fin G.nE) (s : Terminal n m)
    (v : Fin G.nV) (arm : G.Joins e v (G.terminal s)) : ¬Frozen c e := by
  intro frozen
  obtain ⟨k,hk,F,feas,grid,fee⟩ := grid_max G hn hm c
  let turn (x : Route G × ℝ) := (toward s x.1,x.2)
  let J := F.map turn
  have loadEq (j : Fin G.nE) : load J j=load F j := by
    simp only [J,turn,load,List.map_map,Function.comp_def,toward_uses]
  have valEq : value J=value F := by simp only [J,turn,value,List.map_map,Function.comp_def,toward_value]
  have ok : Optimal G c J := by
    refine ⟨⟨?_,fun j => (loadEq j).trans_le (feas.2 j)⟩,fun H hh => ?_⟩
    · intro x mem;obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem;exact feas.1 y hy
    · have bound := (OptimizedPricing.BoundedQuery.physical_optimum (G:=G) hn hm c).2 H hh
      rw [valEq];linarith
  have gr : OnGrid k J := by
    intro x mem;obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem;exact grid y hy
  have half := frozen k hk J ok gr (!terminalBlue s)
  have zero : traffic J e (some (!terminalBlue s))=0 := by
    change (J.map (fun x => (if x.1.uses e=true ∧ terminalBlue x.1.src=(!terminalBlue s) then 1 else 0)*x.2)).sum=0
    apply List.sum_eq_zero
    intro z mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    change (if (toward s x.1).uses e=true ∧ terminalBlue (toward s x.1).src=(!terminalBlue s) then _ else _)*_=0
    rw [toward_uses]
    split
    · next bad =>
      have impossible := bad.2
      rw [toward_arm s e v arm x.1 bad.1] at impossible
      cases z : terminalBlue s <;> simp [z] at impossible
    · simp
  linarith

theorem ordinary (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (e : Fin G.nE)
    (frozen : Frozen c e) : IsOrdinaryEdge G e := by
  constructor
  · intro s eq
    exact no_terminal_arm hn hm c e s (G.edge e).2 (Or.inr (Prod.ext eq rfl)) frozen
  · intro s eq
    exact no_terminal_arm hn hm c e s (G.edge e).1 (Or.inl (Prod.ext rfl eq)) frozen

end Multiflow.DoubleClique.Island.FrozenColorCache
