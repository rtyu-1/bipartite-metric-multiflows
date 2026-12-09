import Multiflow.Complexity.Pricing.DoubleCliqueExactNewtonDenominator

/-! A physical network for the scalar obstruction: one edge between opposite
terminals, the other four terminals and arbitrarily many isolated vertices. -/
namespace Multiflow.DoubleClique.ExactNewtonDenominator

open OptimizedPricing OptimizedPricing.SparseNewton OptimizedPricing.SparseNewton.Barrier
open Multiflow.AlgorithmArithmeticSparse

private def terminalIndex (extra : ℕ) (t : Terminal 3 3) : Fin (6+extra) :=
  (finSumFinEquiv t).castAdd extra

def witnessGraph (extra : ℕ) : Network 3 3 where
  nV := 6 + extra
  nE := 1
  edge _ := (terminalIndex extra (.inl 0), terminalIndex extra (.inr 0))
  terminal := terminalIndex extra
  terminal_injective := by
    intro a b eq
    apply finSumFinEquiv.injective
    exact Fin.ext (congrArg (fun z : Fin (6+extra) => z.val) eq)

def witnessEdge (extra : ℕ) : Fin (witnessGraph extra).nE := ⟨0, by change 0 < 1; decide⟩

theorem witness_row_count (extra : ℕ) : (rows (witnessGraph extra)).length = 72+10*extra := by
  rw [row_count]
  simp only [dim, show k 3 3 = 5 by norm_num [k, Nat.log2], witnessGraph]
  omega

private def axis (d : ℕ) (e : Fin d) : Vec d := Vector.ofFn fun j => if j=e then 1 else 0

private def dirIndex (t : ℕ) := index (witnessGraph t) (.inl (witnessEdge t))

private theorem term_fixed (G : Network p q) (t : Terminal p q) : fixed G (G.terminal t) = true := by
  simp [fixed, show ∃ s, G.terminal s = G.terminal t from ⟨t,rfl⟩]

private theorem signed_difference (i : Coordinate 3 3) :
    terminalValue i (.inr (0 : Fin 3)) - terminalValue i (.inl (0 : Fin 3)) = 1 ∨
    terminalValue i (.inr (0 : Fin 3)) - terminalValue i (.inl (0 : Fin 3)) = -1 := by
  rcases i with u | (u|u)
  · exact Or.inl rfl
  · left
    change 0 - (if (0:ℕ).testBit u.val then 1 else -1 : ℤ) = 1
    simp
  · right
    change (if (0:ℕ).testBit u.val then 1 else -1 : ℤ) - 0 = -1
    simp

private def ratio {d} (x v : Vec d) (c : Constraint d) : ℚ := rowDot c.terms v / slack c x

private theorem box_sum {d : ℕ} (x : Vec d) (e : Fin d) (f : ℚ → ℚ) (zero : f 0 = 0) :
    (((List.finRange d).flatMap (fun j => [lower j, upper j])).map
      (fun c => f (ratio x (axis d e) c))).sum =
    f (1/x[e.val]) + f (-1/(8-x[e.val])) := by
  have single (j : Fin d) :
      f (ratio x (axis d e) (lower j)) + f (ratio x (axis d e) (upper j)) =
      if j=e then f (1/x[e.val]) + f (-1/(8-x[e.val])) else 0 := by
    by_cases eq : j=e
    · subst j
      simp [ratio,lower,upper,slack,rowDot,scalar,axis, show ∀ z : ℚ, -z - -8 = 8-z by intro z;ring]
    · simp [ratio,lower,upper,slack,rowDot,scalar,axis,eq,zero]
  have any (l : List (Fin d)) :
      ((l.flatMap (fun j => [lower j, upper j])).map (fun c => f (ratio x (axis d e) c))).sum =
      (l.map fun j => if j=e then f (1/x[e.val]) + f (-1/(8-x[e.val])) else 0).sum := by
    induction l with
    | nil => rfl
    | cons j js ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero,single,ih]
  rw [any, ← List.ofFn_eq_map]
  simp [Fin.sum_ofFn]

private theorem edge_axis_ratio (t : ℕ) (x : Vec (dim (witnessGraph t)))
    (i : Coordinate 3 3) (a b : Terminal 3 3) :
    let G := witnessGraph t
    let e := witnessEdge t
    let v := axis (dim G) (dirIndex t)
    ratio x v (edgeRow G i e (G.terminal a) (G.terminal b)) =
      1/(length G x e - ((terminalValue i b - terminalValue i a : ℤ):ℚ)) := by
  simp [ratio, edgeRow,freeTerms,offset,term_fixed,start_pin,rowDot,slack,scalar,axis,dirIndex,length]

private theorem edge_pair_sum (t : ℕ) (x : Vec (dim (witnessGraph t)))
    (i : Coordinate 3 3) (f : ℚ → ℚ) :
    let G := witnessGraph t
    let e := witnessEdge t
    let z := length G x e
    ((both G i e).map (fun c => f (ratio x (axis (dim G) (dirIndex t)) c))).sum =
      f (1/(z-1)) + f (1/(z+1)) := by
  let G := witnessGraph t
  let e := witnessEdge t
  let z := length G x e
  let v := axis (dim G) (dirIndex t)
  let a : Terminal 3 3 := Sum.inl 0
  let b : Terminal 3 3 := Sum.inr 0
  change f (ratio x v (edgeRow G i e (G.terminal a) (G.terminal b))) +
    (f (ratio x v (edgeRow G i e (G.terminal b) (G.terminal a))) + 0) = _
  rw [edge_axis_ratio,edge_axis_ratio,add_zero]
  have swap : terminalValue i a-terminalValue i b = -(terminalValue i b-terminalValue i a) := by ring
  rw [swap]
  rcases signed_difference i with eq|eq
  · change terminalValue i b - terminalValue i a = _ at eq
    rw [eq]
    simp
  · change terminalValue i b - terminalValue i a = _ at eq
    rw [eq]
    simp [add_comm]

private theorem ratio_sum (t : ℕ) (x : Vec (dim (witnessGraph t))) (f : ℚ → ℚ) (zero : f 0=0) :
    let G := witnessGraph t
    let z := length G x (witnessEdge t)
    (∑ j : RowIndex G, f (relative G x (axis (dim G) (dirIndex t)) j)) =
      5*(f (1/(z-1)) + f (1/(z+1))) + (f (1/z) + f (-1/(8-z))) := by
  let G := witnessGraph t
  let d := dim G
  let v := axis d (dirIndex t)
  let z := length G x (witnessEdge t)
  let F := f (1/(z-1)) + f (1/(z+1))
  have geo (js : List (Fin (k 3 3))) :
      ((js.flatMap fun j => (List.finRange G.nE).flatMap (both G (number.symm j))).map
          (fun c => f (ratio x v c))).sum = (js.length:ℚ)*F := by
    have range : List.finRange G.nE = [witnessEdge t] := rfl
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons, Nat.cast_add_one,ih]
      rw [range]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      change _ + js.length*F = _
      rw [edge_pair_sum]
      dsimp [F,z,G]
      ring
  have indexed (cs : List (Constraint d)) (f' : Constraint d → ℚ) :
      (cs.map f').sum = ∑ i : Fin cs.length, f' cs[i.val] := by
    rw [←List.ofFn_getElem_eq_map, Fin.sum_ofFn]
  change (∑ j : Fin (rows G).length, f (ratio x v (rows G)[j.val])) = _
  rw [←indexed (rows G) (fun c => f (ratio x v c))]
  unfold rows
  rw [List.map_append,List.sum_append,geo,box_sum _ _ _ zero,List.length_finRange]
  have hk : k 3 3 = 5 := by norm_num [k,Nat.log2]
  rw [hk]
  rfl

private theorem edge_interval (t : ℕ) (x : Vec (dim (witnessGraph t)))
    (inter : interior (witnessGraph t) x) :
    1 < length (witnessGraph t) x (witnessEdge t) ∧ length (witnessGraph t) x (witnessEdge t) < 8 := by
  let G := witnessGraph t
  let e := witnessEdge t
  let j := dirIndex t
  let i : Coordinate 3 3 := Sum.inl ()
  let a : Terminal 3 3 := Sum.inl 0
  let b : Terminal 3 3 := Sum.inr 0
  let r := edgeRow G i e (G.terminal a) (G.terminal b)
  have mem : r ∈ rows G := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨number i,List.mem_finRange _,?_⟩
    rw [Equiv.symm_apply_apply]
    exact List.mem_flatMap.mpr ⟨e,List.mem_finRange _,List.mem_cons_self⟩
  have u : upper j ∈ rows G := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,by simp⟩
  have low := inter r mem
  change 0 < slack (edgeRow G i e (G.terminal a) (G.terminal b)) x at low
  rw [edge_slack, potential_pin, potential_pin] at low
  have z : terminalValue i a = 0 := rfl
  have o : terminalValue i b = 1 := rfl
  rw [z,o] at low
  have hi := inter (upper j) u
  change _ ∧ x[j.val] < 8
  simp only [slack,rowDot,upper,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    scalar, Bool.false_eq_true,if_false, neg_one_mul,add_zero] at hi
  constructor
  · change 1 < length G x e
    push_cast at low
    linarith
  · linarith

/-- The physical zero-objective Newton decrement dominates the scalar edge
decrement on this graph. This holds at every strict interior point, with
arbitrary values at the isolated vertex coordinates. -/
theorem edge_geometry (extra : ℕ) (x : Vec (dim (witnessGraph extra)))
    (hx : interior (witnessGraph extra) x) :
    let G := witnessGraph extra
    let z := length G x (witnessEdge extra)
    1 < z ∧ z < 8 ∧
      (score z)^2 / curvature z ≤ energy G x (direction G x (Vector.replicate _ 0)).value := by
  let G := witnessGraph extra
  let z := length G x (witnessEdge extra)
  let a := axis (dim G) (dirIndex extra)
  let q := Vector.replicate (dim G) (0:ℚ)
  let v := (direction G x q).value
  obtain ⟨lo,hi⟩ := edge_interval extra x hx
  have pos : 0 < curvature z := by
    have ez : 0 < z := lt_trans (by norm_num) lo
    unfold curvature
    positivity
  have ss : (∑ j : RowIndex G,relative G x a j) = score z := by
    have id := ratio_sum extra x (fun y => y) rfl
    change _ = _ at id
    refine id.trans ?_
    change 5*(1/(z-1)+1/(z+1))+(1/z+ -1/(8-z))=score z
    unfold score
    ring
  have hh : energy G x a = curvature z := by
    have id := ratio_sum extra x (fun y => y^2) (by norm_num)
    refine id.trans ?_
    change 5*((1/(z-1))^2+(1/(z+1))^2)+((1/z)^2+(-1/(8-z))^2)=curvature z
    simp only [div_pow, one_pow,neg_sq]
    unfold curvature
    ring
  have test := tested G hx q a
  have az : pairing a q = 0 := by simp [pairing,q]
  rw [az,neg_zero,zero_add,ss] at test
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (relative G x a) (relative G x v)
  change (∑ j, relative G x a j * relative G x v j)^2 ≤ energy G x a * energy G x v at cs
  rw [test,hh] at cs
  exact ⟨lo,hi,(div_le_iff₀ pos).mpr (by simpa [mul_comm] using cs)⟩

end Multiflow.DoubleClique.ExactNewtonDenominator
