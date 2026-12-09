import Multiflow.Results.Unweighted.DoubleCliqueHiraiRegions

/-! Leg distances in Hirai's first complex in signed diagonal coordinates. -/
namespace Multiflow.DoubleClique.HiraiStar

open HiraiRegions
variable {n m : ℕ}

/-- The centre, two terminal points, midpoint, and anticlique tip
of the square associated with a single red-blue pair. -/
inductive Kind where
  | center | left | right | midpoint | tip
  deriving DecidableEq

def Kind.node (k : Kind) (a : Fin n) (b : Fin m) : Node n m :=
  match k with
  | .center => .core .center
  | .left => .core (.terminal (.inl a))
  | .right => .core (.terminal (.inr b))
  | .midpoint => .core (.mid a b)
  | .tip => .tip a b

def Kind.u : Kind → ℝ
  | .center => 0
  | .tip => 2
  | _ => 1

def Kind.v : Kind → ℝ
  | .left => 1
  | .right => -1
  | _ => 0

/-- The first diagonal coordinate after reflecting the mismatched star branches. -/
noncomputable def reframeU (a : Fin n) (b : Fin m) (a' : Fin n) (b' : Fin m)
    (u v : ℝ) : ℝ :=
  if a = a' then (if b = b' then u else v) else if b = b' then -v else -u

/-- The second diagonal coordinate in the same frame. -/
noncomputable def reframeV (a : Fin n) (b : Fin m) (a' : Fin n) (b' : Fin m)
    (u v : ℝ) : ℝ :=
  if a = a' then (if b = b' then v else u) else if b = b' then -u else -v


/- Two pairs of branches involve at most two red and two blue names.
Every path in this small template maps edge by edge into the supply of leg nodes. -/
private inductive Template where
  | center | left (i : Bool) | right (j : Bool) | mid (i j : Bool) | tip (i j : Bool)
  deriving DecidableEq

private def code : Kind → Bool → Bool → Template
  | .center, _, _ => .center
  | .left, i, _ => .left i
  | .right, _, j => .right j
  | .midpoint, i, j => .mid i j
  | .tip, i, j => .tip i j

private def Template.node (i : Bool → Fin n) (j : Bool → Fin m) : Template → Node n m
  | .center => .core .center
  | .left a => .core (.terminal (.inl (i a)))
  | .right b => .core (.terminal (.inr (j b)))
  | .mid a b => .core (.mid (i a) (j b))
  | .tip a b => .tip (i a) (j b)

private def next : Template → List Template
  | .center => [.mid false false, .mid false true, .mid true false, .mid true true]
  | .left i => [.mid i false, .mid i true]
  | .right j => [.mid false j, .mid true j]
  | .mid i j => [.center, .left i, .right j, .tip i j]
  | .tip i j => [.mid i j]

private theorem next_adj (i : Bool → Fin n) (j : Bool → Fin m) (s t : Template)
    (h : t ∈ next s) : (graph n m).Adj (s.node i j) (t.node i j) := by
  cases s <;> simp only [next,List.mem_cons,List.not_mem_nil,or_false] at h
  case center => rcases h with rfl | rfl | rfl | rfl <;> trivial
  case left => rcases h with rfl | rfl <;> exact Or.inl rfl
  case right => rcases h with rfl | rfl <;> exact Or.inr rfl
  case mid =>
    rcases h with rfl | rfl | rfl | rfl
    · trivial
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rfl
  case tip => subst t; rfl

/-- Finite search for a walk with at most the specified number of legs. -/
private def within : ℕ → Template → Template → Bool
  | 0, s, t => decide (s = t)
  | d+1, s, t => decide (s = t) || (next s).any fun v => within d v t

private theorem within_sound (i : Bool → Fin n) (j : Bool → Fin m) (d : ℕ)
    (s t : Template) (h : within d s t = true) :
    ∃ w : (graph n m).Walk (s.node i j) (t.node i j), w.length ≤ d := by
  induction d generalizing s with
  | zero =>
    have eq : s = t := of_decide_eq_true h
    subst s
    exact ⟨.nil,le_rfl⟩
  | succ d ih =>
    rcases Bool.or_eq_true_iff.mp h with he | hs
    · have eq : s = t := of_decide_eq_true he
      subst s
      exact ⟨.nil,Nat.zero_le _⟩
    · obtain ⟨v,mem,hit⟩ := List.any_eq_true.mp hs
      obtain ⟨w, hw⟩ := ih v hit
      exact ⟨w.cons (next_adj i j _ _ mem),Nat.succ_le_succ hw⟩

private def zU : Kind → ℤ
  | .center => 0
  | .tip => 2
  | _ => 1

private def zV : Kind → ℤ
  | .left => 1
  | .right => -1
  | _ => 0

private def signedU (red blue : Bool) (u v : ℤ) : ℤ :=
  if red then (if blue then -u else -v) else if blue then v else u

private def signedV (red blue : Bool) (u v : ℤ) : ℤ :=
  if red then (if blue then -v else -u) else if blue then u else v

private def legBound (red blue : Bool) (k q : Kind) : ℕ :=
  (zU k - signedU red blue (zU q) (zV q)).natAbs +
    (zV k - signedV red blue (zU q) (zV q)).natAbs

private theorem template_walk (red blue : Bool) (k q : Kind) :
    within (legBound red blue k q) (code k false false) (code q red blue) = true := by
  cases red <;> cases blue <;> cases k <;> cases q <;> decide

private theorem cast_zU (k : Kind) : (zU k : ℝ) = k.u := by cases k <;> norm_num [zU,Kind.u]
private theorem cast_zV (k : Kind) : (zV k : ℝ) = k.v := by cases k <;> norm_num [zV,Kind.v]

private theorem actual_bound (a : Fin n) (b : Fin m) (a' : Fin n) (b' : Fin m)
    (k q : Kind) :
    (legBound (decide (a ≠ a')) (decide (b ≠ b')) k q : ℝ) =
      |k.u - reframeU a b a' b' q.u q.v| + |k.v - reframeV a b a' b' q.u q.v| := by
  unfold legBound
  rw [Nat.cast_add,Int.cast_natAbs,Int.cast_natAbs,Int.cast_abs,Int.cast_abs,Int.cast_sub,Int.cast_sub]
  by_cases red : a = a' <;> by_cases blue : b = b' <;>
    simp [signedU,signedV,reframeU,reframeV,red,blue,cast_zU,cast_zV]

private theorem code_node (i : Bool → Fin n) (j : Bool → Fin m) (k : Kind)
    (r s : Bool) : (code k r s).node i j = k.node (i r) (j s) := by cases k <;> rfl

/-- A shortest path between two square nodes uses at most their signed
diagonal distance, including when either or both of the branch names change. -/
theorem distance_le (a : Fin n) (b : Fin m) (a' : Fin n) (b' : Fin m) (k q : Kind) :
    ((graph n m).dist (k.node a b) (q.node a' b') : ℝ) ≤
      |k.u - reframeU a b a' b' q.u q.v| + |k.v - reframeV a b a' b' q.u q.v| := by
  let i : Bool → Fin n := fun t => if t then a' else a
  let j : Bool → Fin m := fun t => if t then b' else b
  let r := decide (a ≠ a')
  let s := decide (b ≠ b')
  have hi : i r = a' := by by_cases h : a = a' <;> simp [i,r,h]
  have hj : j s = b' := by by_cases h : b = b' <;> simp [j,s,h]
  obtain ⟨walk,le⟩ := within_sound i j _ _ _ (template_walk r s k q)
  have bound := (SimpleGraph.dist_le walk).trans le
  rw [code_node,code_node,hi,hj] at bound
  rw [← actual_bound]
  exact_mod_cast bound

end Multiflow.DoubleClique.HiraiStar
