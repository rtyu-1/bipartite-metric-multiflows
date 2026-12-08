import Multiflow.Results.Unweighted.DoubleCliqueHiraiExtended

/-! A degree-two sparse corner of the extended leg graph can be folded across
its square. On an unpinned physical component of its fibre this changes the
potential without increasing cost, even when some incident edges have zero capacity. -/
namespace Multiflow.DoubleClique.HiraiExtended
open HiraiPaths
open private adjacent reaches_origin from Multiflow.Results.Unweighted.DoubleCliqueHiraiExtended
open private HiraiRegions.adjacent from Multiflow.Results.Unweighted.DoubleCliqueHiraiRegions
open private HiraiGeometry.incident from Multiflow.Results.Unweighted.DoubleCliqueHiraiGeometry
variable {n m : ℕ} (s : Terminal n m) (a : Fin n) (b : Fin m)
    (h : s = .inl a ∨ s = .inr b)
local notation "corner" => Node.pAD s a b h
local notation "middle" => Node.q a b

private theorem corner_neighbor {v : Node n m} (adj : (graph n m).Adj corner v) :
    v = .qAD s a b h ∨ v = .p a b := by
  cases v <;> simp only [graph,adjacent,hard,smooth,HiraiRegions.graph,HiraiRegions.adjacent,
    HiraiGeometry.graph,HiraiGeometry.incident] at adj <;> simp_all

private theorem middle_neighbor {v : Node n m} (adj : (graph n m).Adj corner v) :
    (graph n m).Adj middle v := by
  obtain rfl|rfl := corner_neighbor s a b h adj
  · exact Or.inr ⟨rfl,h⟩
  · exact Or.inl ⟨rfl,rfl⟩

def foldCorner (u : Node n m) : Node n m := if u=corner then middle else u

private theorem fold_adj {u v : Node n m} (adj : (graph n m).Adj u v) :
    (graph n m).Adj (foldCorner s a b h u) (foldCorner s a b h v) := by
  by_cases eu : u=corner
  · subst u
    have ne : v ≠ corner := fun eq => (graph n m).loopless _ (eq ▸ adj)
    simpa only [foldCorner,ite_true,ite_false,if_neg ne,if_pos rfl] using middle_neighbor s a b h adj
  by_cases ev : v=corner
  · subst v
    simpa only [foldCorner,if_neg eu,if_pos rfl] using
      (graph n m).symm (middle_neighbor s a b h ((graph n m).symm adj))
  simpa [foldCorner,eu,ev] using adj

/-- The square has a nonexpansive fold that fixes all other extended vertices. -/
theorem fold_distance (hn : 0<n) (hm : 0<m) (u v : Node n m) :
    (graph n m).dist (foldCorner s a b h u) (foldCorner s a b h v) ≤ (graph n m).dist u v := by
  let f : graph n m →g graph n m := ⟨foldCorner s a b h,fun hv => fold_adj s a b h hv⟩
  have conn := (reaches_origin hn hm u).trans (reaches_origin hn hm v).symm
  obtain ⟨w,hw⟩ := conn.exists_walk_length_eq_dist
  simpa [f,hw] using SimpleGraph.dist_le (w.map f)

variable {G : Network n m}

/-- Connectivity among vertices with the specified sparse label using
positive-capacity physical edges only. -/
def CornerLink (c : Fin G.nE → ℕ) (ρ : Fin G.nV → Node n m) (u v : Fin G.nV) : Prop :=
  ρ u = corner ∧ ρ v = corner ∧ ∃ e, 0 < c e ∧ G.Joins e u v

def Anchored (c : Fin G.nE → ℕ) (ρ : Fin G.nV → Node n m) (v : Fin G.nV) : Prop :=
  Relation.ReflTransGen (CornerLink s a b h c ρ) v (G.terminal s)

/-- Remove every component of this sparse corner's fibre except the one
attached to its unique possible original terminal. -/
noncomputable def sweepCorner (c : Fin G.nE → ℕ) (ρ : Fin G.nV → Node n m) (v : Fin G.nV) : Node n m :=
  open scoped Classical in
  if ρ v = corner ∧ ¬ Anchored s a b h c ρ v then middle else ρ v

theorem sweep_pins (c : Fin G.nE → ℕ) (ρ : Fin G.nV → Node n m)
    (pin : ∀ t, region t (ρ (G.terminal t))) (t : Terminal n m) :
    sweepCorner s a b h c ρ (G.terminal t) = ρ (G.terminal t) := by
  classical
  apply if_neg
  rintro ⟨eq,missing⟩
  have eqs := (pin t).2
  rw [eq] at eqs
  have same : s = t := HiraiGeometry.Node.terminal.inj eqs
  subst t
  exact missing .refl

theorem sweep_anchored (c : Fin G.nE → ℕ) (ρ : Fin G.nV → Node n m) {v : Fin G.nV}
    (survives : sweepCorner s a b h c ρ v = corner) : ρ v = corner ∧ Anchored s a b h c ρ v := by
  classical
  unfold sweepCorner at survives
  split at survives
  · contradiction
  · simp_all

theorem sweep_cost (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (ρ : Fin G.nV → Node n m) :
    dualCost G c (legLength G (sweepCorner s a b h c ρ)) ≤ dualCost G c (legLength G ρ) := by
  classical
  apply Finset.sum_le_sum
  intro e _
  by_cases zero : c e = 0
  · simp [zero]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  let u := (G.edge e).1
  let v := (G.edge e).2
  have equiv (hu : ρ u = corner) (hv : ρ v = corner) :
      Anchored s a b h c ρ u ↔ Anchored s a b h c ρ v := by
    have raw : G.Joins e u v := Or.inl (Prod.ext rfl rfl)
    have uv : CornerLink s a b h c ρ u v := ⟨hu,hv,e,Nat.pos_of_ne_zero zero,raw⟩
    have vu : CornerLink s a b h c ρ v u := ⟨hv,hu,e,Nat.pos_of_ne_zero zero,Or.symm raw⟩
    exact ⟨fun hu => hu.head vu,fun hv => hv.head uv⟩
  suffices le : (graph n m).dist (sweepCorner s a b h c ρ u) (sweepCorner s a b h c ρ v) ≤
        (graph n m).dist (ρ u) (ρ v) by dsimp only [legLength]; exact_mod_cast le
  by_cases hu : ρ u = corner <;> by_cases hv : ρ v = corner
  · have same := equiv hu hv
    by_cases anchored : Anchored s a b h c ρ u
    · simp [sweepCorner,hu,hv,anchored,same.mp anchored]
    · have absent : ¬ Anchored s a b h c ρ v := fun z => anchored (same.mpr z)
      simp [sweepCorner,hu,hv,anchored,absent,SimpleGraph.dist_self]
  · by_cases anchored : Anchored s a b h c ρ u
    · simp [sweepCorner,hu,hv,anchored]
    · simpa [sweepCorner,foldCorner,hu,hv,anchored] using fold_distance s a b h hn hm (ρ u) (ρ v)
  · by_cases anchored : Anchored s a b h c ρ v
    · simp [sweepCorner,hu,hv,anchored]
    · simpa [sweepCorner,foldCorner,hu,hv,anchored] using fold_distance s a b h hn hm (ρ u) (ρ v)
  · simp [sweepCorner,hu,hv]

/-- The original extended optimizer and all its grid weights remain valid
after clearing the unanchored components. Equality follows from weak duality. -/
theorem sweep_certificate (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (ρ : Fin G.nV → Node n m)
    (pin : ∀ t, region t (ρ (G.terminal t))) {F : Paths G} (valid : Valid c F)
    (tight : pathValue reward F = dualCost G c (legLength G ρ)) :
    (∀ t, region t (sweepCorner s a b h c ρ (G.terminal t))) ∧
    pathValue reward F = dualCost G c (legLength G (sweepCorner s a b h c ρ)) ∧
    ∀ v, sweepCorner s a b h c ρ v = corner → Anchored s a b h c ρ v := by
  have pins (t) : region t (sweepCorner s a b h c ρ (G.terminal t)) := by
    rw [sweep_pins s a b h c ρ pin]
    exact pin t
  refine ⟨pins,le_antisymm (weak_duality hn hm _ pins valid) ?_,fun _ he => (sweep_anchored s a b h c ρ he).2⟩
  exact (sweep_cost s a b h hn hm c ρ).trans_eq tight.symm

end Multiflow.DoubleClique.HiraiExtended
