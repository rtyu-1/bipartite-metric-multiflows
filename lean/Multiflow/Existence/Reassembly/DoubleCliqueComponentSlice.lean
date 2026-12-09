import Multiflow.Existence.Reductions.DoubleCliqueNaturalReduction
import Multiflow.Existence.Reductions.DoubleCliqueNormalizedObstruction

/-! A vertex-induced piece retains all true terminals and its original physical
edge indices. Every discarded index is a zero-capacity loop on a true terminal. -/
namespace Multiflow.DoubleClique.Island
open Sewing
noncomputable section
variable {n m k : ℕ} {G : Network n m}

/-- The true terminals belong to every component piece. -/
structure ComponentSlice (G : Network n m) where
  vertices : Finset (Fin G.nV)
  terminals : ∀ t, G.terminal t ∈ vertices
  base : Terminal n m

namespace ComponentSlice
variable (S : ComponentSlice G)
abbrev Vertex := {u : Fin G.nV // u ∈ S.vertices}
def num := Fintype.equivFin S.Vertex
def keep (e : Fin G.nE) : Prop := (G.edge e).1 ∈ S.vertices ∧ (G.edge e).2 ∈ S.vertices
instance (e : Fin G.nE) : Decidable (S.keep e) := inferInstanceAs
  (Decidable ((G.edge e).1 ∈ S.vertices ∧ (G.edge e).2 ∈ S.vertices))

private structure Leg (S : ComponentSlice G) where
  ends : S.Vertex × S.Vertex
  walk : Walk G ends.1.val ends.2.val

private def legData (e : Fin G.nE) : Leg S :=
  if h : S.keep e then ⟨(⟨_,h.1⟩,⟨_,h.2⟩),.cons e (Or.inl (Prod.ext rfl rfl)) (.nil _)⟩ else
    ⟨(⟨_,S.terminals S.base⟩,⟨_,S.terminals S.base⟩),.nil _⟩

private abbrev endPair (e : Fin G.nE) := (S.legData e).ends

def network : Network n m where
  nV := Fintype.card S.Vertex
  nE := G.nE
  edge e := (S.num (S.endPair e).1,S.num (S.endPair e).2)
  terminal t := S.num ⟨G.terminal t,S.terminals t⟩
  terminal_injective _ _ h := G.terminal_injective (congrArg Subtype.val (S.num.injective h))

def mask (c : Fin G.nE → ℕ) (e : Fin G.nE) := if S.keep e then c e else 0

theorem fewer {u : Fin G.nV} (miss : u ∉ S.vertices) : S.network.nV < G.nV := by
  simpa [network] using Fintype.card_subtype_lt (p := fun x : Fin G.nV => x ∈ S.vertices) miss

theorem ordinary_at (u : S.Vertex) :
    (∀ t, S.num u ≠ S.network.terminal t) ↔ ∀ t, u.val ≠ G.terminal t := by
  simp [network,Subtype.ext_iff]

theorem degree_at (c : Fin G.nE → ℕ) (u : S.Vertex) :
    degree S.network (S.mask c) (S.num u) = degree G (S.mask c) u.val := by
  unfold degree
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : S.keep e <;> simp [mask,network,endPair,legData,h,Subtype.ext_iff]

theorem mass_le (c : Fin G.nE → ℕ) : ordinaryMass S.network (S.mask c) ≤ ordinaryMass G c := by
  unfold ordinaryMass
  apply Finset.sum_le_sum
  intro e _
  by_cases h : S.keep e
  · simp [IsOrdinaryEdge,network,endPair,legData,h,mask,Subtype.ext_iff]
  · simp [mask,h]

theorem normal (c : Fin G.nE → ℕ) (norm : UnitFour G c)
    (closed : ∀ u : S.Vertex, (∀ t, u.val ≠ G.terminal t) → ∀ e, 0 < c e →
      ((G.edge e).1 = u.val ∨ (G.edge e).2 = u.val) → S.keep e) :
    UnitFour S.network (S.mask c) := by
  constructor
  · intro e
    by_cases h : S.keep e <;> simp [mask,h,norm.1]
  · intro v hv
    obtain ⟨u,rfl⟩ := S.num.surjective v
    have ord := (S.ordinary_at u).1 hv
    rw [S.degree_at,← norm.2 u.val ord]
    unfold degree
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : S.keep e
    · simp [mask,h]
    by_cases pos : 0 < c e
    · have none := mt (closed u ord e pos) h
      push_neg at none
      simp [none.1,none.2]
    · have zero : c e = 0 := by omega
      simp [mask,zero]

private def leg (e : Fin G.nE) := (S.legData e).walk

private def castWalk {x y x' y' : Fin G.nV} (p : Walk G x y) (a : x = x') (b : y = y') :
    Walk G x' y' := a ▸ b ▸ p

private theorem cost_cast {x y x' y' : Fin G.nV} (p : Walk G x y) (a : x = x') (b : y = y')
    (l : Fin G.nE → ℕ) : (castWalk p a b).price l = p.price l := by subst x'; subst y'; rfl

def expansion : WalkExpansion G S.network where
  vertex u := (S.num.symm u).val
  terminal t := by simp [network]
  edge e := castWalk (S.leg e) (by simp [network]) (by simp [network])

private theorem leg_price (e : Fin G.nE) (l : Fin G.nE → ℕ) :
    (S.leg e).price l = if S.keep e then l e else 0 := by
  let fee (p : Leg S) := p.walk.price l
  change fee (S.legData e) = _
  unfold legData
  split <;> rename_i h <;> simp [h,fee,Walk.price]

private theorem capacity_account (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    ∑ j, S.mask c j * S.expansion.traversals j e ≤ S.mask c e := by
  simp only [expansion,WalkExpansion.traversals,cost_cast,leg_price]
  have term (j : Fin G.nE) : S.mask c j * (if S.keep j then (if j=e then 1 else 0) else 0) =
      if j = e then S.mask c j else 0 := by
    by_cases eq : j=e
    · subst j
      by_cases h : S.keep e <;> simp [mask,h]
    · simp [eq]
  simp_rw [term]
  simp

def extend (g : Pinned S.network) : Pinned G :=
  ⟨fun x => if h : x ∈ S.vertices then g.val (S.num ⟨x,h⟩) else natural S.base,
    fun t => by simpa [S.terminals t,network] using g.property t⟩

theorem cost_extend (c : Fin G.nE → ℕ) (g : Pinned S.network) :
    pinnedCost (S.mask c) (S.extend g) = pinnedCost (G:=S.network) (S.mask c) g := by
  unfold pinnedCost dualCost
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : S.keep e
  · simp [mask,h,lengthOf,extend,network,endPair,legData,h.1,h.2]
  · simp [mask,h]

/-- Restoring an optimum on the compact piece gives an optimum on the original
vertex set with exactly the same component capacities. -/
theorem grid_mask (hk : 0 < k) (c : Fin G.nE → ℕ) (dual : PinnedDuality S.network)
    (child : GridOpt S.network (S.mask c) k) : GridOpt G (S.mask c) k := by
  obtain ⟨F,opt,grid⟩ := child
  obtain ⟨J,g,nn,cap,tight⟩ := dual (fun e => (S.mask c e : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value J = pinnedCost (G:=S.network) (S.mask c) g at tight
  apply S.expansion.gridOpt hk (S.mask c) (S.mask c) (S.capacity_account c) F opt.1 grid _
    (pinned_admissible (S.extend g).val (S.extend g).property)
  exact (S.cost_extend c g).le.trans (tight.symm.le.trans (opt.2 J ⟨nn,cap⟩))

end ComponentSlice
end
end Multiflow.DoubleClique.Island

