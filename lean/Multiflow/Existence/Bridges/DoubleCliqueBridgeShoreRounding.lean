import Multiflow.Existence.Bridges.DoubleCliqueBridgeRootInterval
import Multiflow.Center.Matchings.DoubleCliqueCenterLeafUnused
import Multiflow.Results.Unweighted.DoubleCliqueColorPartition

/-! An odd bridge shore whose gate has two tight roots in one color
has a half-integral optimum on its actual retained edge capacities. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private first_edge last_edge from Multiflow.Center.Matchings.DoubleCliqueCenterLeafUnused
variable {n m : ℕ} {G : Network n m}

def shoreCapacity (G : Network n m) (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (color : Bool) (j : Fin G.nE) : ℕ :=
  if j≠e ∧ ∃ x, CutParity.Ordinary G x ∧ side x=color ∧ ((G.edge j).1=x ∨ (G.edge j).2=x)
  then c j else 0

private theorem tag_separates (a b : Fin n) (l r : Terminal n m) (different : l ≠ r)
    (lc : dist (.inl a) l + dist (.inl b) l=2) (rc : dist (.inl a) r + dist (.inl b) r=2) :
    Pooling.ownerTag a l ≠ Pooling.ownerTag a r := by
  have only (j : Fin n)
      (h : dist (.inl a : Terminal n m) (.inl j) + dist (.inl b : Terminal n m) (.inl j)=2) : j=a ∨ j=b := by
    by_contra! ne
    simp [dist,ne.1.symm,ne.2.symm] at h
  cases l with
  | inr j => cases r <;> simp_all [Pooling.ownerTag]
  | inl i =>
    cases r with
    | inr j => simp [Pooling.ownerTag]
    | inl j =>
      rcases only i lc with eq|eq <;> rcases only j rc with eq'|eq' <;> simp_all [Pooling.ownerTag,eq_comm]

private theorem swap_dist (s t : Terminal n m) : dist s.swap t.swap=dist s t := by
  cases s <;> cases t <;> rfl

/-- The available root set may include every label of the other color.
The only restriction is the metric interval for used endpoints. -/
theorem half_of_interval_endpoints (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (dual : PinnedDuality G) (c : Fin G.nE → ℕ) (s t : Terminal n m) (apart : dist s t=2)
    (rooted : ∀ (F : Stock G), Feasible G c F → ∀ z ∈ F, 0 < z.2 →
      (dist s z.1.src + dist t z.1.src=2) ∧ (dist s z.1.dst + dist t z.1.dst=2)) :
    GridOpt G c 2 := by
  obtain ⟨F,f,nn,caps,eq⟩ := dual (fun j => (c j : ℝ)) (fun j => Nat.cast_nonneg _)
  have valid : Feasible G c F := ⟨nn,caps⟩
  have opt : Optimal G c F := optimal_of_dual (pinned_admissible f.val f.property) valid eq
  cases s with
  | inl a =>
    cases t with
    | inr b => simp [dist] at apart
    | inl b =>
      let tag := Pooling.ownerTag (m := m) a
      apply Pooling.gridOpt_of_separated_optimum tag (Pooling.owner_metric a) F opt _ 
        (generalBound_of_eulerBound red (Pooling.network G tag) c)
      intro z hz pos
      have ends := rooted F valid z hz pos
      exact tag_separates a b _ _ z.1.distinct ends.1 ends.2
  | inr a =>
    cases t with
    | inl b => simp [dist] at apart
    | inr b =>
      let tag (r : Terminal n m) := Pooling.ownerTag a r.swap
      have metric (x y : Terminal n m) (ne : tag x ≠ tag y) : dist (tag x) (tag y)=dist x y :=
        (Pooling.owner_metric a x.swap y.swap ne).trans (swap_dist x y)
      apply Pooling.gridOpt_of_separated_optimum tag metric F opt _
        (generalBound_of_eulerBound blue (Pooling.network G tag) c)
      intro z hz pos
      have ends := rooted F valid z hz pos
      apply tag_separates a b _ _
      · intro eq
        exact z.1.distinct (by simpa using congrArg Sum.swap eq)
      · change dist (.inr a : Terminal n m).swap z.1.src.swap + dist (.inr b : Terminal n m).swap z.1.src.swap = 2
        simpa only [swap_dist] using ends.1
      · change dist (.inr a : Terminal n m).swap z.1.dst.swap + dist (.inr b : Terminal n m).swap z.1.dst.swap = 2
        simpa only [swap_dist] using ends.2

theorem UniqueCenterFailure.bridge_shore_grid (B : UniqueCenterFailure n m)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (v w : Fin B.G.nV) (join : B.G.Joins e v w) (ov : CutParity.Ordinary B.G v)
    (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool) (sep : side v ≠ side w)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j → side (B.G.edge j).1=side (B.G.edge j).2)
    (s t : Terminal n m) (apart : dist s t=2) (f g : Pinned B.G)
    (fs : f.val w=natural s) (gt : g.val w=natural t)
    (ftight : pinnedCost (fun j => if j=e then 0 else B.c j) f=terminalCeiling B.G B.c)
    (gtight : pinnedCost (fun j => if j=e then 0 else B.c j) g=terminalCeiling B.G B.c) :
    GridOpt B.G (shoreCapacity B.G B.c e side (side w)) 2 := by
  classical
  let c := shoreCapacity B.G B.c e side (side w)
  apply half_of_interval_endpoints red blue dual c s t apart
  intro F valid a ha pos
  have root (j x r) (jr : B.G.Joins j x (B.G.terminal r)) (used : a.1.uses j = true) : dist s r + dist t r=2 := by
    have live := positive_used_capacity valid ha pos used
    have ox : CutParity.Ordinary B.G x := by
      intro z h
      have zero := B.noDirect j z r (h ▸ jr)
      rw [B.one] at zero
      contradiction
    unfold c shoreCapacity at live
    split at live
    next yes =>
      obtain ⟨_,q,oq,bank,incident⟩ := yes
      have qx : q=x := by
        rcases jr with h|h <;> rcases incident with hit|hit <;> simp only [h,Prod.fst,Prod.snd] at hit
        all_goals first | exact hit.symm | exact (oq r hit.symm).elim
      exact B.bridge_root_interval dual e v w join ov ow side sep closed s t apart f g fs gt ftight gtight
        x ox (qx ▸ bank) j r jr
    next => omega
  have different := B.G.terminal_injective.ne a.1.distinct
  obtain ⟨j,x,mem,arm⟩ := first_edge a.1.steps a.1.walksTo different
  obtain ⟨k,y,mem',arm'⟩ := last_edge a.1.steps a.1.walksTo different
  exact ⟨root j x a.1.src arm (List.contains_iff_mem.mpr mem),root k y a.1.dst arm' (List.contains_iff_mem.mpr mem')⟩

end
end Multiflow.DoubleClique.Island
