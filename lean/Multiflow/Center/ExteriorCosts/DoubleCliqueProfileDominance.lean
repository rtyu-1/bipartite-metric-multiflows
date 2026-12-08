import Multiflow.Existence.InternalEdges.DoubleCliqueProfileTests
import Multiflow.Existence.InternalEdges.DoubleCliqueForcedShares
import Multiflow.Existence.Reductions.DoubleCliqueNormalizedObstruction

/-! Apply the rank argument to the actual sleeve coordinates of a
normalized obstruction. The only routing implications used here are stated
directly in terms of path stocks on the original and cut graphs. -/
namespace Multiflow.DoubleClique.Island.SignedRows

open Finset
variable {n m k : ℕ}

/-- Physical normalized data used by the incidence calculation. -/
structure UnitCore (n m : ℕ) where
  G : Network n m
  c : Fin G.nE → ℕ
  normal : UnitFour G c

instance : CoeOut (NormalizedObstruction n m k) (UnitCore n m) :=
  ⟨fun B => ⟨B.G,B.c,B.normal⟩⟩

variable (B : UnitCore n m)

abbrev Sleeve := {e : Fin B.G.nE // IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e}
noncomputable instance sleeveFintype : Fintype (Sleeve B) := by
  classical
  unfold Sleeve
  infer_instance

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every neutral island incident to a live sleeve has an owner of half a
color's mass, provided its physical cut tests admit the restriction at half,
can be sewn back on the original graph, and have the specified active rows.
The number and sparsity of the rows and their parity are conclusions of the
cut calculation. -/
theorem dominant_on_neutral_of_unique
    (cuts : I → CutBank B.G (Sleeve B)) (N : I → TestNetwork (Sleeve B))
    (localDual : ∀ i, PinnedDuality (N i).graph) (place : Fin B.G.nV → I)
    (inside : ∀ i v, v ∈ (cuts i).vertices → place v = i)
    (half : ∀ i, (N i).routes (fun _ => 1/2))
    (uniqueShare : ∀ x : Sleeve B → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
      (∀ i, (N i).routes x) → x = fun _ => 1/2)
    (active : ∀ z, (∀ i, homogeneous ((cuts i).bank B.c Subtype.val) z) →
      ∀ i f, shareRhs (N i).graph (N i).base (N i).target f =
        (shareRows (N i).graph (N i).slope (N i).targetSlope).mulVec (fun _ => 1/2) f →
        (shareRows (N i).graph (N i).slope (N i).targetSlope).mulVec z f = 0)
    (eq : ∀ i, balanced (cuts i).kind
      (dominance ((cuts i).redMass B.c Subtype.val (fun _ => 1/2)) (cuts i).redOwner)
      (dominance ((cuts i).blueMass B.c Subtype.val (fun _ => 1/2)) (cuts i).blueOwner))
    (i : I) (neutral : (cuts i).kind ≠ .difference) (e : Sleeve B)
    (attached : place (B.G.edge e.val).1 = i ∨ place (B.G.edge e.val).2 = i) :
    dominance ((cuts i).redMass B.c Subtype.val (fun _ => 1/2)) (cuts i).redOwner = 0 ∨
    dominance ((cuts i).blueMass B.c Subtype.val (fun _ => 1/2)) (cuts i).blueOwner = 0 := by
  classical
  letI (j : I) : Fintype (Pinned (N j).graph) := Fintype.ofFinite _
  have unique (x : Sleeve B → ℝ) (h : ∀ t, TestNetwork.rhs N t ≤ (TestNetwork.rows N).mulVec x t) :
      x = (fun _ => 1/2) := by
    obtain ⟨box,routes⟩ := (TestNetwork.exact N localDual x).mp h
    exact uniqueShare x box routes
  have eu : InnerEuler B.G B.c := by
    intro v hv
    rw [B.normal.2 v hv]
    exact ⟨2,rfl⟩
  have count := degree_of_cut_balances B.c eu (fun e : Sleeve B => e.val)
    (fun e => B.normal.1 e.val) cuts place inside (TestNetwork.rows N) (TestNetwork.rhs N)
    ((TestNetwork.exact N localDual _).mpr ⟨fun _ => by constructor <;> norm_num,half⟩)
    unique (fun z hz => TestNetwork.active N z (active z hz)) eq i
  have someRow : (cuts i).kind ≠ .none := by
    intro noRows
    have empty : (univ.filter (fun r : Row (fun j => (cuts j).bank B.c Subtype.val) =>
        r.val.1 = i)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro r _ hr
      obtain ⟨a,ha⟩ := r.property
      exact ha (by simp [hr,coeff,CutBank.bank,noRows])
    rw [empty,card_empty,mul_zero] at count
    have le := single_le_sum (s := univ) (f := fun a : Sleeve B =>
      (if place (B.G.edge a.val).1 = i then 1 else 0 : ℕ) +
      (if place (B.G.edge a.val).2 = i then 1 else 0))
      (fun _ _ => Nat.zero_le _) (mem_univ e)
    rw [count] at le
    dsimp only at le
    rcases attached with h|h
    · rw [if_pos h] at le
      omega
    · rw [if_pos h] at le
      omega
  have h := eq i
  cases kind : (cuts i).kind with
  | none => exact (someRow kind).elim
  | difference => exact (neutral kind).elim
  | red => exact Or.inl (by simpa only [kind,balanced] using h)
  | blue => exact Or.inr (by simpa only [kind,balanced] using h)
  | both =>
    simp only [kind,balanced] at h
    exact Or.inl h.1


open scoped Classical in
theorem dominant_on_neutral (B : NormalizedObstruction n m k) (hn : 2 ≤ n) (hm : 2 ≤ m) (hk : 0 < k)
    (dual : ∀ G : Network n m, PinnedDuality G)
    (core : ∀ f ∈ minimizers B.G B.c, ∀ v, (∀ s, v ≠ B.G.terminal s) → CoreSite (f.val v))
    (cuts : I → CutBank B.G (Sleeve (B : UnitCore n m))) (N : I → TestNetwork (Sleeve (B : UnitCore n m)))
    (localDual : ∀ i, PinnedDuality (N i).graph) (place : Fin B.G.nV → I)
    (inside : ∀ i v, v ∈ (cuts i).vertices → place v = i)
    (half : ∀ i, (N i).routes (fun _ => 1/2))
    (sew : ∀ x : Sleeve (B : UnitCore n m) → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
      (∀ i, (N i).routes x) → ∃ S : Stock B.G, Optimal B.G B.c S ∧
        ∀ e : Sleeve (B : UnitCore n m), tagColorLoad S e.val (fun p => terminalBlue p.src) false = x e)
    (active : ∀ z, (∀ i, homogeneous ((cuts i).bank B.c (fun e : Sleeve (B : UnitCore n m) => e.val)) z) →
      ∀ i f, shareRhs (N i).graph (N i).base (N i).target f =
        (shareRows (N i).graph (N i).slope (N i).targetSlope).mulVec (fun _ => 1/2) f →
        (shareRows (N i).graph (N i).slope (N i).targetSlope).mulVec z f = 0)
    (eq : ∀ i, balanced (cuts i).kind
      (dominance ((cuts i).redMass B.c (fun e : Sleeve (B : UnitCore n m) => e.val) (fun _ => 1/2)) (cuts i).redOwner)
      (dominance ((cuts i).blueMass B.c (fun e : Sleeve (B : UnitCore n m) => e.val) (fun _ => 1/2)) (cuts i).blueOwner))
    (i : I) (neutral : (cuts i).kind ≠ .difference) (e : Sleeve (B : UnitCore n m))
    (attached : place (B.G.edge e.val).1 = i ∨ place (B.G.edge e.val).2 = i) :
    dominance ((cuts i).redMass B.c (fun e : Sleeve (B : UnitCore n m) => e.val) (fun _ => 1/2)) (cuts i).redOwner = 0 ∨
    dominance ((cuts i).blueMass B.c (fun e : Sleeve (B : UnitCore n m) => e.val) (fun _ => 1/2)) (cuts i).blueOwner = 0 := by
  apply dominant_on_neutral_of_unique (B : UnitCore n m) cuts N localDual place inside half _ active eq i neutral e attached
  intro x box routes
  exact (Set.ext_iff.mp (optimal_profiles_eq_singleton hn hm dual B.c B.normal core hk B.smallerMass B.bad) x).mp
    (sew x box routes)

end Multiflow.DoubleClique.Island.SignedRows
