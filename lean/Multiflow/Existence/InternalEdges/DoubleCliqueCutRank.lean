import Multiflow.Existence.InternalEdges.DoubleCliqueCutParity
import Multiflow.Optimization.SupportReduction.DoubleCliqueSignedRows

/-! Obtain the signed balance matrix from cuts in the original graph. -/
namespace Multiflow.DoubleClique.Island.SignedRows

open CutParity Finset

variable {n m : ℕ} {G : Network n m} {E I : Type*} [Fintype E]

/-- Zero red share assigns each boundary edge to its fixed root or its
blue sleeve root. The two assignments specify where subsequent changes go. -/
structure CutBank (G : Network n m) (E : Type*) where
  vertices : Finset (Fin G.nV)
  ordinary : ∀ v ∈ vertices, ∀ t, v ≠ G.terminal t
  p : ℕ
  q : ℕ
  zeroLabel : Fin G.nE → Terminal p q
  redOwner : Fin p
  blueOwner : Fin q
  redTag : E → Fin p
  blueTag : E → Fin q
  kind : Kind

namespace CutBank

variable (L : CutBank G E) (c : Fin G.nE → ℕ) (edge : E → Fin G.nE)

def redLoad (i : Fin L.p) := rootLoad G c L.vertices L.zeroLabel (.inl i)
def blueLoad (j : Fin L.q) := rootLoad G c L.vertices L.zeroLabel (.inr j)

def bank : Bank E where
  incident e := decide (0 < stub G c L.vertices (edge e))
  redPlus e := decide (L.redTag e ≠ L.redOwner)
  bluePlus e := decide (L.blueTag e = L.blueOwner)
  redBase := signedRow (L.redLoad c) L.redOwner
  blueBase := signedRow (L.blueLoad c) L.blueOwner
  kind := L.kind

noncomputable def change (x : E → ℝ) (e : E) : ℝ :=
  (stub G c L.vertices (edge e) : ℝ) * x e

noncomputable def redMass (x : E → ℝ) := shift (L.redLoad c) L.redTag (L.change c edge x)
noncomputable def blueMass (x : E → ℝ) :=
  shift (L.blueLoad c) L.blueTag (fun e => - L.change c edge x e)

theorem red_row (unit : ∀ e, c (edge e) ≤ 1) (x : E → ℝ) :
    dominance (L.redMass c edge x) L.redOwner = ((L.bank c edge).redBase : ℝ) +
      dot (raw (L.bank c edge) true) x := by
  rw [redMass,shifted_dominance]
  congr 1
  apply sum_congr rfl
  intro e _
  have hc : c (edge e) = 0 ∨ c (edge e) = 1 := by have := unit e; omega
  by_cases a : (G.edge (edge e)).1 ∈ L.vertices <;>
    by_cases b : (G.edge (edge e)).2 ∈ L.vertices <;>
    by_cases tag : L.redTag e = L.redOwner <;>
    rcases hc with h|h <;>
    simp [bank,raw,sign,rootSign,change,stub,a,b,h,tag]

theorem blue_row (unit : ∀ e, c (edge e) ≤ 1) (x : E → ℝ) :
    dominance (L.blueMass c edge x) L.blueOwner = ((L.bank c edge).blueBase : ℝ) +
      dot (raw (L.bank c edge) false) x := by
  rw [blueMass,shifted_dominance]
  congr 1
  apply sum_congr rfl
  intro e _
  have hc : c (edge e) = 0 ∨ c (edge e) = 1 := by have := unit e; omega
  by_cases a : (G.edge (edge e)).1 ∈ L.vertices <;>
    by_cases b : (G.edge (edge e)).2 ∈ L.vertices <;>
    by_cases tag : L.blueTag e = L.blueOwner <;>
    rcases hc with h|h <;>
    simp [bank,raw,sign,rootSign,change,stub,a,b,h,tag]

theorem parity (eu : InnerEuler G c) : ∃ u v : ℤ,
    (L.bank c edge).redBase + (L.bank c edge).blueBase = 2*u ∧
    (L.bank c edge).redBase - (L.bank c edge).blueBase = 2*v :=
  integral_row_halves G c L.vertices eu L.ordinary L.zeroLabel L.redOwner L.blueOwner

end CutBank

variable [Fintype I] [DecidableEq I]

/-- In the incidence count the endpoints are measured on the original
supply edges. The cut parity and both signs of every column are derived. -/
theorem degree_of_cut_balances {T : Type*} [Fintype T]
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) (edge : E → Fin G.nE)
    (unit : ∀ e, c (edge e) ≤ 1) (cuts : I → CutBank G E)
    (place : Fin G.nV → I) (inside : ∀ i v, v ∈ (cuts i).vertices → place v = i)
    (A : Matrix T E ℝ) (rhs : T → ℝ)
    (feas : ∀ t, rhs t ≤ A.mulVec (fun _ => 1/2) t)
    (unique : ∀ y, (∀ t, rhs t ≤ A.mulVec y t) → y = (fun _ => 1/2))
    (active : ∀ z, (∀ i, homogeneous ((cuts i).bank c edge) z) →
      ∀ t, rhs t = A.mulVec (fun _ => 1/2) t → A.mulVec z t = 0)
    (eq : ∀ i, balanced (cuts i).kind
      (dominance ((cuts i).redMass c edge (fun _ => 1/2)) (cuts i).redOwner)
      (dominance ((cuts i).blueMass c edge (fun _ => 1/2)) (cuts i).blueOwner))
    (i : I) :
    (∑ e, ((if place (G.edge (edge e)).1 = i then 1 else 0) +
      (if place (G.edge (edge e)).2 = i then 1 else 0))) =
      2 * (univ.filter (fun r : Row (fun j => (cuts j).bank c edge) => r.val.1 = i)).card := by
  apply degree_from_tests (fun j => (cuts j).bank c edge) A rhs
    (fun e => (place (G.edge (edge e)).1, place (G.edge (edge e)).2))
    _ feas unique active _ (fun j => (cuts j).parity c edge eu) i
  · intro j e h
    by_cases a : (G.edge (edge e)).1 ∈ (cuts j).vertices
    · exact Or.inl (inside j _ a)
    by_cases b : (G.edge (edge e)).2 ∈ (cuts j).vertices
    · exact Or.inr (inside j _ b)
    simp [CutBank.bank,stub,a,b] at h
  · intro j
    have h := eq j
    rw [(cuts j).red_row c edge unit,(cuts j).blue_row c edge unit] at h
    exact h

end Multiflow.DoubleClique.Island.SignedRows
