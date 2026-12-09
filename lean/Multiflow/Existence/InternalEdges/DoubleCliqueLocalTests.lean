import Multiflow.Model.Duality.DoubleCliqueFreeDuality

/-! Exact linear feasibility tests for real shares on an island network. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

/-- The target value can be reached with these physical edge capacities. -/
def Reaches (G : Network n m) (C : Fin G.nE → ℝ) (target : ℝ) : Prop :=
  ∃ F : Stock G, (∀ z ∈ F, 0 ≤ z.2) ∧ (∀ e, load F e ≤ C e) ∧ target ≤ value F

theorem real_target_iff_rows (dual : PinnedDuality G)
    (C : Fin G.nE → ℝ) (nn : ∀ e, 0 ≤ C e) (target : ℝ) :
    Reaches G C target ↔ ∀ f : Pinned G, target ≤ ∑ e, lengthOf (G := G) f.val e * C e := by
  constructor
  · rintro ⟨F,hF,cap,price⟩ f
    exact price.trans (realWeakDuality _ (pinned_admissible f.val f.property) F hF C cap)
  · intro rows
    obtain ⟨F,f,hF,cap,price⟩ := dual C nn
    exact ⟨F,hF,cap,price ▸ rows f⟩

variable {E : Type*} [Fintype E]

/-- A capacity vector, or target, may vary affinely with any number of
physical sleeve shares. Fixed capacities have zero linear part. -/
noncomputable def affineAmount (b : ℝ) (a x : E → ℝ) : ℝ := b + ∑ j, a j * x j

noncomputable def shareRows (G : Network n m) (a : Fin G.nE → E → ℝ)
    (targetSlope : E → ℝ) : Matrix (Pinned G) E ℝ :=
  fun f j => (∑ e, lengthOf (G := G) f.val e * a e j) - targetSlope j

noncomputable def shareRhs (G : Network n m) (b : Fin G.nE → ℝ) (baseTarget : ℝ)
    (f : Pinned G) : ℝ := baseTarget - ∑ e, lengthOf (G := G) f.val e * b e

/-- The right-hand side is the actual finite system of the exact real
path-routing problem at that share vector. It is in the matrix form used by
the rank argument, and includes nonconstant local potentials. -/
theorem reaches_iff_shareRows (dual : PinnedDuality G)
    (b : Fin G.nE → ℝ) (a : Fin G.nE → E → ℝ)
    (baseTarget : ℝ) (targetSlope x : E → ℝ)
    (nn : ∀ e, 0 ≤ affineAmount (b e) (a e) x) :
    Reaches G (fun e => affineAmount (b e) (a e) x) (affineAmount baseTarget targetSlope x) ↔
      ∀ f, shareRhs G b baseTarget f ≤ (shareRows G a targetSlope).mulVec x f := by
  rw [real_target_iff_rows dual _ nn]
  apply forall_congr'
  intro f
  let l := lengthOf (G := G) f.val
  have expand : (∑ e, l e * affineAmount (b e) (a e) x) =
      (∑ e, l e * b e) + ∑ j, (∑ e, l e * a e j) * x j := by
    simp only [affineAmount,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
      Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm (f := fun e j => l e * (a e j * x j))]
  change affineAmount baseTarget targetSlope x ≤ ∑ e, l e * affineAmount (b e) (a e) x ↔
    baseTarget - (∑ e, l e * b e) ≤ ∑ j, ((∑ e, l e * a e j) - targetSlope j) * x j
  rw [expand]
  simp only [affineAmount, sub_mul, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

end Multiflow.DoubleClique.Island
