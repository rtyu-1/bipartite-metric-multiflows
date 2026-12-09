import Multiflow.Center.SplitPrices.DoubleCliqueOriginalCornerCentered
import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerOwners

/-! The two positive true-arm turns at one end of a four-edge force
different true partners. Viewed from the other end, the same two
physical routes must have the same unordered endpoint pair. -/
namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {x y : Fin G.nV}

def between (p : Route G) (z : Site n m) : Prop :=
  siteDist (natural p.src) z + siteDist z (natural p.dst) = siteDist (natural p.src) (natural p.dst)

private theorem same_bank {a b : Terminal n m} (far : dist a b=2) : a.isLeft=b.isLeft := by
  cases a <;> cases b <;> simp_all [dist]

private theorem cross_bank (a b : Terminal n m) : dist a b=1 ↔ a.isLeft≠b.isLeft := by
  cases a <;> cases b <;> simp [dist] <;> split <;> decide

private theorem far_ne {a b : Terminal n m} (far : dist a b=2) : b≠a := by
  rintro rfl
  cases b <;> simp [dist] at far

theorem Nominations.incompatible_visits {D : FourFork G c x} {E : FourFork G c y}
    {Q : ℝ} {s t b d : Terminal n m} (N : Nominations D Q s t b) (M : Nominations E Q t s d)
    (st : dist s t=2) (sb : dist s b=1) (td : dist t d=1) (p : Bool → Route G)
    (fixed : ∀ i, b=(p i).src ∨ b=(p i).dst) (far : ∀ i, dist (p i).src (p i).dst=2)
    (near : ∀ i, between (p i) ((N.pin i).val (port D (if i then 1 else 0) true)))
    (remote : ∀ i j, between (p i) ((M.pin j).val (port E 0 false))) : False := by
  have colors : b.isLeft=d.isLeft := by
    have h := same_bank st
    have k := (cross_bank _ _).mp sb
    have l := (cross_bank _ _).mp td
    cases a : s.isLeft <;> cases z : b.isLeft <;> cases w : d.isLeft <;> simp_all
  have sources (i) : (p i).src.isLeft=b.isLeft := by
    rcases fixed i with hs|hd
    · exact congrArg Sum.isLeft hs.symm
    · exact (same_bank (far i)).trans (congrArg Sum.isLeft hd.symm)
  have localNom (i) : N.label i=(p i).src ∨ N.label i=(p i).dst := by
    have eq := near i
    change siteDist _ _ + siteDist _ _ = _ at eq
    have lab : (N.pin i).val (port D (if i then 1 else 0) true)=SitePrice.meet (natural s) (natural (N.label i)) := by
      cases i
      · exact N.first
      · exact N.second
    rw [lab] at eq
    have bank := same_bank (N.far i)
    have mix : dist s (N.label i)=1 := (cross_bank _ _).mpr (bank ▸ (cross_bank _ _).mp sb)
    exact nominated_of_interval _ _ _ _ mix (far i) ((sources i).trans bank) eq
  have otherNom (i j) : M.label j=(p i).src ∨ M.label j=(p i).dst := by
    have eq := remote i j
    change siteDist _ _ + siteDist _ _ = _ at eq
    rw [M.gate] at eq
    have bank := colors.trans (same_bank (M.far j))
    have mix : dist s (M.label j)=1 := (cross_bank _ _).mpr (bank ▸ (cross_bank _ _).mp sb)
    exact nominated_of_interval _ _ _ _ mix (far i) ((sources i).trans bank) eq
  have ordered (i) : (b=M.label false ∧ N.label i=M.label true) ∨
      (b=M.label true ∧ N.label i=M.label false) := by
    have ne := far_ne (N.far i)
    rcases two_nominated_ends M.different (otherNom i false) (otherNom i true) with lr|rl <;>
      rcases fixed i with h|h <;> rcases localNom i with j|j <;> aesop
  have diff := N.different
  have other := M.different
  rcases ordered false with h|h <;> rcases ordered true with k|k <;> aesop

end
end Multiflow.DoubleClique.Island.PhysicalCorner
