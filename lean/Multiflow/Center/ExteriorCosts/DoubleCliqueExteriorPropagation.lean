import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFiniteTable

/-! Exterior closure with coincident meet and join rows counted together.
A derivation consists of the seed inequalities and finitely many rounded
uncrossing steps. Its soundness applies to the restricted tables as well. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SitePrice SingleArm
variable {n m : ℕ}

namespace Closure

deriving instance DecidableEq for Site

def multiplicity {α : Type*} [DecidableEq α] (X M L R : α) : ℤ :=
  (if M = X then 2 else 0) + (if L = X then 1 else 0) + (if R = X then 1 else 0)

def remainder {α : Type*} [DecidableEq α] (X M L R : α) (a b c : ℤ) : ℤ :=
  (if M = X then 0 else 2*a) + (if L = X then 0 else b) + (if R = X then 0 else c)

private theorem collect {α : Type*} [DecidableEq α] (F : α → ℤ) (X M L R : α)
    (a b c cap : ℤ) (hM : a ≤ F M) (hL : b ≤ F L) (hR : c ≤ F R)
    (h : 2 * F M + F L + F R ≤ cap) :
    F X * multiplicity X M L R ≤ cap - remainder X M L R a b c := by
  by_cases hm : M = X <;> by_cases hl : L = X <;> by_cases hr : R = X <;>
    simp_all [multiplicity,remainder] <;> omega

def meetRow (U V : Row n m) := pairRows meet U V
def joinRow (U V : Row n m) := pairRows join U V

def weight (X U V : Row n m) := multiplicity X (meetRow U V) (joinRow U V) (joinRow V U)

def cap (X U V : Row n m) (u v a b c : ℤ) :=
  let M := meetRow U V
  let L := joinRow U V
  let R := joinRow V U
  roundDown (rowParity X) ((2*(u+v) - remainder X M L R a b c) / weight X U V)

variable {s : Terminal n m} {W : Fin 3 → Row n m} {F : Row n m → ℤ}

theorem grouped (T : Table s W F) (X U V : Row n m) (u v a b c : ℤ)
    (positive : 0 < weight X U V) (hu : F U ≤ u) (hv : F V ≤ v)
    (hM : a ≤ F (meetRow U V)) (hL : b ≤ F (joinRow U V)) (hR : c ≤ F (joinRow V U)) :
    F X ≤ cap X U V u v a b c := by
  have h := T.uncross U V
  have sum : 2*F (meetRow U V) + F (joinRow U V) + F (joinRow V U) ≤ 2*(u+v) :=
    h.trans (by omega)
  have q := (Int.le_ediv_iff_mul_le positive).mpr
    (collect F X _ _ _ a b c _ hM hL hR sum)
  have par := T.parity X
  dsimp only [cap,roundDown]
  omega

/-- Every leaf of a lower-bound certificate is an integer bound on an actual
row, or a geometric bound preserved by root renaming. -/
inductive Lower (s : Terminal n m) (W : Fin 3 → Row n m) : Row n m → ℤ → Prop
  | star (U z) : Lower s W U (roundUp (rowParity U) (localLower s U z))
  | split (U i) : Lower s W U (roundUp (rowParity U) (-2 - (chords (pairing i) (fill s U) : ℤ)))
  | center : Lower s W (fun _ => .center) (-2)
  | seed (i) : Lower s W (W i) (-2 - (chords (pairing i) (fill s (W i)) : ℤ))
  | weaken {U a b} : Lower s W U a → b ≤ a → Lower s W U b

theorem Lower.sound (T : Table s W F) {U b} (p : Lower s W U b) : b ≤ F U := by
  induction p with
  | star U z => exact T.star U z
  | split U i => exact T.split U i
  | center => exact T.center.ge
  | seed i => exact (T.seed i).ge
  | weaken _ le ih => exact le.trans ih

inductive Upper (s : Terminal n m) (W : Fin 3 → Row n m) : Row n m → ℤ → Prop
  | center : Upper s W (fun _ => .center) (-2)
  | seed (i) : Upper s W (W i) (-2 - (chords (pairing i) (fill s (W i)) : ℤ))
  | weaken {U a b} : Upper s W U a → a ≤ b → Upper s W U b
  | combine {X U V u v a b c} : 0 < weight X U V → Upper s W U u → Upper s W V v →
      Lower s W (meetRow U V) a → Lower s W (joinRow U V) b → Lower s W (joinRow V U) c →
      Upper s W X (cap X U V u v a b c)

theorem Upper.sound (T : Table s W F) {U b} (p : Upper s W U b) : F U ≤ b := by
  induction p with
  | center => exact T.center.le
  | seed i => exact (T.seed i).le
  | weaken _ le ih => exact ih.trans le
  | combine pos _ _ M L R hu hv => exact grouped T _ _ _ _ _ _ _ _ pos hu hv (M.sound T) (L.sound T) (R.sound T)

theorem refute {U l h} (lo : Lower s W U l) (hi : Upper s W U h) (bad : h < l) :
    ¬ ∃ F : Row n m → ℤ, Table s W F := by
  rintro ⟨F,T⟩
  exact (not_le_of_gt bad) ((lo.sound T).trans (hi.sound T))

end Closure
end Multiflow.DoubleClique.Island.ExteriorPrice
