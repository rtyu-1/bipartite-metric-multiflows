import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorJointPhysical
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFiniteTable

/-! Two successive meet/join inequalities for the three sharp rows of one
star. All coordinates of the trial rows stay in the site's original space. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open SingleArm SitePrice
open private chord_cyclic star_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
variable {n m : ℕ}

def fee₀ (s : Terminal n m) (X : Triple n m) : ℤ :=
  -2 - (siteDist (natural s) X.1 + siteDist X.2.1 X.2.2 : ℕ)

def fee₁ (s : Terminal n m) (X : Triple n m) : ℤ :=
  -2 - (siteDist (natural s) X.2.1 + siteDist X.2.2 X.1 : ℕ)

def fee₂ (s : Terminal n m) (X : Triple n m) : ℤ :=
  -2 - (siteDist (natural s) X.2.2 + siteDist X.1 X.2.1 : ℕ)

def starBound (s : Terminal n m) (X : Triple n m) (z : Site n m) : ℤ :=
  (if central z && central X.1 && central X.2.1 && central X.2.2 then 0 else 2) -
    (siteDist z (natural s) + siteDist z X.1 + siteDist z X.2.1 + siteDist z X.2.2 : ℕ)

def rowBound (s : Terminal n m) (b c : Site n m) (X : Triple n m) : ℤ :=
  let star := starBound s X
  max (max (fee₀ s X) (max (fee₁ s X) (fee₂ s X)))
    (max (max (star .center) (star (natural s))) (max (max (star X.1) (star X.2.1))
      (max (max (star X.2.2) (star (meet c b))) (max (star b) (star c)))))

def validOrder (lo : Triple n m → ℤ) (U V W : Triple n m) (h k l : ℤ) : Prop :=
  let M := pair meet U V
  let budget := 2*(h+k) - lo (pair join U V) - lo (pair join V U)
  2*lo M ≤ budget ∧
    2*lo (pair meet W M) + lo (pair join W M) + lo (pair join M W) ≤ 2*l + budget

def valid (s : Terminal n m) (b c : Site n m) (X Y Z : Triple n m) : Prop :=
  let lo := rowBound s b c
  let h := fee₀ s X
  let k := fee₁ s Y
  let l := fee₂ s Z
  validOrder lo X Y Z h k l ∧ validOrder lo X Z Y h l k ∧ validOrder lo Y Z X k l h

instance (lo : Triple n m → ℤ) (U V W : Triple n m) (h k l : ℤ) :
    Decidable (validOrder lo U V W h k l) := by unfold validOrder; infer_instance

instance (s : Terminal n m) (b c : Site n m) (X Y Z : Triple n m) :
    Decidable (valid s b c X Y Z) := by unfold valid; infer_instance

private theorem fees (s : Terminal n m) (i : Fin 3) (U : Row n m) :
    fee₀ s (entries i U) = -2 - (chords (pairing i) (fill s U) : ℤ) ∧
    fee₁ s (entries i U) = -2 - (chords (pairing (i+1)) (fill s U) : ℤ) ∧
    fee₂ s (entries i U) = -2 - (chords (pairing (i+2)) (fill s U) : ℤ) := by
  fin_cases i <;> simp only [fee₀,fee₁,fee₂,entries,chord_cyclic] <;> repeat' constructor

private theorem starBound_sound {s : Terminal n m} {W F} (T : Table s W F) (i : Fin 3)
    (U : Row n m) (z : Site n m) : starBound s (entries i U) z ≤ F U := by
  have h := T.star U z
  have below (p k : ℤ) : k ≤ roundUp p k := by unfold roundUp; omega
  have low := (below _ _).trans h
  have perm : (central z && central (U i) && central (U (i+1)) && central (U (i+2))) =
      centralExtension U z := by
    fin_cases i <;> simp [centralExtension] <;>
      generalize central z = a <;> generalize central (U 0) = b <;>
      generalize central (U 1) = c <;> generalize central (U 2) = d <;>
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
  unfold starBound
  simp only [entries,perm,← star_cyclic]
  by_cases extra : 6 < portSum (0,false) (fill s U) z <;>
    cases hc : centralExtension U z <;> simp [localLower,extra,hc] at low ⊢ <;> omega

private theorem rowBound_sound {s : Terminal n m} {W F} (T : Table s W F) (i : Fin 3)
    (b c : Site n m) (U : Row n m) : rowBound s b c (entries i U) ≤ F U := by
  have split (j : Fin 3) : -2 - (chords (pairing j) (fill s U) : ℤ) ≤ F U := by
    have h := T.split U j
    unfold roundUp at h
    omega
  obtain ⟨x,y,z⟩ := fees s i U
  simp only [rowBound,max_le_iff,x,y,z]
  repeat' apply And.intro
  all_goals first | apply split | apply starBound_sound T

private theorem validOrder_sound {s : Terminal n m} {W F} (T : Table s W F) (i : Fin 3)
    (b c : Site n m) (U V R : Row n m) :
    validOrder (rowBound s b c) (entries i U) (entries i V) (entries i R) (F U) (F V) (F R) := by
  let M := pairRows meet U V
  have first := T.uncross U V
  have second := T.uncross R M
  have hM := rowBound_sound T i b c M
  have hL := rowBound_sound T i b c (pairRows join U V)
  have hR := rowBound_sound T i b c (pairRows join V U)
  have hN := rowBound_sound T i b c (pairRows meet R M)
  have hP := rowBound_sound T i b c (pairRows join R M)
  have hQ := rowBound_sound T i b c (pairRows join M R)
  have twice : 2 * F M + F (pairRows join U V) + F (pairRows join V U) ≤ 2 * (F U + F V) := first
  change 2 * rowBound s b c (entries i M) ≤
      2 * (F U + F V) - rowBound s b c (entries i (pairRows join U V)) -
        rowBound s b c (entries i (pairRows join V U)) ∧
    2 * rowBound s b c (entries i (pairRows meet R M)) +
      rowBound s b c (entries i (pairRows join R M)) + rowBound s b c (entries i (pairRows join M R)) ≤
      2 * F R + (2 * (F U + F V) - rowBound s b c (entries i (pairRows join U V)) -
        rowBound s b c (entries i (pairRows join V U)))
  constructor <;> omega

/-- All three choices of the first uncrossing obey the numerical bounds.
The two trial sites can be chosen after seeing the witnesses. -/
theorem valid_of_table {s : Terminal n m} {W F} (T : Table s W F) (i : Fin 3)
    (b c : Site n m) :
    valid s b c (entries i (W i)) (entries i (W (i+1))) (entries i (W (i+2))) := by
  unfold valid
  rw [(fees s i _).1, (fees s i _).2.1, (fees s i _).2.2,
    ← T.seed i, ← T.seed (i+1), ← T.seed (i+2)]
  exact ⟨validOrder_sound T i b c _ _ _,validOrder_sound T i b c _ _ _,validOrder_sound T i b c _ _ _⟩

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
