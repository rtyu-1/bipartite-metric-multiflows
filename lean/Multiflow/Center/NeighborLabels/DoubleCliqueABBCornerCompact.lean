import Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerTest
import Multiflow.Center.TerminalArms.DoubleCliqueArmCornerSupport

namespace Multiflow.DoubleClique.Island.ExteriorPrice.ABBCorner
open SitePrice SingleArm JointCheck CornerCheck
variable {n m a b : ℕ}

private theorem map_check (e : LabelMap n m a b) (s c t u : Terminal n m) (U : Triple n m) :
    check (e.term s) (e.term c) (e.term t) (e.term u) (e.triple U) ↔ check s c t u U := by
  have ms (V : Triple n m) : matching (e.term s) (e.triple V) = matching s V := by
    simp [matching,LabelMap.triple,e.root,e.distance]
  have sb (V : Triple n m) (z : Site n m) :
      starBound (e.term s) (e.triple V) (e.site z) = starBound s V z := by
    simp [starBound,LabelMap.triple,e.root,e.distance,e.central_eq]
  have bs (V : Triple n m) : base (e.term s) (e.triple V) = base s V := by
    unfold base
    rw [e.root,← e.center,sb,sb]
    simp [LabelMap.triple,e.distance]
  have test (V Z : Triple n m) : costTest (e.term s) (e.triple V) (e.triple Z) = costTest s V Z := by
    simp only [costTest,e.triple_meet,e.triple_join,bs]
  have seed (x y z : Terminal n m) :
      (natural (e.term x),natural (e.term y),natural (e.term z)) = e.triple (natural x,natural y,natural z) := by
    simp [LabelMap.triple,e.root]
  simp only [check,ms,bs,seed,e.triple_meet,test]

private instance {P : Site 5 5 → Prop} [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P .center ∧ (∀ i, P (.left i)) ∧ (∀ j, P (.right j)) ∧
    (∀ i j, P (.midpoint i j))) (by
      constructor
      · rintro ⟨a,b,c,d⟩ x
        cases x <;> first | exact a | apply b | apply c | apply d
      · exact fun h => ⟨h _,fun _ => h _,fun _ => h _,fun _ _ => h _⟩)

private def atRow (p q r : Site 5 5) : Prop := check (.inl 0) (.inl 1) (.inr 0) (.inr 1) (p,q,r)
private instance (p q r : Site 5 5) : Decidable (atRow p q r) := inferInstanceAs (Decidable (check _ _ _ _ _))

-- Only the first-occurrence names matter in a row. The six permutations
-- of the three spare names all fix the distinguished roots 0 and 1.
private def spare (k : Fin 6) : Equiv.Perm (Fin 5) :=
  ![Equiv.refl _, Equiv.swap 2 3, Equiv.swap 2 4, Equiv.swap 3 4,
    (Equiv.swap 2 3).trans (Equiv.swap 3 4), (Equiv.swap 3 4).trans (Equiv.swap 2 3)] k

private def ordered (x y z : Fin 5) : Bool :=
  decide (x.val ≤ 2 ∧ y.val ≤ max 1 x.val + 1 ∧ z.val ≤ max (max 1 x.val) y.val + 1)

private theorem fix : ∀ k, spare k 0 = 0 ∧ spare k 1 = 1 := by decide +kernel
private theorem orderable : ∀ x y z : Fin 5, ∃ k, ordered (spare k x) (spare k y) (spare k z) = true := by
  decide +kernel

open private leftCoord rightCoord from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorSplitPairBounds

private def canonical (p q r : Site 5 5) : Bool :=
  ordered (leftCoord 0 p) (leftCoord 0 q) (leftCoord 0 r) &&
  ordered (rightCoord 0 p) (rightCoord 0 q) (rightCoord 0 r)

-- Verify one first-label slice at a time. Separating the closed kernel
-- reductions keeps the working set bounded during a cold build.
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def slice (p : Site 5 5) := ∀ q r, canonical p q r = true → atRow p q r
private instance (p : Site 5 5) : Decidable (slice p) := by unfold slice; infer_instance

private theorem check_center : slice (.center) := by decide +kernel
private theorem check_left0 : slice (.left 0) := by decide +kernel
private theorem check_left1 : slice (.left 1) := by decide +kernel
private theorem check_left2 : slice (.left 2) := by decide +kernel
private theorem check_left3 : slice (.left 3) := by decide +kernel
private theorem check_left4 : slice (.left 4) := by decide +kernel
private theorem check_right0 : slice (.right 0) := by decide +kernel
private theorem check_right1 : slice (.right 1) := by decide +kernel
private theorem check_right2 : slice (.right 2) := by decide +kernel
private theorem check_right3 : slice (.right 3) := by decide +kernel
private theorem check_right4 : slice (.right 4) := by decide +kernel
private theorem check_mid00 : slice (.midpoint 0 0) := by decide +kernel
private theorem check_mid01 : slice (.midpoint 0 1) := by decide +kernel
private theorem check_mid02 : slice (.midpoint 0 2) := by decide +kernel
private theorem check_mid03 : slice (.midpoint 0 3) := by decide +kernel
private theorem check_mid04 : slice (.midpoint 0 4) := by decide +kernel
private theorem check_mid10 : slice (.midpoint 1 0) := by decide +kernel
private theorem check_mid11 : slice (.midpoint 1 1) := by decide +kernel
private theorem check_mid12 : slice (.midpoint 1 2) := by decide +kernel
private theorem check_mid13 : slice (.midpoint 1 3) := by decide +kernel
private theorem check_mid14 : slice (.midpoint 1 4) := by decide +kernel
private theorem check_mid20 : slice (.midpoint 2 0) := by decide +kernel
private theorem check_mid21 : slice (.midpoint 2 1) := by decide +kernel
private theorem check_mid22 : slice (.midpoint 2 2) := by decide +kernel
private theorem check_mid23 : slice (.midpoint 2 3) := by decide +kernel
private theorem check_mid24 : slice (.midpoint 2 4) := by decide +kernel
private theorem check_mid30 : slice (.midpoint 3 0) := by decide +kernel
private theorem check_mid31 : slice (.midpoint 3 1) := by decide +kernel
private theorem check_mid32 : slice (.midpoint 3 2) := by decide +kernel
private theorem check_mid33 : slice (.midpoint 3 3) := by decide +kernel
private theorem check_mid34 : slice (.midpoint 3 4) := by decide +kernel
private theorem check_mid40 : slice (.midpoint 4 0) := by decide +kernel
private theorem check_mid41 : slice (.midpoint 4 1) := by decide +kernel
private theorem check_mid42 : slice (.midpoint 4 2) := by decide +kernel
private theorem check_mid43 : slice (.midpoint 4 3) := by decide +kernel
private theorem check_mid44 : slice (.midpoint 4 4) := by decide +kernel

private theorem representatives : ∀ p q r, canonical p q r = true → atRow p q r := by
  intro p
  change slice p
  cases p with
  | center => exact check_center
  | left i =>
    fin_cases i
    · exact check_left0
    · exact check_left1
    · exact check_left2
    · exact check_left3
    · exact check_left4
  | right i =>
    fin_cases i
    · exact check_right0
    · exact check_right1
    · exact check_right2
    · exact check_right3
    · exact check_right4
  | midpoint i j =>
    fin_cases i <;> fin_cases j
    · exact check_mid00
    · exact check_mid01
    · exact check_mid02
    · exact check_mid03
    · exact check_mid04
    · exact check_mid10
    · exact check_mid11
    · exact check_mid12
    · exact check_mid13
    · exact check_mid14
    · exact check_mid20
    · exact check_mid21
    · exact check_mid22
    · exact check_mid23
    · exact check_mid24
    · exact check_mid30
    · exact check_mid31
    · exact check_mid32
    · exact check_mid33
    · exact check_mid34
    · exact check_mid40
    · exact check_mid41
    · exact check_mid42
    · exact check_mid43
    · exact check_mid44

private theorem small (p q r : Site 5 5) : atRow p q r := by
  obtain ⟨i,hi⟩ := orderable (leftCoord 0 p) (leftCoord 0 q) (leftCoord 0 r)
  obtain ⟨j,hj⟩ := orderable (rightCoord 0 p) (rightCoord 0 q) (rightCoord 0 r)
  let f := (spare i).toEmbedding
  let g := (spare j).toEmbedding
  have lf (x) : leftCoord 0 (relabel f g x) = spare i (leftCoord 0 x) := by
    cases x <;> simp [leftCoord,relabel,f,(fix i).1]
  have rt (x) : rightCoord 0 (relabel f g x) = spare j (rightCoord 0 x) := by
    cases x <;> simp [rightCoord,relabel,g,(fix j).1]
  have can : canonical (relabel f g p) (relabel f g q) (relabel f g r) = true := by
    simp only [canonical,lf,rt,hi,hj,Bool.and_self]
  apply (map_check (LabelMap.rename f g) (.inl 0) (.inl 1) (.inr 0) (.inr 1) (p,q,r)).mp
  change check (.inl (spare i 0)) (.inl (spare i 1)) (.inr (spare j 0)) (.inr (spare j 1)) _
  rw [(fix i).1,(fix i).2,(fix j).1,(fix j).2]
  exact representatives _ _ _ can

theorem universal (s c t u : Terminal n m) (same : dist s c = 2) (st : dist s t = 1)
    (su : dist s u = 1) (tu : t≠u) (U : Triple n m) : check s c t u U :=
  transfer_four (@check) (fun e => map_check e) (fun ⟨p,q,r⟩ => small p q r) s c t u same st su tu U

end Multiflow.DoubleClique.Island.ExteriorPrice.ABBCorner
