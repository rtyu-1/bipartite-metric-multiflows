import Multiflow.Center.NeighborLabels.DoubleCliqueMajorityCorner
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax
import Multiflow.Existence.Reassembly.DoubleCliqueRecoveredReward

/-! The dual feasible shares of a single tagged edge form an interval
with endpoints in the half-grid. The rows are actual pinned prices of the
four-tag network and both pure capacities are Eulerian. -/
namespace Multiflow.DoubleClique.Island.RedShareInterval

variable {n m : ℕ} {G : Network n m}

private def HalfInterval (P : ℝ → Prop) : Prop :=
  ∃ a b : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ ∀ x : ℝ, P x ↔ (a : ℝ) ≤ 2*x ∧ 2*x ≤ b

private theorem affine_row (A B T : ℕ) (up : A ≤ B+2) (dn : B ≤ A+2) :
    HalfInterval (fun x => 0 ≤ x ∧ x ≤ 1 ∧ (T:ℝ) ≤ (1-x)*A+x*B) := by
  by_cases a : T ≤ A
  · by_cases b : T ≤ B
    · refine ⟨0,2,by decide,by decide,fun x => ?_⟩
      push_cast
      constructor
      · rintro ⟨lo,hi,_⟩; constructor <;> linarith
      · rintro ⟨lo,hi⟩
        have l : 0≤x := by linarith
        have h : 0≤1-x := by linarith
        have r := add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) h)
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) l)
        exact ⟨l,by linarith,by nlinarith only [r]⟩
    · by_cases eq : T=A
      · refine ⟨0,0,by decide,by decide,fun x => ?_⟩
        subst T
        have less : (B:ℝ)<A := by exact_mod_cast Nat.lt_of_not_ge b
        push_cast
        constructor
        · rintro ⟨lo,hi,feas⟩
          have : x=0 := by
            by_contra ne
            nlinarith [mul_pos (lt_of_le_of_ne lo (Ne.symm ne)) (sub_pos.mpr less)]
          simp [this]
        · rintro ⟨lo,hi⟩
          have : x=0 := by linarith
          simp [this]
      · have t : T=B+1 := by omega
        have d : A=B+2 := by omega
        refine ⟨0,1,by decide,by decide,fun x => ?_⟩
        rw [t,d]
        push_cast
        constructor
        · rintro ⟨lo,hi,v⟩; constructor <;> nlinarith
        · rintro ⟨lo,hi⟩; refine ⟨by linarith,by linarith,by nlinarith⟩
  · by_cases b : T ≤ B
    · by_cases eq : T=B
      · refine ⟨2,2,by decide,by decide,fun x => ?_⟩
        subst T
        have less : (A:ℝ)<B := by exact_mod_cast Nat.lt_of_not_ge a
        push_cast
        constructor
        · rintro ⟨lo,hi,feas⟩
          have : x=1 := by
            by_contra ne
            nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hi ne)) (sub_pos.mpr less)]
          simp [this]
        · rintro ⟨lo,hi⟩
          have : x=1 := by linarith
          simp [this]
      · have t : T=A+1 := by omega
        have d : B=A+2 := by omega
        refine ⟨1,2,by decide,by decide,fun x => ?_⟩
        rw [t,d]
        push_cast
        constructor
        · rintro ⟨lo,hi,v⟩; constructor <;> nlinarith
        · rintro ⟨lo,hi⟩; refine ⟨by linarith,by linarith,by nlinarith⟩
    · refine ⟨2,0,by decide,by decide,fun x => ?_⟩
      push_cast
      constructor
      · rintro ⟨lo,hi,v⟩
        have aa : (A:ℝ)+1≤T := by exact_mod_cast Nat.lt_of_not_ge a
        have bb : (B:ℝ)+1≤T := by exact_mod_cast Nat.lt_of_not_ge b
        have h := add_le_add (mul_le_mul_of_nonneg_left aa (sub_nonneg.mpr hi))
          (mul_le_mul_of_nonneg_left bb lo)
        exfalso; nlinarith only [v,h]
      · rintro ⟨lo,hi⟩; exfalso; linarith

private theorem finite_intervals {α : Type*} (P : α → ℝ → Prop) (rows : ∀ i, HalfInterval (P i))
    (s : Finset α) : HalfInterval (fun x => 0≤x ∧ x≤1 ∧ ∀ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,2,by decide,by decide,fun x => ?_⟩
    push_cast
    constructor
    · rintro ⟨l,h,_⟩; constructor <;> linarith
    · rintro ⟨l,h⟩; exact ⟨by linarith,by linarith,by simp⟩
  | insert i s _ ih =>
    obtain ⟨a,b,al,bl,old⟩ := ih
    obtain ⟨d,e,dl,el,new⟩ := rows i
    refine ⟨max a d,min b e,max_le al dl,(min_le_left ..).trans bl,fun x => ?_⟩
    simp only [Finset.forall_mem_insert,Nat.cast_max,Nat.cast_min,max_le_iff,le_min_iff]
    constructor
    · rintro ⟨lo,hi,first,rest⟩
      exact ⟨⟨((old x).mp ⟨lo,hi,rest⟩).1,((new x).mp first).1⟩,
        ⟨((old x).mp ⟨lo,hi,rest⟩).2,((new x).mp first).2⟩⟩
    · rintro ⟨⟨ao,dlo⟩,⟨bo,ehi⟩⟩
      obtain ⟨lo,hi,tail⟩ := (old x).mpr ⟨ao,bo⟩
      exact ⟨lo,hi,(new x).mpr ⟨dlo,ehi⟩,tail⟩

open private price_expand price_bounds from Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-- All shares attaining an integer target in the cut graph, with the
actual cut capacities and all real flows as competitors. Endpoint order
is guaranteed as soon as any feasible share is known. -/
theorem tagged_interval (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (e : Fin G.nE) (unit : c e=1) (red : Bool → Fin n) (blue : Bool → Fin m)
    (T : ℕ) :
    ∃ a b : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ ∀ x : ℝ,
      (0≤x ∧ x≤1 ∧ Reaches (tagNetwork e red blue) (tagCapacity c e x) T) ↔
        (a:ℝ)≤2*x ∧ 2*x≤b := by
  classical
  let H := tagNetwork e red blue
  let S := fun (f : Pinned H) x => 0≤x ∧ x≤1 ∧ (T:ℝ) ≤ taggedPrice c e red blue f x
  have rows (f : Pinned H) : HalfInterval (S f) := by
    have integral (r : Bool) : ∃ v : ℕ, taggedPrice c e red blue f (if r then 1 else 0) = (v:ℝ) := by
      have ec : InnerEuler H (cornerCapacity c e r) := by
        intro v away
        rw [corner_degree c e unit red blue r v away]
        exact eu v away
      rw [taggedPrice_corner]
      exact pinnedCost_integer_of_euler _ ec f
    obtain ⟨A,hA⟩ := integral false
    obtain ⟨B,hB⟩ := integral true
    change taggedPrice c e red blue f 0 = A at hA
    change taggedPrice c e red blue f 1 = B at hB
    have bounds0 := (price_bounds c e red blue f (x:=0) (by norm_num) (by norm_num)).2
    have bounds1 := (price_bounds c e red blue f (x:=1) (by norm_num) (by norm_num)).1
    rw [hA,hB] at bounds0 bounds1
    have ab : A≤B+2 := by exact_mod_cast (by linarith : (A:ℝ)≤(B:ℝ)+2)
    have ba : B≤A+2 := by exact_mod_cast (by linarith : (B:ℝ)≤(A:ℝ)+2)
    have affine (x : ℝ) : taggedPrice c e red blue f x = (1-x)*(A:ℝ)+x*(B:ℝ) := by
      rw [←hA,←hB]
      simp only [price_expand]
      ring
    obtain ⟨a,b,al,bl,test⟩ := affine_row A B T ab ba
    exact ⟨a,b,al,bl,fun x => by simpa only [S,affine] using test x⟩
  letI : Fintype (Pinned H) := Fintype.ofFinite _
  obtain ⟨a,b,al,bl,test⟩ := finite_intervals S rows Finset.univ
  refine ⟨a,b,al,bl,fun x => ?_⟩
  rw [←test]
  simp only [Finset.mem_univ,true_implies,S]
  constructor
  · rintro ⟨lo,hi,hit⟩
    exact ⟨lo,hi,fun f => ⟨lo,hi,(real_target_iff_rows (pinned_minmax H hn hm) _
      (tag_nonneg c e lo hi) _).1 hit f⟩⟩
  · rintro ⟨lo,hi,hit⟩
    exact ⟨lo,hi,(real_target_iff_rows (pinned_minmax H hn hm) _ (tag_nonneg c e lo hi) _).2
      (fun f => (hit f).2.2)⟩

/-- A color without a pair of distinct terminal owners must receive zero
capacity. Intersecting these restrictions with the tagged interval still
gives half-integral endpoints, including the one-color cases. -/
theorem legal_tagged_interval (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (e : Fin G.nE) (unit : c e=1) (red : Bool → Fin n) (blue : Bool → Fin m)
    (f : Pinned G) (T : ℕ) :
    ∃ a b : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ ∀ x : ℝ,
      (0≤x ∧ x≤1 ∧ Reaches (tagNetwork e red blue) (tagCapacity c e x) T ∧
        ∀ color : Bool, 0 < (if color then 1-x else x) →
          TagColorAllowed color (f.val (G.edge e).1) (f.val (G.edge e).2)) ↔
        (a:ℝ)≤2*x ∧ 2*x≤b := by
  classical
  obtain ⟨a,b,al,bl,interval⟩ := tagged_interval hn hm c eu e unit red blue T
  let allow := fun color => TagColorAllowed color (f.val (G.edge e).1) (f.val (G.edge e).2)
  refine ⟨max a (if allow true then 0 else 2),min b (if allow false then 2 else 0),
    max_le al (by split <;> decide),(min_le_left ..).trans bl,fun x => ?_⟩
  change (_ ∧ _ ∧ _ ∧ ∀ color : Bool, 0<(if color then 1-x else x) → allow color) ↔ _
  simp only [Nat.cast_max,Nat.cast_min,apply_ite Nat.cast,max_le_iff,le_min_iff,
    Nat.cast_zero,Nat.cast_ofNat]
  constructor
  · rintro ⟨lo,hi,hit,legal⟩
    have bounds := (interval x).mp ⟨lo,hi,hit⟩
    refine ⟨⟨bounds.1,?_⟩,⟨bounds.2,?_⟩⟩
    · split_ifs with blueOK
      · linarith
      · by_contra! bad
        exact blueOK (legal true (by simp; linarith))
    · split_ifs with redOK
      · linarith
      · by_contra! bad
        exact redOK (legal false (by simp; linarith))
  · rintro ⟨⟨l,blueBound⟩,⟨h,redBound⟩⟩
    obtain ⟨lo,hi,hit⟩ := (interval x).mpr ⟨l,h⟩
    refine ⟨lo,hi,hit,?_⟩
    intro color traffic
    cases color with
    | false =>
      by_contra no
      simp [no] at redBound
      simp at traffic
      linarith
    | true =>
      by_contra no
      simp [no] at blueBound
      simp at traffic
      linarith

end Multiflow.DoubleClique.Island.RedShareInterval
