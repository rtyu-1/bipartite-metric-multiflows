import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorTwoCornerRelabel

/-! Order the freely permutable root names by first occurrence in the
three tested labels. The two distinguished left roots stay fixed. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
open CornerCheck SitePrice

private def leftHit (i : Fin 5) : Site 5 3 → Bool
  | .left a | .midpoint a _ => decide (a = i)
  | _ => false
private def rightHit (j : Fin 3) : Site 5 3 → Bool
  | .right b | .midpoint _ b => decide (b = j)
  | _ => false

private def position (hit : Site 5 3 → Bool) (U : Triple 5 3) : ℕ :=
  if hit U.1 then 0 else if hit U.2.1 then 1 else if hit U.2.2 then 2 else 3

def OrderedCorner (U : Triple 5 3) : Prop :=
  let l := fun i => position (leftHit i) U
  let r := fun j => position (rightHit j) U
  l 2 ≤ l 3 ∧ l 3 ≤ l 4 ∧ r 0 ≤ r 1 ∧ r 1 ≤ r 2

instance (U : Triple 5 3) : Decidable (OrderedCorner U) := by unfold OrderedCorner; infer_instance

private def sortNames {n : ℕ} (p : Fin n → ℕ) (a b c : Fin n) : Equiv.Perm (Fin n) :=
  if p a ≤ p b then
    if p b ≤ p c then Equiv.refl _ else if p a ≤ p c then Equiv.swap b c
      else (Equiv.swap a c).trans (Equiv.swap b c)
  else if p a ≤ p c then Equiv.swap a b else if p b ≤ p c then
    (Equiv.swap a b).trans (Equiv.swap b c) else Equiv.swap a c

private theorem sorted {n : ℕ} (p v : Fin n → ℕ) (a b c : Fin n) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (maps : ∀ i, v (sortNames p a b c i) = p i) : v a ≤ v b ∧ v b ≤ v c := by
  have ha := maps a
  have hb := maps b
  have hc := maps c
  unfold sortNames at ha hb hc
  split_ifs at ha hb hc <;>
    simp only [Equiv.refl_apply,Equiv.trans_apply,Equiv.swap_apply_def,if_true,if_false,if_pos rfl,
      if_neg ab,if_neg ac,if_neg bc,if_neg ab.symm,if_neg ac.symm,if_neg bc.symm] at ha hb hc <;> omega

/-- Every compact row can be renamed to its first-occurrence order
without changing its two kept corner test. -/
theorem orderedCorner_cover (U : Triple 5 3) : ∃ V : Triple 5 3, OrderedCorner V ∧
    (TwoCornerCheck (.inl 0) (.inl 1) V ↔ TwoCornerCheck (.inl 0) (.inl 1) U) := by
  let l := fun j => position (leftHit j) U
  let r := fun j => position (rightHit j) U
  let f := sortNames l 2 3 4
  let g := sortNames r 0 1 2
  let e := LabelMap.rename f.toEmbedding g.toEmbedding
  let V := e.triple U
  have left (i : Fin 5) (p : Site 5 3) : leftHit (f i) (e.site p) = leftHit i p := by
    cases p <;> simp [leftHit,e,LabelMap.rename,relabel]
  have right (j : Fin 3) (p : Site 5 3) : rightHit (g j) (e.site p) = rightHit j p := by
    cases p <;> simp [rightHit,e,LabelMap.rename,relabel]
  have ls := sorted l (fun j => position (leftHit j) V) 2 3 4 (by decide) (by decide) (by decide)
    (fun i => by change position (leftHit (f i)) (e.triple U) = _; simp [l,position,LabelMap.triple,left])
  have rs := sorted r (fun j => position (rightHit j) V) 0 1 2 (by decide) (by decide) (by decide)
    (fun j => by change position (rightHit (g j)) (e.triple U) = _; simp [r,position,LabelMap.triple,right])
  have fix : f 0 = 0 ∧ f 1 = 1 := by unfold f sortNames; split_ifs <;> decide
  have s : e.term (.inl 0) = .inl 0 := congrArg Sum.inl fix.1
  have c : e.term (.inl 1) = .inl 1 := congrArg Sum.inl fix.2
  exact ⟨V,⟨ls.1,ls.2,rs⟩,by simpa only [s,c,V] using mapped_corner_check e (.inl 0) (.inl 1) U⟩

end Multiflow.DoubleClique.Island.ExteriorPrice.JointCheck
