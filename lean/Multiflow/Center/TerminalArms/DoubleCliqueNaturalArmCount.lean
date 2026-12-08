import Multiflow.Center.TerminalArms.DoubleCliqueNaturalArmSpectrum
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! The ordered profiles in the one-arm normal form of Lemma C.5.
The three ports retain their physical order. -/
namespace Multiflow.DoubleClique.NaturalArmPattern

variable {p q : ℕ}

/-- On the diagonal the two blue parameters specify a single blue port.
Off the diagonal they specify the two blue ports in cyclic order. -/
private abbrev Code (r : Fin p) (q : ℕ) :=
  {c : Fin p // c ≠ r} × Option (Fin 3 × Fin q × Fin q)

private def labels (r : Fin p) : Code r q → Fin 3 → Terminal p q
  | (c, none), _ => .inl c.val
  | (c, some (k,b,d)), i =>
      if b = d then (if i = k then .inr b else .inl c.val)
      else if i = k then .inl c.val else if i = k+1 then .inr b else .inr d

private theorem cycle (k : Fin 3) : k+1 ≠ k ∧ k+2 ≠ k ∧ k+2 ≠ k+1 :=
  (by decide : ∀ k : Fin 3, k+1 ≠ k ∧ k+2 ≠ k ∧ k+2 ≠ k+1) k

private theorem covers (i k : Fin 3) : i=k ∨ i=k+1 ∨ i=k+2 :=
  (by decide : ∀ i k : Fin 3, i=k ∨ i=k+1 ∨ i=k+2) i k

private theorem labels_pattern (r : Fin p) (a : Code r q) :
    NaturalArmPattern (.inl r) (labels r a) := by
  obtain ⟨c, tag⟩ := a
  have red : dist (.inl r : Terminal p q) (.inl c.val) = 2 := by
    simp [dist, Ne.symm c.property]
  rcases tag with _ | ⟨k,b,d⟩
  · exact .aaa _ red (fun _ => rfl)
  · by_cases h : b = d
    · exact .aab (.inl c.val) (.inr b) k red rfl (by simp [labels,h]) (by intro j hj; simp [labels,h,hj])
    · obtain ⟨h1,h2,h3⟩ := cycle k
      exact .abb (.inl c.val) (.inr b) (.inr d) k red rfl rfl (fun e => h (Sum.inr.inj e))
        (by simp [labels,h]) (by simp [labels,h,h1]) (by simp [labels,h,h2,h3])

private theorem red_of_dist {r : Fin p} {c : Terminal p q} (h : dist (.inl r) c = 2) :
    ∃ a : {i : Fin p // i ≠ r}, c = .inl a.val := by
  cases c with
  | inl i =>
    have ne : i ≠ r := by rintro rfl; simp [dist] at h
    exact ⟨⟨i,ne⟩,rfl⟩
  | inr i => cases h

private theorem blue_of_dist {r : Fin p} {c : Terminal p q} (h : dist (.inl r) c = 1) :
    ∃ b : Fin q, c = .inr b := by
  cases c with
  | inl i => simp only [dist] at h; split at h <;> contradiction
  | inr i => exact ⟨i,rfl⟩

private theorem all_labels (r : Fin p) {t : Fin 3 → Terminal p q}
    (h : NaturalArmPattern (.inl r) t) : ∃ a : Code r q, labels r a = t := by
  cases h with
  | aaa c same eq =>
    obtain ⟨a,rfl⟩ := red_of_dist same
    exact ⟨(a,none), funext (fun i => (eq i).symm)⟩
  | aab c b k same opp single others =>
    obtain ⟨a,rfl⟩ := red_of_dist same
    obtain ⟨j,rfl⟩ := blue_of_dist opp
    refine ⟨(a,some (k,j,j)), funext fun i => ?_⟩
    by_cases ik : i = k
    · subst i; simpa [labels] using single.symm
    · simpa [labels,ik] using (others i ik).symm
  | abb c b d k same ob od ne atK atNext atLast =>
    obtain ⟨a,rfl⟩ := red_of_dist same
    obtain ⟨j,rfl⟩ := blue_of_dist ob
    obtain ⟨l,rfl⟩ := blue_of_dist od
    have off : j ≠ l := fun e => ne (congrArg Sum.inr e)
    obtain ⟨h1,h2,h3⟩ := cycle k
    refine ⟨(a,some (k,j,l)), funext fun i => ?_⟩
    rcases covers i k with rfl | rfl | rfl
    · simpa [labels,off] using atK.symm
    · simpa [labels,off,h1] using atNext.symm
    · simpa [labels,off,h2,h3] using atLast.symm

private theorem labels_injective (r : Fin p) : Function.Injective (@labels p q r) := by
  rintro ⟨⟨c,hc⟩, tag⟩ ⟨⟨c',hc'⟩, tag'⟩ heq
  have a := congrFun heq 0
  have b := congrFun heq 1
  have d := congrFun heq 2
  clear heq
  rcases tag with _ | ⟨k,x,y⟩ <;> rcases tag' with _ | ⟨j,z,w⟩
  · simp_all [labels]
  · by_cases same : z=w <;> fin_cases j <;> simp_all [labels]
  · by_cases same : x=y <;> fin_cases k <;> simp_all [labels]
  · by_cases h : x=y <;> by_cases h' : z=w <;> fin_cases k <;> fin_cases j <;> simp_all [labels]

/-- Number of ordered nomination triples allowed by the normal form, for a
fixed red root. Different encodings count different physical port labelings. -/
theorem ordered_count (r : Fin p) :
    Nat.card {t : Fin 3 → Terminal p q // NaturalArmPattern (.inl r) t} =
      (p-1) * (1+3*q^2) := by
  classical
  let f : Code r q → {t : Fin 3 → Terminal p q // NaturalArmPattern (.inl r) t} :=
    fun a => ⟨labels r a, labels_pattern r a⟩
  have bij : Function.Bijective f :=
    ⟨fun _ _ eq => labels_injective r (congrArg Subtype.val eq), by
      rintro ⟨t, ht⟩
      obtain ⟨a,eq⟩ := all_labels r ht
      exact ⟨a,Subtype.ext eq⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  simp [Code,Nat.card_eq_fintype_card,pow_two,Nat.mul_assoc,Nat.add_comm]

end Multiflow.DoubleClique.NaturalArmPattern

namespace Multiflow.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm

/-- Lemma C.5 for a physical red arm, including attainment by the three
split witnesses and the number of ordered profiles allowed by the form. -/
theorem naturalArm_normal_form_count {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    {B : UniqueCenterFailure p q} {v : Fin B.G.nV} {D : FourFork B.G B.c v}
    {r : Fin p} (S : SingleArm D (.inl r)) :
    Nonempty (NaturalArmWitnesses S) ∧
      Nat.card {t : Fin 3 → Terminal p q // NaturalArmPattern (.inl r) t} =
        (p-1) * (1+3*q^2) :=
  ⟨naturalArmWitnesses_nonempty S hp hq (fun H => pinned_minmax H (by omega) (by omega)),
    NaturalArmPattern.ordered_count r⟩

end Multiflow.DoubleClique
