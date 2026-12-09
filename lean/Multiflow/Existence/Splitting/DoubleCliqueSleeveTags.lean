import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagRewards

/-! Choosing the four physical tags from a positive sleeve's labels. -/
namespace Multiflow.DoubleClique.Island.TagRewards

variable {n m : ℕ}

private def other {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

private theorem other_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : other hk i ≠ i := by
  intro eq
  have h := congrArg Fin.val eq
  unfold other at h
  split at h <;> simp_all

theorem exists_bankShape (hn : 2 ≤ n) (hm : 2 ≤ m) {u v : Site n m}
    (hu : CoreSite u) (hv : CoreSite v) (ne : u ≠ v) :
    ∃ (red : Bool → Fin n) (blue : Bool → Fin m), BankShape red blue u v := by
  cases hu with
  | center =>
    cases hv with
    | center => exact (ne rfl).elim
    | midpoint a b =>
      exact ⟨fun g => if g then other hn a else a,fun g => if g then other hm b else b,
        .centerLeft a b rfl rfl (other_ne hn a) (other_ne hm b)⟩
  | midpoint a b =>
    cases hv with
    | center =>
      exact ⟨fun g => if g then a else other hn a,fun g => if g then b else other hm b,
        .centerRight a b rfl rfl (other_ne hn a) (other_ne hm b)⟩
    | midpoint d k =>
      refine ⟨fun g => if g then other hn d else other hn a,
        fun g => if g then other hm k else other hm b,
        .twoMidpoints a d b k ?_ (other_ne hn a) (other_ne hn d) (other_ne hm b) (other_ne hm k)⟩
      rintro ⟨rfl,rfl⟩
      exact ne rfl

private theorem bank_fees (red : Bool → Fin n) (blue : Bool → Fin m) {u v}
    (shape : BankShape red blue u v) :
    gateFee u (.inl (red false)) + gateFee v (.inl (red true)) = (siteDist u v : ℝ) / 2 + 2 ∧
    gateFee u (.inr (blue false)) + gateFee v (.inr (blue true)) = (siteDist u v : ℝ) / 2 + 2 := by
  cases shape <;> simp_all [gateFee,siteDist,natural,leftPrice,rightPrice] <;> norm_num
  split_ifs <;> simp_all
  norm_num

theorem bankShape_offset {G : Network n m} (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (unit : c e = 1) (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned G)
    (shape : BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2)) (x : ℝ) :
    taggedPrice c e red blue (tagPin e red blue f) x = pinnedCost c f + 2 :=
  tag_price_offset c e unit red blue f x (bank_fees red blue shape).1 (bank_fees red blue shape).2

/-- All optimal potentials determine the sleeve set. For an actual positive
sleeve this chooses a minimizing potential witnessing the price and physical
tags satisfying the geodesic bank rule for that very edge. -/
theorem tags_of_positive_sleeve {G : Network n m} (c : Fin G.nE → ℕ)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (e : Fin G.nE) (positive : 0 < cutLength c e)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2)) :
    ∃ f ∈ minimizers G c, ∃ (red : Bool → Fin n) (blue : Bool → Fin m),
      0 < lengthOf (G := G) f.val e ∧ BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2) := by
  classical
  have ex : ∃ f ∈ minimizers G c, f.val (G.edge e).1 ≠ f.val (G.edge e).2 := by
    by_contra! h
    exact positive.ne' ((cutLength_zero_iff c e).mpr h)
  obtain ⟨f,hf,ne⟩ := ex
  obtain ⟨red,blue,shape⟩ := exists_bankShape hn hm (core f hf).1 (core f hf).2 ne
  refine ⟨f,hf,red,blue,?_,shape⟩
  have h := Nat.pos_of_ne_zero (fun eq => ne ((siteDist_eq_zero _ _).mp eq))
  unfold lengthOf
  positivity

end Multiflow.DoubleClique.Island.TagRewards
