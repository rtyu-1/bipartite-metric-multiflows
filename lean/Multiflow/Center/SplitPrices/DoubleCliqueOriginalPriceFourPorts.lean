import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourRemote

/-! Count the actual turns from price-four to zero-price legs on one
common saturated stock. The half-loaded shaved edge can occur in the
star; integrality of the port counts absorbs this half of a unit. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open Finset CenterSplit
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem other_used (D : FourFork G c v) (one : ∀ e, c e = 1) (p : Route G)
    (k : Fin 4) (hit : p.uses ((ports D).edge k) = true) :
    ∃ j, j ≠ k ∧ p.uses ((ports D).edge j) = true := by
  let P := ports D
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple
    (D.ordinary _).symm (D.ordinary _).symm with out|⟨i,j,ne,⟨t⟩⟩
  · exact False.elim (out _ (List.contains_iff_mem.mp hit) ⟨k,rfl⟩)
  · have u : p.uses (P.edge i) = true := by
      apply List.contains_iff_mem.mpr
      rw [t.list_eq]; simp
    have w : p.uses (P.edge j) = true := by
      apply List.contains_iff_mem.mpr
      rw [t.list_eq]; simp
    by_cases eq : k = i
    · exact ⟨j,eq ▸ ne.symm,w⟩
    · exact ⟨i,Ne.symm eq,u⟩

def legs (D : FourFork G c v) (f : Pinned G) (q : ℕ) : Finset (Fin 4) :=
  univ.filter fun i => price f ((ports D).edge i) = q

private theorem load_cons (D : FourFork G c v) (J : Finset (Fin 4)) (z : Route G × ℝ) (F : Stock G) :
    (∑ i ∈ J, load (z::F) ((ports D).edge i)) =
      ((J.filter fun i => z.1.uses ((ports D).edge i)).card : ℝ)*z.2 + ∑ i ∈ J, load F ((ports D).edge i) := by
  change (∑ i ∈ J, ((if z.1.uses ((ports D).edge i) then z.2 else 0) + load F ((ports D).edge i))) = _
  rw [sum_add_distrib,← sum_filter]
  simp

private theorem charge_to_zero (D : FourFork G c v) (one : ∀ e, c e = 1) (f : Pinned G)
    (F : Stock G) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst) :
    (∑ i ∈ legs D f 4, load F ((ports D).edge i)) ≤ ∑ i ∈ legs D f 0, load F ((ports D).edge i) := by
  let P := ports D
  let A := legs D f 4
  let Z := legs D f 0
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have count (p : Route G) (h : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ)) :
      (A.filter fun i => p.uses (P.edge i)).card ≤ (Z.filter fun i => p.uses (P.edge i)).card := by
    by_cases chosen : ∃ i ∈ A, p.uses (P.edge i) = true
    · obtain ⟨i,hi,hit⟩ := chosen
      have four : price f (P.edge i) = 4 := (mem_filter.mp hi).2
      have single : (A.filter fun j => p.uses (P.edge j)) = {i} := by
        ext j
        simp only [mem_filter,mem_singleton]
        constructor
        · rintro ⟨mark,used⟩
          by_contra ne
          have positive : price f (P.edge j) = 4 := (mem_filter.mp mark).2
          have no := excludes_other_positive f p (inj.ne (Ne.symm ne)) hit four (by omega) h
          simp [no] at used
        · rintro rfl
          exact ⟨hi,hit⟩
      obtain ⟨j,ne,used⟩ := other_used D one p i hit
      have zero : price f (P.edge j) = 0 := by
        by_cases positive : 0 < price f (P.edge j)
        · have no := excludes_other_positive f p (inj.ne (Ne.symm ne)) hit four positive h
          exact False.elim (Bool.noConfusion (used.symm.trans no))
        · omega
      rw [single,card_singleton]
      apply Finset.one_le_card.mpr
      exact ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,zero⟩,used⟩⟩
    · have empty : (A.filter fun j => p.uses (P.edge j)) = ∅ := by
        ext j
        constructor
        · intro hj
          exact False.elim (chosen ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
        · simp
      simp [empty]
  induction F with
  | nil => simp [load]
  | cons z F ih =>
    rw [load_cons,load_cons]
    apply add_le_add _ (ih (fun q h => nn q (.tail _ h)) (fun q h => geo q (.tail _ h)))
    rcases (nn z List.mem_cons_self).eq_or_lt with eq|pos
    · simp [← eq]
    · apply mul_le_mul_of_nonneg_right _ pos.le
      exact_mod_cast count z.1 (geo z List.mem_cons_self pos)

/-- At any ordinary four-star, at least as many physical legs have
price zero as have price four. The conclusion also holds at both
ends of the particular four-edge being shaved. -/
theorem port_count (B : CenterCase n m centerOrigin) (f : Pinned B.G) {e : Fin B.G.nE}
    (W : Witness B f e) {x : Fin B.G.nV} (D : FourFork B.G B.c x) :
    (legs D f 4).card ≤ (legs D f 0).card := by
  let P := ports D
  let A := legs D f 4
  let Z := legs D f 0
  have inj : Function.Injective P.edge := D.arm.injective.comp slot_bijective.1
  have cap (i : Fin 4) : load W.stock (P.edge i) ≤ 1 := by simpa [B.one] using W.feasible.2 (P.edge i)
  have upper : (∑ i ∈ A, load W.stock (P.edge i)) ≤ (Z.card : ℝ) := calc
    _ ≤ ∑ i ∈ Z, load W.stock (P.edge i) := charge_to_zero D B.one f W.stock W.feasible.1 W.geodesic
    _ ≤ ∑ _i ∈ Z, (1:ℝ) := sum_le_sum (fun i _ => cap i)
    _ = _ := by simp
  have full (j) (inA : j ∈ A) (ne : P.edge j ≠ e) : load W.stock (P.edge j) = 1 := by
    exact W.full _ ne (by rw [(mem_filter.mp inA).2]; decide)
  by_cases some : ∃ i ∈ A, P.edge i = e
  · obtain ⟨i,hi,hit⟩ := some
    have ones : (∑ j ∈ A.erase i, load W.stock (P.edge j)) = ((A.erase i).card : ℝ) := by
      calc
        _ = ∑ _j ∈ A.erase i, (1:ℝ) := sum_congr rfl (fun j hj => full j (mem_erase.mp hj).2
          (fun eq => (mem_erase.mp hj).1 (inj (eq.trans hit.symm))))
        _ = _ := by simp
    rw [← sum_erase_add _ _ hi,ones,hit,W.half] at upper
    have n : (A.erase i).card < Z.card := by
      exact_mod_cast (show ((A.erase i).card : ℝ) < (Z.card : ℝ) by linarith)
    have sz := card_erase_add_one hi
    change A.card ≤ Z.card
    omega
  · have ones : (∑ j ∈ A, load W.stock (P.edge j)) = (A.card : ℝ) := by
      calc
        _ = ∑ _j ∈ A, (1:ℝ) := sum_congr rfl (fun j hj => full j hj (fun eq => some ⟨j,hj,eq⟩))
        _ = _ := by simp
    rw [ones] at upper
    exact_mod_cast upper

end
end Multiflow.DoubleClique.Island.PriceFour
