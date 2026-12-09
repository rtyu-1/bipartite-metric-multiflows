import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals

/-! Four full arms whose positive turns join different terminal names
admit a perfect pairing of different names. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit PriceFour.Mixed
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

abbrev NamedTurns (D : FourFork G c v) (F : Stock G) (b : Fin 4 → Terminal n m) :=
  ∀ z ∈ F, 0 < z.2 → ∀ i j,
    Through (P := ports D) (s := G.terminal z.1.src) (t := G.terminal z.1.dst) z.1.steps i j →
      z.1.src = b i ∧ z.1.dst = b j

private def flag (t : Terminal n m) (b : Fin 4 → Terminal n m) (i : Fin 4) : ℝ :=
  if b i = t then 1 else -1

private theorem name_balance (D : FourFork G c v) (one : ∀ e, c e=1) (F : Stock G)
    (nn : ∀ z∈F, 0≤z.2) (b : Fin 4 → Terminal n m) (full : ∀ i, load F ((ports D).edge i)=1)
    (names : NamedTurns D F b) (t : Terminal n m) : (∑ i, flag t b i) ≤ 0 := by
  let P := ports D
  let f (p : Route G) := ∑ i, single (mark P p) i * flag t b i
  have rows (z) (mem : z∈F) (pos : 0<z.2) : f z.1 ≤ 0 := by
    rcases decompose P (covers_ports D one) _ z.1.walksTo z.1.simple
      (D.ordinary _).symm (D.ordinary _).symm with off|⟨i,j,ne,⟨T⟩⟩
    · have no (k) : mark P z.1 k = false := Bool.eq_false_iff.mpr
        (fun hit => off _ (List.contains_iff_mem.mp hit) ⟨k,rfl⟩)
      simp [f,single,no]
    · obtain ⟨src,dst⟩ := names z mem pos i j T
      have diff : b i ≠ b j := fun eq => z.1.distinct (src.trans (eq.trans dst.symm))
      have entry (k : Fin 4) : single (mark P z.1) k * flag t b k =
          (if k=i then flag t b i else 0) + (if k=j then flag t b j else 0) := by
        have use := use_iff (P:=P) (D.arm.injective.comp slot_bijective.1) z.1 T k
        change (mark P z.1 k = true) ↔ _ at use
        by_cases a : k=i <;> by_cases h : k=j <;> simp_all [single]
      simp only [f,entry,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      unfold flag
      split_ifs <;> simp_all
  have bound := bill_mono_on F nn f (fun _ => 0) rows
  have total : bill F f = ∑ i, flag t b i := by
    simp only [f,Fin.sum_univ_four,bill_add,bill_mul,measure_port,full,P,one_mul]
  simpa only [total,bill_const,mul_zero] using bound

theorem matching_names (D : FourFork G c v) (one : ∀ e, c e=1) (F : Stock G)
    (nn : ∀ z∈F, 0≤z.2) (b : Fin 4 → Terminal n m) (full : ∀ i, load F ((ports D).edge i)=1)
    (names : NamedTurns D F b) :
    (b 0 ≠ b 1 ∧ b 2 ≠ b 3) ∨ (b 0 ≠ b 2 ∧ b 1 ≠ b 3) ∨ (b 0 ≠ b 3 ∧ b 1 ≠ b 2) := by
  have bal := name_balance D one F nn b full names
  have small (t) := bal t
  simp only [Fin.sum_univ_four,flag] at small
  by_cases first : b 0 = b 1
  · have h := small (b 0)
    simp only [←first,if_pos rfl] at h
    have both : b 2 ≠ b 0 ∧ b 3 ≠ b 0 := by
      split_ifs at h <;> first | exact ⟨by assumption,by assumption⟩ | norm_num at h
    exact Or.inr (Or.inl ⟨both.1.symm,first ▸ both.2.symm⟩)
  · by_cases last : b 2 = b 3
    · have h := small (b 2)
      simp only [←last,if_pos rfl] at h
      have both : b 0 ≠ b 2 ∧ b 1 ≠ b 2 := by split_ifs at h <;> first | exact ⟨by assumption,by assumption⟩ | norm_num at h
      exact Or.inr (Or.inl ⟨both.1,last ▸ both.2⟩)
    · exact Or.inl ⟨first,last⟩

end Multiflow.DoubleClique.Island.NaturalFork
