import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier

/-! Endpoint costs for three canonical midpoint nominations. All distances
are in doubled units. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice

variable {n m : ℕ}

/-- From any terminal, the true root and two midpoint nominations in the
same column cost at least six in total. The midpoint coordinates agree on
the arm's side and differ on the opposite side. -/
theorem midpoint_column_fee (s t : Terminal n m) (a c : Fin n) (b d : Fin m)
    (pair : match s with
      | .inl _ => a = c ∧ b ≠ d
      | .inr _ => b = d ∧ a ≠ c)
    (far : siteDist (.midpoint a b) (natural s) = 3) :
    6 ≤ siteDist (natural t) (natural s) + siteDist (natural t) (.midpoint a b) +
        siteDist (natural t) (.midpoint c d) := by
  cases s <;> obtain ⟨rfl,ne⟩ := pair <;> cases t <;>
    simp only [natural,siteDist,leftPrice,rightPrice] at far ⊢ <;>
    split_ifs at * <;> simp_all

/-- Each port of three canonical midpoint barriers has endpoint fee at
least six for every choice of terminal pin. -/
theorem midpoint_columns {s : Terminal n m} (x : Fin 3 → Site n m)
    (a : Fin 3 → Fin n) (b : Fin 3 → Fin m)
    (names : ∀ i, x i = .midpoint (a i) (b i) ∧ siteDist (x i) (natural s) = 3)
    (pairs : ∀ i j, i ≠ j → match s with
      | .inl _ => a i = a j ∧ b i ≠ b j
      | .inr _ => b i = b j ∧ a i ≠ a j)
    (t : Terminal n m) (j : Fin 3) :
    6 ≤ ∑ k : Fin 3, siteDist (natural t) (barrier s (x k) k j) := by
  have two (i k : Fin 3) (ik : i ≠ k) :
      6 ≤ siteDist (natural t) (natural s) + siteDist (natural t) (x i) +
          siteDist (natural t) (x k) := by
    rw [(names i).1,(names k).1]
    exact midpoint_column_fee s t _ _ _ _ (pairs i k ik)
      (by simpa only [← (names i).1] using (names i).2)
  have h01 := two 0 1 (by decide)
  have h02 := two 0 2 (by decide)
  have h12 := two 1 2 (by decide)
  fin_cases j <;> simp [Fin.sum_univ_three,barrier] <;> omega

end Multiflow.DoubleClique.Island.ExteriorPrice
