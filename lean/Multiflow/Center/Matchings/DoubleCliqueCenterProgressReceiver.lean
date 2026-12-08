import Multiflow.Center.Forks.DoubleCliqueCenterProgressHeight
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerStock

/-! Apply the new height inequality to the established physical two-corner flow. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.CenterProgress.Receiver
open ExteriorPrice
variable {n m : ℕ}

private theorem parity_reindex (U : Row n m) (σ : Equiv.Perm (Fin 3)) :
    ExteriorPrice.SingleArm.rowParity (U ∘ σ) = ExteriorPrice.SingleArm.rowParity U := by
  have h := Equiv.sum_comp σ (fun i => (midIndicator (U i) : ℤ))
  simpa [Fin.sum_univ_three,ExteriorPrice.SingleArm.rowParity] using h

/-- At any three distinct physical port indices, the original corner
lemma supplies the two-port lower bound. The height argument replaces
the former finite receiver check. -/
theorem from_existing_two_corner {B : CenterCase n m centerOrigin} {v} {D : FourFork B.G B.c v}
    {s t b : Terminal n m} (S : ExteriorPrice.SingleArm D t)
    (hn : 3 ≤ n) (hm : 3 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (far : dist t s = 2) (cross : dist t b = 1)
    (h p q : Fin 3) (hp : h ≠ p) (hq : h ≠ q) (pq : p ≠ q)
    (r₁ : S.price (barrierRow t s h) = -2)
    (r₂ : S.price (barrierRow t s p) = -2) (U : Row n m) (shared : U h = natural s) :
    -2 - (siteDist (natural b) (U p) : ℤ) - siteDist (natural b) (U q) < S.price U := by
  classical
  have covers : ∀ a d e : Fin 3, a ≠ d → a ≠ e → d ≠ e →
      Function.Bijective (![a,d,e] : Fin 3 → Fin 3) := by decide +kernel
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![h,p,q] (covers h p q hp hq pq)
  have at₀ : σ 0 = h := rfl
  have at₁ : σ 1 = p := rfl
  have at₂ : σ 2 = q := rfl
  let F (V : Row n m) := S.price (V ∘ σ.symm)
  have sub (V Z : Row n m) := S.uncross (V ∘ σ.symm) (Z ∘ σ.symm)
  have par (V : Row n m) := (S.price_parity (V ∘ σ.symm)).trans <|
    congrArg (fun z : ℤ => z%2) (parity_reindex V σ.symm)
  have pre : dist s b = 1 := by
    cases t <;> cases s <;> cases b <;> simp_all [dist] <;> split_ifs at * <;> omega
  have corner (V : Row n m) :
      -((siteDist (natural t) (V 0) : ℤ) + siteDist (natural t) (V 1)) ≤ 2 * F V := by
    have c := S.two_active_corner_rows hn hm dual s far h p q hp hq pq r₁ r₂ (V ∘ σ.symm) (natural t)
    have all (i : Fin 3 → ℤ) : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
        (∑ j, if j = z then (0 : ℤ) else i j) = i x + i y := by
      intro x y z xy xz yz; fin_cases x <;> fin_cases y <;> fin_cases z <;> first | contradiction | (simp [Fin.sum_univ_three] <;> omega)
    rw [all _ _ _ _ hp hq pq, natural_self] at c
    dsimp only [Function.comp_apply] at c
    rw [← at₀, ← at₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at c
    change _ ≤ 2*S.price (V ∘ σ.symm)
    omega
  have mapped (V : Row n m) : ![V (σ 0),V (σ 1),V (σ 2)] ∘ σ.symm = V := by
    apply funext; intro j
    obtain ⟨i,rfl⟩ := σ.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  have rows₁ : F ![natural t,natural s,natural s] = -2 := by
    have eq := mapped (barrierRow t s h)
    rw [at₀,at₁,at₂] at eq
    simp [barrierRow,barrier,hp,hq] at eq
    exact (congrArg S.price eq).trans r₁
  have rows₂ : F ![natural s,natural t,natural s] = -2 := by
    have eq := mapped (barrierRow t s p)
    rw [at₀,at₁,at₂] at eq
    simp [barrierRow,barrier,hp.symm,pq] at eq
    exact (congrArg S.price eq).trans r₂
  have lo := bound F s t b far pre sub par corner rows₁ rows₂ (U p) (U q)
  have same := mapped U
  rw [at₀,at₁,at₂,shared] at same
  dsimp only [F] at lo
  rw [same] at lo
  omega

end Karzanov.DoubleClique.Island.CenterProgress.Receiver
