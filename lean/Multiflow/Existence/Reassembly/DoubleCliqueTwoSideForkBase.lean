import Multiflow.Existence.Splitting.DoubleCliqueLoopReduction
import Multiflow.Existence.Splitting.DoubleCliqueNaturalReductionSplit
import Multiflow.Existence.Splitting.DoubleCliqueNoSleeves

/-! A normalized obstruction without direct terminal edges has a physical
four-arm site. Splitting it preserves the total degree of either terminal bank. -/
namespace Multiflow.DoubleClique.Island
variable {n m k : ℕ}

theorem NormalizedObstruction.exists_fourFork_of_unit (B : NormalizedObstruction n m k)
    (hk : 0 < k) (t : Terminal n m) (dual : ∀ H : Network n m, PinnedDuality H)
    (one : ∀ e, B.c e = 1) (nd : NoSleeves.NoDirect B.c) :
    ∃ v, Nonempty (FourFork B.G B.c v) := by
  classical
  have existsOrdinary : ∃ v, CutParity.Ordinary B.G v := by
    by_contra missing
    have terminal (v : Fin B.G.nV) : ∃ s, v = B.G.terminal s := by
      by_contra! ordinary
      exact missing ⟨v,ordinary⟩
    have zero (e : Fin B.G.nE) : B.c e = 0 := by
      obtain ⟨a,ha⟩ := terminal (B.G.edge e).1
      obtain ⟨b,hb⟩ := terminal (B.G.edge e).2
      exact nd e a b (Or.inl (Prod.ext ha hb))
    obtain ⟨_,f,_,_,_⟩ := dual B.G (fun e => (B.c e : ℝ)) (fun e => Nat.cast_nonneg _)
    apply B.bad
    refine ⟨[],⟨⟨by simp,fun e => by simp [load]⟩,?_⟩,by simp [OnGrid]⟩
    intro H feasible
    have bound := weakDuality (pinned_admissible f.val f.property) feasible
    simpa [value,dualCost,zero] using bound
  obtain ⟨v,ord⟩ := existsOrdinary
  have noLoop := LoopReduction.no_positive_loop B hk dual t v ord
  haveI : IsEmpty (LoopReduction.loops B.c v) :=
    ⟨fun a => noLoop a.val a.property.1 a.property.2⟩
  have deg := LoopReduction.degree_decompose B.c v B.normal.1
  have zero : Fintype.card (LoopReduction.loops B.c v) = 0 := Fintype.card_eq_zero
  rw [B.normal.2 v ord,zero,Nat.mul_zero,Nat.add_zero] at deg
  have effective : LoopReduction.effective B.c v = B.c := by
    funext e
    simp [LoopReduction.effective,noLoop e (by rw [one]; decide)]
  have R := LoopReduction.rows B.c v (r := 2) (by omega) B.normal.1 ord t
  rw [effective] at R
  exact ⟨v,⟨⟨R.ordinary,R.arm,R.neighbor,R.live,R.away,R.joined,R.cover⟩⟩⟩

theorem FourFork.blueDegree_split {G : Network n m} {c : Fin G.nE → ℕ}
    {v : Fin G.nV} (D : FourFork G c v) :
    (∑ b : Fin m, degree D.network D.capacity (D.network.terminal (.inr b))) =
      ∑ b : Fin m, degree G c (G.terminal (.inr b)) := by
  apply Finset.sum_congr rfl
  intro b _
  rw [D.degree_preserved, D.expansion.terminal]

end Multiflow.DoubleClique.Island
