import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourBlocker

/-! The three possible labels in each opposite-color interval give
the centered blockers explicitly. Every one of the four actual local
path groups has zero excess after centering. -/
namespace Multiflow.DoubleClique.Island.PriceFour.Blocker
noncomputable section
open SplitMetric SitePrice
open private d_triangle from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private absorb from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourBlocker
variable {n m : ℕ}

/-- The centered far endpoint, near zero port and opposite zero port in
one orientation of the integer split. -/
structure Centered (s t b c : Terminal n m) (q x y : Site n m) : Prop where
  far : q=natural t ∨ q=meet (natural t) (natural c)
  near : x=.center ∨ x=meet (natural s) (natural c)
  other : y=natural s ∨ y=meet (natural s) (natural b)

private theorem away (s t c : Terminal n m) (st : dist s t=2) (ct : dist c t=1) :
    meet (natural s) (natural t) = .center ∧ meet (natural s) (meet (natural c) (natural t)) = .center := by
  cases s <;> cases t <;> cases c <;> simp_all [dist,natural,meet] <;>
    (try split_ifs at st ct) <;> simp_all

theorem centered_pattern {s t b c a : Terminal n m} (q x y : Site n m)
    (st : dist s t=2) (ct : dist c t=1) (sb : dist s b=1) (ba : dist b a=2)
    (tight : 4 ≤ delta (natural b) q x y - excess (natural s) (natural t) (natural b) (natural c) (natural a) q x y) :
    Centered s t b c (meet (natural t) q) (meet (natural s) x) (meet (natural s) y) := by
  have ⟨_,along,onY,_⟩ := signed_equality _ _ _ _ _ q x y (by norm_num [d,natural_distance,st])
    (by norm_num [d,natural_distance,ct]) (by norm_num [d,natural_distance,sb])
    (by norm_num [d,natural_distance,ba]) tight
  have onX := opposite_interval ct x (by
    have direct : d (natural c) (natural t)=2 := by norm_num [d,natural_distance,ct]
    linarith only [along,d_triangle x q (natural t),d_triangle (natural c) x (natural t),direct])
  refine ⟨centered_far q x y st ct sb ba tight,?_,?_⟩
  · obtain h|h|h := onX
    · exact Or.inr (h ▸ rfl)
    · exact Or.inl (h ▸ (away s t c st ct).2)
    · exact Or.inl (h ▸ (away s t c st ct).1)
  · obtain h|h|h := opposite_interval sb y onY
    · exact Or.inl (h ▸ meet_self _)
    · have bs : dist b s=1 := by cases s <;> cases b <;> simpa only [dist,eq_comm] using sb
      have m := absorb bs
      rw [← m.1] at m
      exact Or.inr (h ▸ m.2)
    · exact Or.inr (h ▸ rfl)

structure RootData (s t b c a : Terminal n m) : Prop where
  owner_pair : dist s t=2
  opposite : dist s b=1
  first : dist b c=2
  second : dist b a=2

private theorem data_cases (s t b c a : Terminal n m) (h : RootData s t b c a) :
    (∃ S T : Fin n, ∃ B C A : Fin m, S≠T ∧ B≠C ∧ B≠A ∧
      s=.inl S ∧ t=.inl T ∧ b=.inr B ∧ c=.inr C ∧ a=.inr A) ∨
    (∃ S T : Fin m, ∃ B C A : Fin n, S≠T ∧ B≠C ∧ B≠A ∧
      s=.inr S ∧ t=.inr T ∧ b=.inl B ∧ c=.inl C ∧ a=.inl A) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  cases s <;> cases t <;> cases b <;> cases c <;> cases a <;> simp_all [dist] <;>
    (try split_ifs at h1 h2 h3 h4) <;> simp_all

/-- All four doubled lengths after centering, separately and with the
actual named destinations. -/
theorem centered_lengths (s t b c a : Terminal n m) (q x y : Site n m)
    (roots : RootData s t b c a) (pat : Centered s t b c q x y) :
    d (natural s) x + d x q + d q (natural t)=4 ∧ d (natural s) y + d y q + d q (natural t)=4 ∧
    d (natural b) x + d x (natural c)=4 ∧ d (natural b) y + d y (natural a)=4 := by
  rcases data_cases s t b c a roots with ⟨S,T,B,C,A,st,bc,ba,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨S,T,B,C,A,st,bc,ba,rfl,rfl,rfl,rfl,rfl⟩ <;>
    rcases pat with ⟨hq,hx,hy⟩ <;> rcases hq with rfl|rfl <;> rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    norm_num [d,natural,meet,siteDist,leftPrice,rightPrice,st,bc,ba,Ne.symm st,Ne.symm bc,Ne.symm ba]

end
end Multiflow.DoubleClique.Island.PriceFour.Blocker
