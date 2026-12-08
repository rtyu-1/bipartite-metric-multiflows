import Multiflow.Center.TerminalArms.DoubleCliqueArmDeficitTurns

/-! Sum directed path estimates using the masses on the six unordered
physical turns. Bypassing routes make no contribution to this upper bound. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
open SingleArm CenterSplit SplitMetric PriceFour.Mixed Finset
open Karzanov.SplitLoss.Physical (left right)
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

private theorem turn_index : ∀ (i j : Fin 4), i≠j → ∃ q : Fin 6,
    (left q = i ∧ right q = j ∨ left q = j ∧ right q = i) ∧
    ∀ k : Fin 6, ((left k = i ∨ left k = j) ∧ (right k = i ∨ right k = j)) ↔ k = q := by
  decide +kernel

private theorem turn_payment (D : FourFork B.G B.c v) (F : Stock B.G) (C : Fin 6 → ℝ) :
    ∃ pay : Route B.G → ℝ,
      bill F pay = ∑ q, mass F (ports D) (left q) (right q)*C q ∧
      (∀ p, Outside (ports D) p.steps → pay p = 0) ∧
      ∀ (p : Route B.G) (i j : Fin 4), i ≠ j →
        Through (P:=ports D) (s:=B.G.terminal p.src) (t:=B.G.terminal p.dst) p.steps i j →
        ∃ q, (left q = i ∧ right q = j ∨ left q = j ∧ right q = i) ∧ pay p = C q := by
  let P := ports D
  let weight (p : Route B.G) := ∑ q, double (mark P p) (left q) (right q) * C q
  have account : bill F weight = ∑ q, mass F P (left q) (right q) * C q := by
    induction F with
    | nil => simp [mass,bill]
    | cons a F ih =>
      change a.2*(∑ q, double (mark P a.1) (left q) (right q)*C q) + bill F weight =
        ∑ q, (a.2*double (mark P a.1) (left q) (right q) + mass F P (left q) (right q))*C q
      rw [ih]
      simp only [add_mul,sum_add_distrib,mul_sum,mul_assoc]
  refine ⟨weight,account,?_,?_⟩
  · intro p off
    have zero (k : Fin 4) : mark P p k = false := by
      cases h : p.uses (P.edge k)
      · exact h
      · exact False.elim (off _ (List.contains_iff_mem.mp h) ⟨k,rfl⟩)
    simp [weight,double,zero]
  · intro p i j ij T
    obtain ⟨q,ends,uniq⟩ := turn_index i j ij
    have uses (k) : mark P p k = true ↔ k=i ∨ k=j :=
      use_iff (D.arm.injective.comp slot_bijective.1) p T k
    have row (k : Fin 6) : double (mark P p) (left k) (right k)*C k =
        if k=q then C k else 0 := by
      unfold double
      simp only [Bool.and_eq_true,uses,uniq]
      split_ifs <;> simp
    exact ⟨q,ends,by simp [weight,row]⟩

/-- A coefficient may use both actual endpoint roots and the direction of
traversal in establishing its local bound. Only after that estimate do we
collect the routes sharing the same unordered physical turn. -/
theorem SingleArm.deficit_mass_bound (S : SingleArm D s) (F : Stock B.G) (U : Row n m)
    (nn : ∀ a∈F, 0≤a.2) (C : Fin 6 → ℝ)
    (turn : ∀ a∈F, 0<a.2 → ∀ (i j : Fin 4) (q : Fin 6),
      (left q = i ∧ right q = j ∨ left q = j ∧ right q = i) →
      Through (P:=ports D) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps i j →
      4 - (siteDist (natural a.1.src) (fill s U (slot i)) : ℝ) -
        siteDist (natural a.1.dst) (fill s U (slot j)) ≤ C q) :
    S.deficit F U ≤ ∑ q, mass F (ports D) (left q) (right q) * C q := by
  obtain ⟨pay,account,out,entered⟩ := turn_payment D F C
  rw [←account]
  apply (S.deficit_turn_bound F U nn pay ?_ ?_).1
  · intro a _ _ bypass
    exact (out a.1 bypass).ge
  · intro a ha pos i j ij T
    obtain ⟨q,ends,eq⟩ := entered a.1 i j ij T
    rw [eq]
    exact turn a ha pos i j q ends T

/-- Combine both rows on each actual directed path before collecting its
unordered turn. A coefficient can thus exploit their shared endpoint roots. -/
theorem SingleArm.deficit_pair_mass_bound (S : SingleArm D s) (F : Stock B.G) (U V : Row n m)
    (nn : ∀ a∈F, 0≤a.2) (C : Fin 6 → ℝ)
    (turn : ∀ a∈F, 0<a.2 → ∀ (i j : Fin 4) (q : Fin 6),
      (left q = i ∧ right q = j ∨ left q = j ∧ right q = i) →
      Through (P:=ports D) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps i j →
      (4 - (siteDist (natural a.1.src) (fill s U (slot i)) : ℝ) -
        siteDist (natural a.1.dst) (fill s U (slot j))) +
      (4 - (siteDist (natural a.1.src) (fill s V (slot i)) : ℝ) -
        siteDist (natural a.1.dst) (fill s V (slot j))) ≤ C q) :
    S.deficit F U + S.deficit F V ≤ ∑ q, mass F (ports D) (left q) (right q) * C q := by
  obtain ⟨pay,account,out,entered⟩ := turn_payment D F C
  rw [S.deficit_eq_bill,S.deficit_eq_bill,←bill_add,←account]
  apply bill_mono_on F nn
  intro a ha pos
  rcases decompose (ports D) (covers_ports D B.one) a.1.steps a.1.walksTo a.1.simple
    (D.ordinary _).symm (D.ordinary _).symm with bypass|⟨i,j,ij,⟨T⟩⟩
  · rw [out a.1 bypass]
    exact add_nonpos (S.routeDeficit_outside U a.1 bypass) (S.routeDeficit_outside V a.1 bypass)
  · obtain ⟨q,ends,eq⟩ := entered a.1 i j ij T
    have top (u w : Terminal n m) : dist u w ≤ 2 := by
      cases u <;> cases w <;> simp [dist] <;> split <;> decide
    have reward : (dist a.1.src a.1.dst : ℝ) ≤ 2 := by exact_mod_cast top _ _
    rw [eq]
    linarith only [S.routeDeficit_through U a.1 T,S.routeDeficit_through V a.1 T,
      reward,turn a ha pos i j q ends T]

end Karzanov.DoubleClique.Island.ExteriorPrice
