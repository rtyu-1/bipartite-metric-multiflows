import Multiflow.Center.TerminalArms.DoubleCliqueArmDeficit

/-! Decomposing the exterior deficit into contributions from original paths
keeps the two true root names and the order of the traversed physical ports. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit SplitMetric PriceFour.Mixed Finset
open private exterior_account from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTightBill
open private walk_bound outside_cost from Multiflow.Center.Configuration.DoubleCliqueCenterSplitInvoice
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
open private equal_on from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

/-- Doubled terminal reward minus the doubled length paid on the actual
exterior portion of the path. -/
def SingleArm.routeDeficit (S : SingleArm D s) (U : Row n m) (p : Route B.G) : ℝ :=
  2*(dist p.src p.dst : ℝ) - exteriorLength (ports D) (minimizingPin D (S.profileOf U)).val p

/-- Summing path deficits counts the exterior lengths against actual loads. -/
theorem SingleArm.deficit_eq_bill (S : SingleArm D s) (F : Stock B.G) (U : Row n m) :
    S.deficit F U = bill F (S.routeDeficit U) := by
  classical
  let f := minimizingPin D (S.profileOf U)
  let A : Finset (Fin B.G.nE) := univ \ D.armSet
  have ext := exterior_account D f F
  have count : bill F (exteriorLength (ports D) f.val) = 2*∑ e ∈ A, lengthOf f.val e * load F e := by
    rw [ext,←sum_sdiff (subset_univ D.armSet),mul_sum]
    have zero : ∑ e ∈ D.armSet, load F e * toll (ports D) f.val e = 0 := by
      apply sum_eq_zero
      intro e he
      simp [toll,(range_ports D e).mpr he]
    rw [zero,add_zero]
    apply sum_congr rfl
    intro e he
    have off := (mem_sdiff.mp he).2
    simp only [toll,if_neg (fun h => off ((range_ports D e).mp h)),lengthOf,d]
    ring
  have point : (fun p : Route B.G => S.routeDeficit U p + exteriorLength (ports D) f.val p) =
      fun p => 2*(dist p.src p.dst : ℝ) := by
    funext p
    simp [routeDeficit,f]
  have sum := congrArg (bill F) point
  rw [bill_add,bill_reward,count] at sum
  change 2*(value F - ∑ e ∈ A, lengthOf f.val e * load F e) = _
  linarith only [sum]

/-- A bypass already pays its full reward on exterior edges. -/
theorem SingleArm.routeDeficit_outside (S : SingleArm D s) (U : Row n m) (p : Route B.G)
    (off : Outside (ports D) p.steps) : S.routeDeficit U p ≤ 0 := by
  let f := minimizingPin D (S.profileOf U)
  have h := walk_bound f.val p.steps p.walksTo
  rw [f.property,f.property] at h
  change 2*(dist p.src p.dst : ℝ) - exteriorLength (ports D) f.val p ≤ 0
  rw [exteriorLength,outside_cost _ _ _ off]
  simp only [d,natural_distance,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  linarith only [h]

/-- A directed physical turn pays its true source-to-entry and exit-to-
destination distances outside the star. -/
theorem SingleArm.routeDeficit_through (S : SingleArm D s) (U : Row n m) (p : Route B.G)
    {i j : Fin 4} (T : Through (P:=ports D) (s:=B.G.terminal p.src) (t:=B.G.terminal p.dst) p.steps i j) :
    S.routeDeficit U p ≤ 2*(dist p.src p.dst : ℝ) -
      (siteDist (natural p.src) (fill s U (slot i)) : ℝ) - siteDist (natural p.dst) (fill s U (slot j)) := by
  let f := minimizingPin D (S.profileOf U)
  let P := ports D
  have lab (i) : f.val (P.neighbor i) = fill s U (slot i) :=
    congrFun (minimizing_labels D (S.profileOf U)) (slot i)
  have lo := walk_bound f.val T.head T.left
  have hi := walk_bound f.val T.tail T.right
  change d (f.val (B.G.terminal p.src)) (f.val (P.neighbor i)) ≤ _ at lo
  change d (f.val (P.neighbor j)) (f.val (B.G.terminal p.dst)) ≤ _ at hi
  rw [f.property,lab] at lo
  rw [f.property,lab] at hi
  simp only [d,siteDist_symm (fill s U (slot j))] at hi
  change 2*(dist p.src p.dst : ℝ) - exteriorLength P f.val p ≤ _
  unfold exteriorLength
  rw [T.list_eq,List.map_append,List.map_append,List.sum_append,List.sum_append,
    outside_cost P f.val _ T.leftOutside,outside_cost P f.val _ T.rightOutside]
  have zero (u) : toll P f.val ((ports D).edge u) = 0 := if_pos ⟨u,rfl⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zero,add_zero]
  change (siteDist (natural p.src) (fill s U (slot i)) : ℝ) ≤ _ at lo
  simp only [d] at lo ⊢
  linarith only [lo,hi]

/-- Sum any upper bounds obtained from the actual ordered turn and endpoint
pair of each positive path. If the sum is tight, every positive path attains
its assigned bound. -/
theorem SingleArm.deficit_turn_bound (S : SingleArm D s) (F : Stock B.G) (U : Row n m)
    (nn : ∀ a∈F, 0≤a.2) (upper : Route B.G → ℝ)
    (bypass : ∀ a∈F, 0<a.2 → Outside (ports D) a.1.steps → 0 ≤ upper a.1)
    (turn : ∀ a∈F, 0<a.2 → ∀ i j : Fin 4, i≠j →
      Through (P:=ports D) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps i j →
      4 - (siteDist (natural a.1.src) (fill s U (slot i)) : ℝ) -
        siteDist (natural a.1.dst) (fill s U (slot j)) ≤ upper a.1) :
    S.deficit F U ≤ bill F upper ∧ (S.deficit F U = bill F upper →
      ∀ a∈F, 0<a.2 → S.routeDeficit U a.1 = upper a.1) := by
  have rows (a) (ha : a∈F) (pos : 0<a.2) : S.routeDeficit U a.1 ≤ upper a.1 := by
    rcases decompose (ports D) (covers_ports D B.one) a.1.steps a.1.walksTo a.1.simple
      (D.ordinary _).symm (D.ordinary _).symm with off|⟨i,j,ij,⟨T⟩⟩
    · exact (S.routeDeficit_outside U a.1 off).trans (bypass a ha pos off)
    · have price := S.routeDeficit_through U a.1 T
      have bound (u w : Terminal n m) : dist u w ≤ 2 := by
        cases u <;> cases w <;> simp [dist] <;> split <;> decide
      have top : (dist a.1.src a.1.dst : ℝ) ≤ 2 := by exact_mod_cast bound _ _
      linarith only [price,top,turn a ha pos i j ij T]
  rw [S.deficit_eq_bill]
  exact ⟨bill_mono_on F nn _ _ rows,fun eq => equal_on F nn _ _ rows eq.ge⟩

end
end Karzanov.DoubleClique.Island.ExteriorPrice
