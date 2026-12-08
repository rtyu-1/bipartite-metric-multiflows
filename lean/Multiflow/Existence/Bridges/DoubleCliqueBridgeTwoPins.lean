import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRouting

/-! A tight natural root of the tag color must occur among the two
half-arms returned by a shore call. Two different tight roots therefore
force two different returned endpoints, which can close on the shore. -/
namespace Multiflow.DoubleClique.Island.BridgeRouting
open Sewing CornerPackets BridgeSew
variable {n m : ℕ} {G : Network n m}

private theorem walk_bound (f : Pinned G) {u v : Fin G.nV} (p : Walk G u v) :
    siteDist (f.val u) (f.val v) ≤
      ∑ e, p.price (fun j => if j=e then 1 else 0) * EdgePriceQuery.edgeLength f e := by
  induction p with
  | nil v => simp [Walk.price, (siteDist_eq_zero _ _).mpr rfl]
  | @cons x y z i join tail ih =>
    have d : siteDist (f.val x) (f.val y) = EdgePriceQuery.edgeLength f i := by
      rcases join with h|h <;> simp [EdgePriceQuery.edgeLength,h,siteDist_symm]
    have b := siteDist_triangle (f.val x) (f.val y) (f.val z)
    rw [d] at b
    simp only [Walk.price,Nat.add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    omega

private theorem plain_bound (f : Pinned G) (P : List (Route G)) :
    2 * (P.map score).sum ≤ EdgePriceQuery.bill (bill P) f := by
  let F := unitStock 1 P
  have valid : Feasible G (bill P) F := by
    refine ⟨?_,fun e => ?_⟩
    · intro a ha
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      norm_num
    · simpa [F, bill] using unitStock_load 1 P e
  have bound := weakDuality (pinned_admissible f.val f.property) valid
  change value (unitStock 1 P) ≤ pinnedCost (bill P) f at bound
  rw [unitStock_value] at bound
  have eq := EdgePriceQuery.bill_cast (bill P) f
  have cast : (2:ℝ) * ((P.map score).sum : ℕ) ≤ (EdgePriceQuery.bill (bill P) f : ℝ) := by
    rw [eq]
    unfold score
    simp only [Nat.cast_one,div_one] at bound
    linarith
  exact_mod_cast cast

/-- For every tight pin, the two terminal-to-gate arms have a total
Γ-distance from their endpoints to the pin of at most four. -/
theorem two_arm_distance (c : Fin G.nE → ℕ) {w tag} (S : ShoreData G c w tag) (f : Pinned G)
    (tight : pinnedCost c f = terminalCeiling G c) :
    siteDist (natural (S.root false)) (f.val w) + siteDist (natural (S.root true)) (f.val w) ≤ 4 := by
  let len := EdgePriceQuery.edgeLength f
  have left := walk_bound f (S.arm false)
  have right := walk_bound f (S.arm true)
  rw [f.property] at left right
  have many := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    Nat.mul_le_mul_right (len e) (S.budget e))
  simp only [Nat.add_mul,Finset.sum_add_distrib, Nat.mul_assoc, ← Finset.mul_sum] at many
  have plain := plain_bound f S.plain
  change 2 * (S.plain.map score).sum ≤ ∑ e, bill S.plain e * len e at plain
  let fees := siteDist (natural (S.root false)) (f.val w) + siteDist (natural (S.root true)) (f.val w)
  have total : 2*(S.plain.map score).sum + fees ≤ 2*EdgePriceQuery.bill c f := by
    change _ ≤ 2 * ∑ e, c e * len e
    change _ ≤ ∑ e, (S.arm false).price (fun j => if j=e then 1 else 0) * len e at left
    change _ ≤ ∑ e, (S.arm true).price (fun j => if j=e then 1 else 0) * len e at right
    dsimp only [fees]
    omega
  have paid := S.reward
  have charges := EdgePriceQuery.bill_cast c f
  rw [tight] at charges
  have tr : (2:ℝ) * ((S.plain.map score).sum : ℕ) + (fees : ℝ) ≤ 2* (EdgePriceQuery.bill c f : ℝ) := by
    exact_mod_cast total
  change fees ≤ 4
  exact_mod_cast (show (fees : ℝ) ≤ 4 by linarith)

/-- Each tight root distinct from, and in the same part as, the tag
captures at least one of the two returned half units. -/
theorem tight_root_present (c : Fin G.nE → ℕ) {w tag} (S : ShoreData G c w tag) (s : Terminal n m)
    (samePart : dist tag s = 2) (f : Pinned G) (atGate : f.val w = natural s)
    (tight : pinnedCost c f = terminalCeiling G c) : S.root false = s ∨ S.root true = s := by
  have gap (b : Bool) (different : S.root b ≠ s) : dist (S.root b) s = 2 := by
    have r := S.far b
    generalize S.root b = j at *
    cases tag <;> cases j <;> cases s <;> simp_all [dist]
  by_contra! neither
  have bd := two_arm_distance c S f tight
  rw [atGate,natural_distance,natural_distance,gap false neither.1,gap true neither.2] at bd
  omega

/-- A shore with two tight roots of the chosen color can finish
independently from a single tagged child. -/
theorem close_two_pins (c : Fin G.nE → ℕ) {w tag} (S : ShoreData G c w tag)
    (s t : Terminal n m) (ne : s≠t) (fs : dist tag s = 2) (ft : dist tag t = 2)
    (f g : Pinned G) (sf : f.val w = natural s) (tg : g.val w = natural t)
    (cf : pinnedCost c f = terminalCeiling G c) (cg : pinnedCost c g = terminalCeiling G c) :
    GridOpt G c 2 := by
  apply S.close
  intro eq
  have hs := tight_root_present c S s fs f sf cf
  have ht := tight_root_present c S t ft g tg cg
  rw [eq, or_self] at hs ht
  exact ne (hs.symm.trans ht)

end Multiflow.DoubleClique.Island.BridgeRouting
