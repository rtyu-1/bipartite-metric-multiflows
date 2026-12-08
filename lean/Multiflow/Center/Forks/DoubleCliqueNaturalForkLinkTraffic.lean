import Multiflow.Center.Forks.DoubleCliqueNaturalForkCritical
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns

/-! Charge a route for the joining edge exactly when it uses both arm
pairs. Any feasible stock supplies a restoring capacity at most equal
to the weight of these crossing routes. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit SplitMetric Finset
open Multiflow.SplitLoss.Physical (left right)
open private d_nonneg d_triangle d_symm splice from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private exterior_paid from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def crosses (mask : Fin 4 → Bool) : ℝ :=
  if (mask 0 || mask 1) && (mask 2 || mask 3) then 1 else 0

noncomputable def crossingFlag (D : FourFork G c v) (p : Route G) : ℝ :=
  if (p.uses (D.arm (0,false)) || p.uses (D.arm (0,true))) &&
    (p.uses (D.arm (1,false)) || p.uses (D.arm (1,true))) then 1 else 0

noncomputable def crossingLoad (D : FourFork G c v) (F : Stock G) : ℝ := bill F (crossingFlag D)

private theorem link_fee (mask : Fin 4 → Bool) (q : Fin 2 → Site n m) (k : Fin 6)
    (hi : mask (left k) = true) (hj : mask (right k) = true) :
    d (q (slot (left k)).1) (q (slot (right k)).1) ≤ crosses mask * d (q 0) (q 1) := by
  have self (x : Site n m) : d x x = 0 := by simp [d,siteDist_eq_zero]
  have nn : 0 ≤ crosses mask := by unfold crosses; split <;> norm_num
  have nonneg := mul_nonneg nn (d_nonneg (q 0) (q 1))
  fin_cases k <;> simp [left,right] at hi hj <;> first
    | simpa only [left,right,slot,Matrix.cons_val_zero,Matrix.cons_val_one, self] using nonneg
    | (simp [left,right,slot,crosses,hi,hj,self] <;> split <;> simp [d_nonneg])

private theorem two_fees (mask : Fin 4 → Bool) (fee : Fin 4 → ℝ) (nn : ∀ i, 0 ≤ fee i)
    (i j : Fin 4) (ij : i ≠ j) (hi : mask i = true) (hj : mask j = true) :
    fee i + fee j ≤ ∑ r, (if mask r then (1:ℝ) else 0)*fee r := by
  let p (k : Fin 4) := (if mask k then (1:ℝ) else 0)*fee k
  have h : ∑ k ∈ ({i,j} : Finset (Fin 4)), p k ≤ ∑ k, p k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => by dsimp [p]; split <;> simp [nn])
  simpa only [sum_pair ij,p,hi,hj,if_true,one_mul] using h

private theorem invoice_bound (D : FourFork G c v) (one : ∀ e, c e = 1) (h : Pinned G)
    (q : Fin 2 → Site n m) (p : Route G) :
    2*(dist p.src p.dst : ℝ) ≤ exteriorLength (ports D) h.val p +
      (∑ k, (if p.uses ((ports D).edge k) then (1:ℝ) else 0)*d (q (slot k).1) (h.val ((ports D).neighbor k))) +
      crossingFlag D p * d (q 0) (q 1) := by
  let P := ports D
  let mask (k) := p.uses (P.edge k)
  let L (k) := h.val (P.neighbor k)
  let fee (k) := d (q (slot k).1) (L k)
  obtain ⟨tk,inv⟩ := invoice_exists P (covers_ports D one) (fun t => (D.ordinary t).symm) p
  have low := inv.2 h.val h.property
  change 2*(dist p.src p.dst : ℝ) ≤ exteriorLength P h.val p + (∑ k, (if mask k then (1:ℝ) else 0)*fee k) +
    crosses mask*d (q 0) (q 1)
  cases tk with
  | none =>
    change 2*(dist p.src p.dst : ℝ) ≤ exteriorLength P h.val p + 0 at low
    have rows : 0 ≤ ∑ k, (if mask k then (1:ℝ) else 0)*fee k := sum_nonneg fun k _ => by
      split <;> simp [fee,d_nonneg]
    have cost : 0 ≤ crosses mask := by unfold crosses; split <;> norm_num
    linarith only [low,rows,mul_nonneg cost (d_nonneg (q 0) (q 1))]
  | some z =>
    obtain ⟨k,a,b⟩ := z
    let i := left k
    let j := right k
    have hi : mask i = true := inv.1 i (by simp [Uses,i])
    have hj : mask j = true := inv.1 j (by simp [Uses,j])
    have ne : i ≠ j := (by decide +kernel : ∀ k, left k ≠ right k) k
    have pair := two_fees mask fee (fun r => d_nonneg ..) i j ne hi hj
    have link := link_fee mask q k hi hj
    change d (q (slot i).1) (q (slot j).1) ≤ _ at link
    have head := d_triangle (L i) (q (slot i).1) (L j)
    rw [d_symm (L i) (q (slot i).1)] at head
    have tail := d_triangle (q (slot i).1) (q (slot j).1) (L j)
    have geo := splice L i j a b
    change 2*(dist p.src p.dst : ℝ) ≤ exteriorLength P h.val p + (d a b - (d a (L i) + d b (L j))) at low
    dsimp only [fee] at pair ⊢
    linarith only [low,pair,link,head,tail,geo]

private noncomputable def routeCharge (D : FourFork G c v) (h : Pinned G) (q : Fin 2 → Site n m)
    (p : Route G) : ℝ := exteriorLength (ports D) h.val p +
      (∑ k, (if p.uses ((ports D).edge k) then (1:ℝ) else 0)*d (q (slot k).1) (h.val ((ports D).neighbor k))) +
      crossingFlag D p * d (q 0) (q 1)

private theorem stock_charge_le (D : FourFork G c v) (one : ∀ e, c e = 1) (F : Stock G)
    (feas : Feasible G c F) (h : Pinned G) (q : Fin 2 → Site n m) :
    bill F (routeCharge D h q) ≤ 2 * linkedCost D (crossingLoad D F) h q := by
  let P := ports D
  let fee (k) := d (q (slot k).1) (h.val (P.neighbor k))
  change bill F (fun p => exteriorLength P h.val p + (∑ k, (if p.uses (P.edge k) then (1:ℝ) else 0)*fee k) +
      crossingFlag D p*d (q 0) (q 1)) ≤ _
  simp only [Fin.sum_univ_four,bill_add,bill_mul,load_flag]
  have ext := exterior_paid D h F feas
  rw [outside_eq] at ext
  have cap (i : Fin 4) : load F (P.edge i)*fee i ≤ fee i := by
    have le : load F (P.edge i) ≤ 1 := by simpa only [one,Nat.cast_one] using feas.2 _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right le (d_nonneg _ _)
  have cost : 2 * linkedCost D (crossingLoad D F) h q =
      2*D.exteriorScore h + (fee 0 + fee 1 + fee 2 + fee 3) + bill F (crossingFlag D)*d (q 0) (q 1) := by
    simp [linkedCost,splitCost,crossingLoad,fee,P,ports,slot,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,d]
    ring
  change bill F (exteriorLength P h.val) ≤ _ at ext
  linarith only [cost,ext,cap 0,cap 1,cap 2,cap 3]

/-- The actual load crossing between the two arm groups pays for the
joining edge in every separated labeling of the original fork. -/
theorem value_le_linkedCost (D : FourFork G c v) (one : ∀ e, c e = 1) (F : Stock G)
    (feas : Feasible G c F) (h : Pinned G) (q : Fin 2 → Site n m) :
    value F ≤ linkedCost D (crossingLoad D F) h q := by
  have point := bill_mono feas.1 (invoice_bound D one h q)
  change bill F (fun p => 2*(dist p.src p.dst : ℝ)) ≤ bill F (routeCharge D h q) at point
  rw [bill_reward] at point
  linarith only [point,stock_charge_le D one F feas h q]

theorem CriticalLink.capacity_le_crossingLoad {D : FourFork G c v} {f : Pinned G} {s : Terminal n m}
    (E : CriticalLink D f s) (one : ∀ e, c e = 1) (F : Stock G) (feas : Feasible G c F)
    (tight : value F = pinnedCost c f) : (E.capacity : ℝ) ≤ crossingLoad D F :=
  (E.restores_iff _).mp fun h q => tight ▸ value_le_linkedCost D one F feas h q

end Multiflow.DoubleClique.Island.NaturalFork
