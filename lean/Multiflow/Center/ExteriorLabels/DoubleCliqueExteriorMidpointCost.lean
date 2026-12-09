import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorStrictStock

/-! Sum the three original exterior prices and charge the terminal arm.
Both its capacity cost and its cost on the original path stock use the
same physical edge identifiers. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open Finset
open private weightedLength interchange from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

noncomputable def midpointBill (D : FourFork G c v) (f : Fin 3 → Pinned G) (e : Fin G.nE) : ℝ :=
  if e ∈ D.armSet then (if e = D.arm (0,false) then 3 else 0) else ∑ k, lengthOf (f k).val e

theorem midpointBill_sum (D : FourFork G c v) (f : Fin 3 → Pinned G) (w : Fin G.nE → ℝ) :
    (∑ e, midpointBill D f e * w e) =
      (∑ k, ∑ e ∈ univ \ D.armSet, lengthOf (f k).val e * w e) + 3*w (D.arm (0,false)) := by
  classical
  rw [← sum_sdiff (f := fun e => midpointBill D f e * w e) (subset_univ D.armSet)]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro e he
    simp only [midpointBill,if_neg (mem_sdiff.mp he).2,sum_mul]
  · calc
      _ = ∑ e ∈ D.armSet, if e = D.arm (0,false) then 3*w e else 0 := by
        apply sum_congr rfl
        intro e he
        by_cases h : e = D.arm (0,false) <;> simp [midpointBill,he,h]
      _ = 3*w (D.arm (0,false)) := by simp

theorem midpointBill_lower (D : FourFork G c v) (f : Fin 3 → Pinned G)
    (route : ∀ p : Route G, 3*(dist p.src p.dst : ℝ) ≤ pathLength (midpointBill D f) p)
    (R : Stock G) (nn : ∀ z ∈ R, 0 ≤ z.2) :
    3*value R ≤ ∑ e, midpointBill D f e * load R e := by
  rw [← interchange]
  induction R with
  | nil => simp [value,weightedLength]
  | cons z R ih =>
    have h := mul_le_mul_of_nonneg_right (route z.1) (nn z List.mem_cons_self)
    have tail := ih (fun a ha => nn a (List.mem_cons_of_mem _ ha))
    change 3*((dist z.1.src z.1.dst : ℝ)*z.2 + value R) ≤
      pathLength (midpointBill D f) z.1*z.2 + weightedLength (midpointBill D f) R
    linarith only [h,tail]

section
variable {B : CenterCase n m centerOrigin} {z : Fin B.G.nV} {D : FourFork B.G B.c z} {s : Terminal n m}
open SingleArm
open private filled from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate

/-- Three rows of price minus two determine the capacity cost, and
one nonconstant barrier makes the exterior cost on the common stock
strictly smaller. The other rows may be constant. -/
theorem SingleArm.sharp_row_bills (S : SingleArm D s) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (U : Fin 3 → Row n m)
    (price : ∀ k, S.price (U k) = -2)
    (nonconstant : ∃ k i x, U k = barrier s x i ∧ x ≠ natural s) :
    ∃ (f : Fin 3 → Pinned B.G) (R : Stock B.G),
      (∀ i j, (f i).val (D.neighbor (port j)) = U i j) ∧
      Optimal B.G B.c R ∧ SaturatedPairing B.G B.c R ∧
      (∑ e, midpointBill D f e * (B.c e : ℝ)) = 3*value R ∧
      (∑ e, midpointBill D f e * load R e) < 3*value R := by
  classical
  let f i := minimizingPin D (S.profileOf (U i))
  have hits (i) : S.profileOf (U i) = profile D (f i) :=
    Subtype.ext (minimizing_labels D (S.profileOf (U i))).symm
  obtain ⟨R,opt,sat,strict⟩ := S.strict_exterior_stock hn hm dual
  have ceiling := (ceiling_iff_saturated opt.1).mpr sat
  have rowCost (i : Fin 3) : D.exteriorScore (f i) = value R - 1 := by
    have h := S.cast_price (U i)
    rw [price i] at h
    change ((-2 : ℤ) : ℝ) = 2*D.exteriorScore (f i) - 2*terminalCeiling B.G B.c at h
    rw [← ceiling] at h
    norm_num at h
    linarith only [h]
  have total : (∑ i, D.exteriorScore (f i)) = 3*(value R-1) := by simp [rowCost]; ring
  obtain ⟨k,i,x,name,far⟩ := nonconstant
  have pinK := hits k
  rw [name] at pinK
  have saveK := (strict i x (f k) far pinK).2
  have valid (j : Fin 3) : (∑ e ∈ univ \ D.armSet, lengthOf (f j).val e * load R e) ≤
      D.exteriorScore (f j) := Finset.sum_le_sum (fun e _ =>
    mul_le_mul_of_nonneg_left (opt.1.2 e) ((pinned_admissible (f j).val (f j).property).1 e))
  have smaller := Finset.sum_lt_sum (s := (univ : Finset (Fin 3))) (fun j _ => valid j)
    ⟨k,mem_univ _,saveK⟩
  refine ⟨f,R,?_,opt,sat,?_,?_⟩
  · intro i j
    have h := congrFun (minimizing_labels D (S.profileOf (U i))) (port j)
    change (f i).val (D.neighbor (port j)) = fill s (U i) (port j) at h
    simpa only [filled] using h
  · rw [midpointBill_sum]
    change (∑ i, D.exteriorScore (f i)) + 3*(B.c (D.arm (0,false)) : ℝ) = _
    rw [B.one,total]
    push_cast
    ring
  · have cap : load R (D.arm (0,false)) ≤ 1 := by
      simpa only [B.one,Nat.cast_one] using opt.1.2 (D.arm (0,false))
    rw [midpointBill_sum]
    linarith only [smaller,total,cap]

/-- A triple of nonconstant sharp barriers gives a price whose full
capacity cost equals three times the optimal value, while a single
optimal stock incurs strictly less cost. -/
theorem SingleArm.barrier_bills (S : SingleArm D s) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (x : Fin 3 → Site n m)
    (far : ∀ i, x i ≠ natural s) (price : ∀ i, S.price (barrier s (x i) i) = -2) :
    ∃ (f : Fin 3 → Pinned B.G) (R : Stock B.G),
      (∀ i j, (f i).val (D.neighbor (port j)) = barrier s (x i) i j) ∧
      Optimal B.G B.c R ∧ SaturatedPairing B.G B.c R ∧
      (∑ e, midpointBill D f e * (B.c e : ℝ)) = 3*value R ∧
      (∑ e, midpointBill D f e * load R e) < 3*value R :=
  S.sharp_row_bills hn hm dual (fun i => barrier s (x i) i) price ⟨0,0,x 0,rfl,far 0⟩

end
end Multiflow.DoubleClique.Island.ExteriorPrice
