import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns

/-! With exact half shares, the signed route bill is attained on every
positive original path for every minimizing child pin. Its exterior
budget is attained as well, so any old slack edge, including the shaved
donor, has zero exterior price under that same actual pin. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour.Mixed
noncomputable section
open scoped Classical
open Finset CenterSplit SplitMetric
open private equal_on measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
open private exterior_paid from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
open private weightedLength interchange from Multiflow.Model.Duality.DoubleCliquePrice
open private d_nonneg from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem exterior_account (D : FourFork G c v) (g : Pinned G) (F : Stock G) :
    bill F (exteriorLength (ports D) g.val) = ∑ e, load F e * toll (ports D) g.val e := by
  let P := ports D
  have report : bill F (exteriorLength P g.val) = weightedLength (toll P g.val) F := by
    unfold bill weightedLength
    congr 1
    apply List.map_congr_left
    intro z _
    rw [pathLength_eq_steps]
    simp [exteriorLength,List.map_map,Function.comp_def,mul_comm]
  rw [report,interchange]
  apply sum_congr rfl
  intro e _
  exact mul_comm _ _

private theorem exterior_support (D : FourFork G c v) (g : Pinned G) (F : Stock G) (feas : Feasible G c F)
    (eq : bill F (exteriorLength (ports D) g.val)=outsideCharge D g) (e : Fin G.nE) (slack : load F e < c e) :
    toll (ports D) g.val e = 0 := by
  let P := ports D
  have nonneg (j : Fin G.nE) : 0 ≤ toll P g.val j := by
    unfold toll
    split <;> first | exact le_rfl | exact d_nonneg _ _
  have le (j : Fin G.nE) : load F j * toll P g.val j ≤ (c j : ℝ)*toll P g.val j :=
    mul_le_mul_of_nonneg_right (feas.2 j) (nonneg j)
  rw [exterior_account] at eq
  change (∑ e,load F e*toll P g.val e) = (∑ e,(c e : ℝ)*toll P g.val e) at eq
  by_contra h
  have pos := (nonneg e).lt_of_ne (Ne.symm h)
  have less := Finset.sum_lt_sum (s := (univ : Finset (Fin G.nE))) (fun j _ => le j)
    ⟨e,mem_univ _,mul_lt_mul_of_pos_right slack pos⟩
  exact less.ne eq

theorem tight_bill_of_rows (B : CenterCase n m centerOrigin) {v : Fin B.G.nV} (D : FourFork B.G B.c v)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (r : Terminal n m)
    (table : Marginals F (ports D)) (w03 : mass F (ports D) 0 3=1/2) (w21 : mass F (ports D) 2 1=1/2)
    (p : Pinned (D.permuted (Equiv.refl _)).network)
    (loss : pinnedCost (D.permuted (Equiv.refl _)).capacity p + 1 = terminalCeiling B.G B.c)
    (rowCompat : let g := extension D (Equiv.refl _) p
      ∀z∈F, 0<z.2 → 2*(dist z.1.src z.1.dst : ℝ) ≤ exteriorLength (ports D) g.val z.1 +
        bonus (atPorts D g) (natural r) (mark (ports D) z.1)) :
    let g := extension D (Equiv.refl _) p
    let P := ports D
    (∀ z ∈ F, 0<z.2 → 2*(dist z.1.src z.1.dst : ℝ) = exteriorLength P g.val z.1 +
      bonus (atPorts D g) (natural r) (mark P z.1)) ∧
    (∀ e, load F e < B.c e → toll P g.val e = 0) := by
  let P := ports D
  let g := extension D (Equiv.refl _) p
  let L := atPorts D g
  let a (q : Route B.G) := 2*(dist q.src q.dst : ℝ)
  let b (q : Route B.G) := exteriorLength P g.val q + bonus L (natural r) (mark P q)
  have rows (z) (mem : z ∈ F) (pos : 0<z.2) : a z.1 ≤ b z.1 :=
    rowCompat z mem pos
  have pay := bill_mono_on F feas.1 a b rows
  have totalA : bill F a = 2*terminalCeiling B.G B.c :=
    (bill_reward F).trans (congrArg (2*·) ((ceiling_iff_saturated feas).mpr sat))
  have totalB : bill F b = bill F (exteriorLength P g.val) + d (L 0) (L 1)+d (L 2) (L 3)+2 := by
    simp only [b,bonus,bill_add,bill_mul,measure_port]
    change _ + (load F (P.edge 1)*_ + load F (P.edge 3)*_ + mass F P 0 3*_ + mass F P 2 1*_) = _
    have l1 : load F (P.edge 1)=1 := table.full1
    have l3 : load F (P.edge 3)=1 := table.full3
    have u : mass F P 0 3=1/2 := w03
    have w : mass F P 2 1=1/2 := w21
    rw [l1,l3,u,w]
    ring
  have cap := exterior_paid D g F feas
  have cost := shortcut_total D p
  change outsideCharge D g + d (L 0) (L 1) + d (L 2) (L 3) = _ at cost
  change bill F (exteriorLength P g.val) ≤ outsideCharge D g at cap
  have exactBill : bill F b ≤ bill F a := by linarith only [totalA,totalB,cap,cost,loss]
  have exactExt : bill F (exteriorLength P g.val) = outsideCharge D g := by
    linarith only [totalA,totalB,pay,cap,cost,loss]
  exact ⟨equal_on F feas.1 a b rows exactBill,exterior_support D g F feas exactExt⟩

theorem tight_bill (B : CenterCase n m centerOrigin) {v : Fin B.G.nV} (D : FourFork B.G B.c v)
    (f : Pinned B.G) (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    (s r t : Terminal n m) (center : f.val v=natural s) (far : f.val ((ports D).neighbor 0)=natural r)
    (arm : (ports D).neighbor 2=B.G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (table : Marginals F (ports D)) (w03 : mass F (ports D) 0 3=1/2) (w21 : mass F (ports D) 2 1=1/2)
    (p : Pinned (D.permuted (Equiv.refl _)).network)
    (loss : pinnedCost (D.permuted (Equiv.refl _)).capacity p + 1 = terminalCeiling B.G B.c) :
    let g := extension D (Equiv.refl _) p
    let P := ports D
    (∀ z ∈ F, 0<z.2 → 2*(dist z.1.src z.1.dst : ℝ) = exteriorLength P g.val z.1 +
      bonus (atPorts D g) (natural r) (mark P z.1)) ∧
    (∀ e, load F e < B.c e → toll P g.val e = 0) :=
  tight_bill_of_rows B D F feas sat r table w03 w21 p loss
    (fun z mem pos => turn_bill D B.one f _ s r t center far arm rs st z.1 (geo z mem pos) (sat.2 z mem pos) (table.routing z mem pos))

end
end Multiflow.DoubleClique.Island.PriceFour.Mixed
