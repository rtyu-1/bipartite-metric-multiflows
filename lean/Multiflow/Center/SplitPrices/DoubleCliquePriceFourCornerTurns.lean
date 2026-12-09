import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns

/-! A half-unit reduction on the four-edge and on one adjacent zero
leg fixes all turn masses. The true arm divides equally, while the
four-edge uses only the unshaved zero leg. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour.Mixed
noncomputable section
open scoped Classical
open Finset CenterSplit SplitMetric
open private measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
open private exterior_paid from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
open private d_nonneg from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem corner_turns_first (dual : ∀ H : Network n m, PinnedDuality H)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (s r t : Terminal n m) (center : f.val v=natural s) (far : f.val ((ports D).neighbor 0)=natural r)
    (arm : (ports D).neighbor 2=B.G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (half : load F ((ports D).edge 0)=1/2) (shaved : load F ((ports D).edge 1) ≤ 1/2) :
    (∀ z ∈ F, 0<z.2 → crossed (mark (ports D) z.1)) ∧
    mass F (ports D) 0 1=0 ∧ mass F (ports D) 0 3=1/2 ∧
    mass F (ports D) 2 1=1/2 ∧ mass F (ports D) 2 3=1/2 := by
  let P := ports D
  have four : price f (P.edge 0)=4 := by
    change price f (D.arm (slot 0))=4
    rw [price_arm,center,show f.val (D.neighbor (slot 0))=natural r from far,natural_distance,rs]
  have positive : 0<price f (P.edge 2) := by
    change 0<price f (D.arm (slot 2))
    rw [price_arm,center,show D.neighbor (slot 2)=B.G.terminal t from arm,f.property,natural_distance,st]
    decide
  have cap3 : load F (P.edge 3) ≤ 1 := by simpa [B.one] using feas.2 (P.edge 3)
  have full : load F (P.edge 2) = 1 := by
    have edge : B.G.Joins (P.edge 2) P.center (B.G.terminal t) := arm ▸ P.joins 2
    apply (incident_full_of_terminalLoad feas t (sat.1 t) _ (by rcases edge with h|h <;> simp [h])).trans
    simp [B.one]
  change load F (P.edge 0)=1/2 at half
  change load F (P.edge 1) ≤ 1/2 at shaved
  have table := balanced_turns D B.one F feas f geo four positive (by
    change _ ≤ load F (P.edge 0) + load F (P.edge 2)
    rw [half,full]
    exact add_le_add shaved cap3)
  have balance := table.balance
  change load F (P.edge 0) + load F (P.edge 2) = load F (P.edge 1) + load F (P.edge 3) at balance
  have first : load F (P.edge 1)=1/2 := by linarith only [half,full,balance,shaved,cap3]
  have last : load F (P.edge 3)=1 := by linarith only [half,full,balance,first]
  let σ := Equiv.refl FourPorts
  obtain ⟨p,_,_,_,pr,loss⟩ := B.every_split_unit_loss (D.permuted σ) dual
  let g := extension D σ p
  let L := atPorts D g
  have pay := bill_mono_on F feas.1 (fun q => 2*(dist q.src q.dst : ℝ))
    (fun q => exteriorLength P g.val q + bonus L (natural r) (mark P q))
    (fun z mem pos => turn_bill D B.one f g s r t center far arm rs st z.1
      (geo z mem pos) (sat.2 z mem pos) (table.routing z mem pos))
  simp only [bonus,bill_add,bill_mul,bill_reward,measure_port] at pay
  have ext := exterior_paid D g F feas
  have cost := shortcut_total D p
  change outsideCharge D g + d (L 0) (L 1) + d (L 2) (L 3) = _ at cost
  change bill F (exteriorLength P g.val) ≤ outsideCharge D g at ext
  rw [first,last,one_mul,(ceiling_iff_saturated feas).mpr sat] at pay
  have a := table.row0
  have b := table.row2
  have c := table.col1
  change mass F P 0 1 + mass F P 0 3 = load F (P.edge 0) at a
  change mass F P 2 1 + mass F P 2 3 = load F (P.edge 2) at b
  change mass F P 0 1 + mass F P 2 1 = load F (P.edge 1) at c
  rw [half] at a
  rw [full] at b
  rw [first] at c
  have same : mass F P 2 1 = mass F P 0 3 := by linarith only [a,c]
  change 2*terminalCeiling B.G B.c ≤ bill F (exteriorLength P g.val) +
    (1/2*d (L 0) (L 1) + d (L 2) (L 3) + mass F P 0 3*(2-d (natural r) (L 0)) +
      mass F P 2 1*(2+d (natural r) (L 0))) at pay
  rw [same] at pay
  have m03 : 1/2 ≤ mass F P 0 3 := by
    linarith only [pay,cost,ext,pr,loss,d_nonneg (L 0) (L 1)]
  have nonnegative : 0 ≤ mass F P 0 1 := by
    have h := bill_mono_on F feas.1 (fun _ => 0) (fun p => double (mark P p) 0 1)
      (fun z _ _ => by dsimp only [double]; split <;> norm_num)
    simpa [bill,mass] using h
  refine ⟨table.routing,?_,?_,?_,?_⟩ <;> linarith only [a,b,c,m03,nonnegative]

theorem corner_turns_second (dual : ∀ H : Network n m, PinnedDuality H)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (s r t : Terminal n m) (center : f.val v=natural s) (far : f.val ((ports D).neighbor 0)=natural r)
    (arm : (ports D).neighbor 2=B.G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (half : load F ((ports D).edge 0)=1/2) (shaved : load F ((ports D).edge 3) ≤ 1/2) :
    (∀ z ∈ F, 0<z.2 → crossed (mark (ports D) z.1)) ∧
    mass F (ports D) 0 1=1/2 ∧ mass F (ports D) 0 3=0 ∧
    mass F (ports D) 2 1=1/2 ∧ mass F (ports D) 2 3=1/2 := by
  let Q := ports (D.permuted outsidePair)
  let P := ports D
  have n0 : Q.neighbor 0 = P.neighbor 0 := rfl
  have n2 : Q.neighbor 2 = P.neighbor 2 := rfl
  have x0 : Q.edge 0 = P.edge 0 := rfl
  have x1 : Q.edge 1 = P.edge 3 := rfl
  have x2 : Q.edge 2 = P.edge 2 := rfl
  have x3 : Q.edge 3 = P.edge 1 := rfl
  obtain ⟨routing,z,a,b,c⟩ := corner_turns_first B dual (D.permuted outsidePair) f F feas sat geo s r t
    center ((congrArg f.val n0).trans far) (n2.trans arm) rs st (x0 ▸ half) (x1 ▸ shaved)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro w mem pos
    rcases routing w mem pos with h|⟨p,q⟩
    · left
      intro i
      fin_cases i
      · exact h 0
      · exact h 3
      · exact h 2
      · exact h 1
    · right
      refine ⟨p,?_⟩
      change mark P w.1 3 = !mark P w.1 1 at q
      change mark P w.1 1 = !mark P w.1 3
      simp [q]
  · exact a
  · exact z
  · exact c
  · exact b

end
end Multiflow.DoubleClique.Island.PriceFour.Mixed
