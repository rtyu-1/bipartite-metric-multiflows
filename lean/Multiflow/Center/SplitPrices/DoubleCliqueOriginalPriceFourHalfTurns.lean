import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourTurnBill

/-! Each of the four admissible turns at a remote mixed gate carries
exactly one half in the physical stock. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour.Mixed
noncomputable section
open scoped Classical
open Finset CenterSplit SplitMetric
open private weightedLength interchange from Multiflow.Model.Duality.DoubleCliquePrice
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
open private measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem exterior_paid (D : FourFork G c v) (g : Pinned G) (F : Stock G) (feas : Feasible G c F) :
    bill F (exteriorLength (ports D) g.val) ≤ outsideCharge D g := by
  let P := ports D
  have report : bill F (exteriorLength P g.val) = weightedLength (toll P g.val) F := by
    unfold bill weightedLength
    congr 1
    apply List.map_congr_left
    intro z _
    rw [pathLength_eq_steps]
    simp [exteriorLength,List.map_map,Function.comp_def,mul_comm]
  rw [report,interchange]
  apply sum_le_sum
  intro e _
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right (feas.2 e)
  unfold toll
  split <;> first | exact le_rfl | exact Nat.cast_nonneg _

theorem half_upper_of_bills (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (r : Terminal n m)
    (table : Marginals F (ports D))
    (rows : ∀ g : Pinned B.G, ∀z∈F, 0<z.2 → 2*(dist z.1.src z.1.dst : ℝ) ≤
      exteriorLength (ports D) g.val z.1+bonus (atPorts D g) (natural r) (mark (ports D) z.1)) :
    mass F (ports D) 0 1 ≤ 1/2 := by
  let P := ports D
  let σ := Equiv.refl FourPorts
  obtain ⟨p,S,_,_,pr,loss⟩ := B.every_split_unit_loss (D.permuted σ) dual
  let g := extension D σ p
  let L := atPorts D g
  have pay := bill_mono_on F feas.1 (fun q => 2*(dist q.src q.dst : ℝ))
    (fun q => exteriorLength P g.val q + bonus L (natural r) (mark P q))
    (rows g)
  simp only [bonus,bill_add,bill_mul,bill_reward,measure_port] at pay
  have ext := exterior_paid D g F feas
  have cost := shortcut_total D p
  change outsideCharge D g + d (L 0) (L 1) + d (L 2) (L 3) = _ at cost
  change bill F (exteriorLength P g.val) ≤ outsideCharge D g at ext
  have row := table.row0
  have col := table.col1
  change mass F P 0 1 + mass F P 0 3 = 1 at row
  change mass F P 0 1 + mass F P 2 1 = 1 at col
  have first : load F (P.edge 1) = 1 := table.full1
  have second : load F (P.edge 3) = 1 := table.full3
  rw [first,second,one_mul,one_mul,(ceiling_iff_saturated feas).mpr sat] at pay
  have same : mass F P 2 1 = mass F P 0 3 := by linarith only [row,col]
  change 2 * terminalCeiling B.G B.c ≤ bill F (exteriorLength P g.val) + (d (L 0) (L 1) + d (L 2) (L 3) + mass F P 0 3 * (2 - d (natural r) (L 0)) + mass F P 2 1 * (2 + d (natural r) (L 0))) at pay
  rw [same] at pay
  change mass F P 0 1 ≤ 1/2
  linarith only [row,pay,ext,cost,pr,loss]

private theorem half_upper (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (s r t : Terminal n m) (center : f.val v=natural s) (far : f.val ((ports D).neighbor 0)=natural r)
    (arm : (ports D).neighbor 2=B.G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (table : Marginals F (ports D)) : mass F (ports D) 0 1 ≤ 1/2 :=
  half_upper_of_bills B dual D F feas sat r table (fun g z mem pos =>
    turn_bill D B.one f g s r t center far arm rs st z.1 (geo z mem pos) (sat.2 z mem pos) (table.routing z mem pos))

/-- Exact masses in the same original stock at a full four-edge
(port 0) and its full opposite-color physical terminal arm (port 2). -/
theorem half_turns (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (s r t : Terminal n m) (center : f.val v=natural s) (far : f.val ((ports D).neighbor 0)=natural r)
    (arm : (ports D).neighbor 2=B.G.terminal t) (rs : dist s r=2) (st : dist s t=1)
    (full0 : load F ((ports D).edge 0)=1) (full2 : load F ((ports D).edge 2)=1) :
    mass F (ports D) 0 1=1/2 ∧ mass F (ports D) 0 3=1/2 ∧
    mass F (ports D) 2 1=1/2 ∧ mass F (ports D) 2 3=1/2 := by
  let P := ports D
  have four : price f (P.edge 0)=4 := by
    change price f (D.arm (slot 0))=4
    rw [price_arm,center,show f.val (D.neighbor (slot 0))=natural r from far,natural_distance,rs]
  have positive : 0<price f (P.edge 2) := by
    change 0<price f (D.arm (slot 2))
    rw [price_arm,center,show D.neighbor (slot 2)=B.G.terminal t from arm,f.property,natural_distance,st]
    decide
  have table := actual_marginals D B.one F feas f geo four positive full0 full2
  have first := half_upper B dual D f F feas sat geo s r t center far arm rs st table
  let Q := ports (D.permuted outsidePair)
  have edge0 : Q.edge 0 = P.edge 0 := by rfl
  have edge1 : Q.edge 1 = P.edge 3 := by rfl
  have edge2 : Q.edge 2 = P.edge 2 := by rfl
  have n0 : Q.neighbor 0 = P.neighbor 0 := by rfl
  have n2 : Q.neighbor 2 = P.neighbor 2 := by rfl
  have alt := actual_marginals (D.permuted outsidePair) B.one F feas f geo
    (edge0 ▸ four) (edge2 ▸ positive) (edge0 ▸ full0) (edge2 ▸ full2)
  have second := half_upper B dual (D.permuted outsidePair) f F feas sat geo s r t center ((congrArg f.val n0).trans far) (n2.trans arm) rs st alt
  have swap : mass F Q 0 1 = mass F P 0 3 := by
    unfold mass double mark
    rw [edge0,edge1]
  rw [show (ports (D.permuted outsidePair)) = Q from rfl,swap] at second
  have row := table.row0
  have col1 := table.col1
  have col3 := table.col3
  change mass F (ports D) 0 3 ≤ 1/2 at second
  exact ⟨by linarith only [row,first,second],by linarith only [row,first,second],
    by linarith only [row,first,second,col1],by linarith only [row,first,second,col3]⟩

end
end Multiflow.DoubleClique.Island.PriceFour.Mixed
