import Multiflow.Center.Matchings.DoubleCliquePhysicalCorners

/-! Both biased capacities on exactly the same shortcut records. Reversing
the choice of preferred port changes the unit-split network, but does not
rename vertices of the four-shortcut graph or alter its exterior edges. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PhysicalCorner
noncomputable section
open scoped Classical
open Finset CenterSplit
open private exterior old_price old_chord from Multiflow.Center.Matchings.DoubleCliquePhysicalCorners
open private d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private weightedLength interchange value_le_weighted from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
variable (D : FourFork G c v)

def alternate := D.permuted outsidePair
def otherBias (p : ℝ) := capacity D 0 (1/2) p (1/2)

private theorem alternate_exterior (g : Pinned (alternate D).network) :
    exterior (alternate D) g = exterior D g := by
  apply sum_congr rfl
  intro e _
  by_cases he : ForkRows.kept (v := v) e
  · simp [ForkRows.kept] at he
    simp [lengthOf,FourFork.network,FourFork.capacity,ForkRows.network,ForkRows.capacity,
      ForkRows.leg,ForkRows.oldLeg,ForkRows.kept,he]
  · simp [FourFork.capacity,ForkRows.capacity,he]

private theorem alternate_price (g : Pinned (alternate D).network) :
    pinnedCost (alternate D).capacity g = exterior D g + (fee D g 0 1 : ℝ)/2 + (fee D g 1 0 : ℝ)/2 := by
  rw [old_price,alternate_exterior]
  have pos (k : Fin 2) (b : Bool) :
      port (alternate D) k b = port D (if b then 1-k else k) b := by
    apply congrArg (Fintype.equivFin (ForkRows.Survivor v))
    apply Subtype.ext
    change D.neighbor (outsidePair (k,b)) = D.neighbor _
    apply congrArg D.neighbor
    fin_cases k <;> cases b <;> decide +kernel
  simp [fee,pos]

private theorem actual_arm {b : Terminal n m} (arm : D.neighbor (1,false) = G.terminal b) (g : Pinned D.network) :
    g.val (port D 1 false) = natural b := by
  have pin : port D 1 false = D.network.terminal b := congrArg (Fintype.equivFin (ForkRows.Survivor v))
    (Subtype.ext arm)
  rw [pin,g.property]

/-- A tight biased stock fills all its positively priced physical
shortcuts, including the two opposite-root records of weight one half. -/
private theorem tight_full (g : Pinned D.network) (qcap : Fin (network D).nE → ℝ)
    (F : Stock (network D)) (nn : ∀ z ∈ F, 0 ≤ z.2) (caps : ∀ e, load F e ≤ qcap e)
    (tight : value F = price D g qcap) (e) (pos : 0 < lengthOf (G := network D) g.val e) :
    load F e = qcap e := by
  let l := lengthOf (G := network D) g.val
  have adm := pinned_admissible (G := network D) g.val g.property
  have le := value_le_weighted adm F nn
  rw [interchange,tight] at le
  have each (j) := mul_le_mul_of_nonneg_left (caps j) (adm.1 j)
  have eq := (sum_eq_sum_iff_of_le (fun j _ => each j)).mp ((sum_le_sum (fun j _ => each j)).antisymm le) e (mem_univ _)
  exact mul_left_cancel₀ pos.ne' eq

/-- The two biased graphs use the same edge-to-endpoints map. The price
four on the wrong B socket forces that particular half-shortcut to fill. -/
theorem two_biases (B : CenterCase n m centerOrigin) {x : Fin B.G.nV} (D : FourFork B.G B.c x)
    (dual : ∀ H : Network n m, PinnedDuality H) {b : Terminal n m}
    (arm : D.neighbor (1,false) = B.G.terminal b) {p : ℝ} (small : p ≤ 1/2)
    (F H : Stock (network D)) (nnF : ∀ z ∈ F, 0 ≤ z.2) (nnH : ∀ z ∈ H, 0 ≤ z.2)
    (capF : ∀ e, load F e ≤ biased D p e) (capH : ∀ e, load H e ≤ otherBias D p e)
    (topF : terminalCeiling B.G B.c ≤ value F) (topH : terminalCeiling B.G B.c ≤ value H) :
    ∃ (f : Pinned D.network) (g : Pinned (alternate D).network) (ξ η : Terminal n m),
      f ∈ minimizers D.network D.capacity ∧ g ∈ minimizers (alternate D).network (alternate D).capacity ∧
      dist b ξ = 2 ∧ dist b η = 2 ∧
      f.val (port D 0 false) = natural ξ ∧ f.val (port D 0 true) = natural ξ ∧
      f.val (port D 1 true) = natural b ∧
      g.val (port D 0 false) = natural η ∧ g.val (port D 1 true) = natural η ∧
      g.val (port D 0 true) = natural b ∧
      fee D f 1 0 = 4 ∧ fee D g 1 1 = 4 ∧ value F = price D f (biased D p) ∧
      value H = price D g (otherBias D p) ∧
      price D f (common D) = terminalCeiling B.G B.c + 1 ∧
      price D g (common D) = terminalCeiling B.G B.c + 1 ∧
      load F ((1 : Fin 2).natAdd D.network.nE) = 1/2 ∧
      load H (((1 : Fin 2).natAdd B.G.nE).castAdd 2) = 1/2 := by
  obtain ⟨f,ξ,mf,first,fw,fi,fj,feeF,tF,gapF⟩ :=
    CenterCase.physical_biased_corner B D dual b arm small F nnF capF topF
  obtain ⟨g,_,_,mg,eg,oldLoss⟩ := B.every_split_unit_loss (alternate D) dual
  rw [eg] at oldLoss
  have adm := pinned_admissible (G := network D) g.val g.property
  have weak : value H ≤ price D g (otherBias D p) := realWeakDuality _ adm H nnH _ capH
  have old := alternate_price D g
  have bill := price_account D g 0 (1/2) p (1/2)
  change price D g (otherBias D p) = _ at bill
  have commonPrice := price_account D g (1/2) (1/2) (1/2) (1/2)
  change price D g (common D) = _ at commonPrice
  have diam : (fee D g 1 1 : ℝ) ≤ 4 := d_le _ _
  have mult := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (fee D g 0 1) (α := ℝ))
  have aj0 : (fee D g 0 1 : ℝ) = 0 := by
    linarith only [weak,topH,oldLoss,old,bill,diam,mult,Nat.cast_nonneg (fee D g 0 1) (α := ℝ),
      Nat.cast_nonneg (fee D g 1 0) (α := ℝ)]
  have bi0 : (fee D g 1 0 : ℝ) = 0 := by
    rw [aj0] at bill old
    linarith only [weak,topH,oldLoss,old,bill,diam,Nat.cast_nonneg (fee D g 1 0) (α := ℝ)]
  have bj4 : (fee D g 1 1 : ℝ) = 4 := by
    rw [bi0,aj0] at bill old
    linarith only [weak,topH,oldLoss,old,bill,diam]
  have zeroA : fee D g 0 1 = 0 := by exact_mod_cast aj0
  have zeroB : fee D g 1 0 = 0 := by exact_mod_cast bi0
  have far : fee D g 1 1 = 4 := by exact_mod_cast bj4
  have ga : g.val (port D 0 false) = g.val (port D 1 true) := (siteDist_eq_zero _ _).mp zeroA
  have gb : g.val (port D 1 false) = g.val (port D 0 true) := (siteDist_eq_zero _ _).mp zeroB
  have fixed := actual_arm D arm g
  obtain ⟨r,η,root,other,second⟩ := PriceFour.natural_pair far
  change g.val (port D 1 false) = natural r at root
  rw [fixed] at root
  have rb : b = r := by cases b <;> cases r <;> simp_all [natural]
  have gb' : g.val (port D 0 true) = natural b := gb.symm.trans fixed
  have gw : g.val (port D 0 false) = natural η := ga.trans other
  have ai4 : fee D g 0 0 = 4 := by
    simp only [fee,gw,gb',siteDist_symm (natural η),natural_distance,rb ▸ second]
  have f4 : fee D f 0 1 = 4 := by
    simp only [fee,fw,fj,siteDist_symm (natural ξ),natural_distance,first]
  simp only [ai4,aj0,bi0,bj4,Nat.cast_ofNat] at commonPrice old bill
  have tH : value H = price D g (otherBias D p) := by linarith only [oldLoss,topH,old,bill,weak]
  rw [f4] at gapF
  refine ⟨f,g,ξ,η,mf,mg,first,rb ▸ second,fw,fi,fj,gw,other,gb',feeF,far,tF,tH,
    by norm_num at gapF; linarith,by linarith only [oldLoss,old,commonPrice],?_,?_⟩
  · let e := (1 : Fin 2).natAdd D.network.nE
    have pos : 0 < lengthOf (G := network D) f.val e := by
      change 0 < (siteDist (f.val ((network D).edge e).1) (f.val ((network D).edge e).2) : ℝ) / 2
      have dist' : siteDist (f.val (port D 1 false)) (f.val (port D 0 true)) = 4 := feeF
      have edge : (network D).edge e = (port D 1 false,port D 0 true) := by
        simp only [e,network,Fin.addCases_right,show (1 : Fin 2) ≠ 0 by decide,if_false]
      rw [edge]
      norm_num [dist']
    have eq := tight_full D f _ F nnF capF tF e pos
    simpa [biased,capacity,e] using eq
  · let e := ((1 : Fin 2).natAdd B.G.nE).castAdd 2
    have pos : 0 < lengthOf (G := network D) g.val e := by
      change 0 < (siteDist (g.val ((network D).edge e).1) (g.val ((network D).edge e).2) : ℝ) / 2
      have dist' : siteDist (g.val (port D 1 false)) (g.val (port D 1 true)) = 4 := far
      simp only [e,network,Fin.addCases_left,old_chord]
      change 0 < (siteDist (g.val (port D 1 false)) (g.val (port D 1 true)) : ℝ) / 2
      norm_num [dist']
    have eq := tight_full D g _ H nnH capH tH e pos
    simpa [otherBias,capacity,e] using eq

end
end Multiflow.DoubleClique.Island.PhysicalCorner
