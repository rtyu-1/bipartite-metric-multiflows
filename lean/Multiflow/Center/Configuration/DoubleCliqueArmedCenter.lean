import Multiflow.Existence.Splitting.DoubleCliqueThreeSplitPrices
import Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyTight

/-! The three actual split children exclude an unarmed ordinary site in a
unique-center minimum obstruction. All comparisons use the same original stock. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterSplit
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- The three prices are on the unit-capacity split graphs; only the
original stock must obey the upper bound u on the four port loads. -/
theorem three_child_costs (D : FourFork G c v) (one : ∀ e, c e = 1)
    (F : Stock G) (feasible : Feasible G c F) (u : ℝ) (hu : u ≤ 1)
    (loads : ∀ i, load F (D.arm i) ≤ u)
    (f : Pinned (D.permuted (Equiv.refl _)).network) (g : Pinned (D.permuted uncross).network)
    (h : Pinned (D.permuted outsidePair).network) :
    3 * value F ≤ pinnedCost (D.permuted (Equiv.refl _)).capacity f +
      pinnedCost (D.permuted uncross).capacity g + pinnedCost (D.permuted outsidePair).capacity h + 4*u := by
  let A := D.permuted (Equiv.refl _)
  let B := D.permuted uncross
  let C := D.permuted outsidePair
  have price := raw_three_split_loss (ports D) c (covers_ports D one)
    (fun t => (D.ordinary t).symm) F feasible.1 feasible.2 u (fun i => loads (slot i))
    (extension D _ f).val (extension D _ g).val (extension D _ h).val
    (extension D _ f).property (extension D _ g).property (extension D _ h).property
  change 6 * value F ≤ outsideCharge D (extension D _ f) + outsideCharge D (extension D _ g) +
    outsideCharge D (extension D _ h) + u * SplitMetric.limit (atPorts D (extension D _ f))
      (atPorts D (extension D _ g)) (atPorts D (extension D _ h)) at price
  rw [limit_eq] at price
  have nonneg : (0 : ℝ) ≤ A.asRows.chordCharge f + B.asRows.chordCharge g + C.asRows.chordCharge h := by positivity
  have cut := mul_nonneg (sub_nonneg.mpr hu) nonneg
  dsimp only [A,B,C] at cut
  linarith only [price,charge_eq D _ f,charge_eq D _ g,charge_eq D _ h,cut]

end
end Multiflow.DoubleClique.Island.CenterSplit

namespace Multiflow.DoubleClique.Island
open CenterSplit

/-- Every four-port presentation of an ordinary site in the central
obstruction has a physical edge joining the site to a true terminal. -/
theorem CenterCase.terminal_neighbor (B : CenterCase n m centerOrigin)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ i t, D.neighbor i = B.G.terminal t := by
  classical
  by_contra! no
  obtain ⟨F,valid,sat,cap⟩ := B.unarmed_two_sevenths D no dual
  obtain ⟨a,f,X,ha,_,_,fx,ceA,_⟩ := B.split_certificate (D.permuted (Equiv.refl _)) (dual _)
  obtain ⟨b,g,Y,hb,_,_,gy,ceB,_⟩ := B.split_certificate (D.permuted uncross) (dual _)
  obtain ⟨c,h,Z,hc,_,_,hz,ceC,_⟩ := B.split_certificate (D.permuted outsidePair) (dual _)
  have ports (i) : load F (D.arm i) ≤ 5/7 := by
    simpa only [FourFork.starCapacity,D.mem_armSet,if_true,show (1:ℝ)-2/7=5/7 by norm_num] using cap (D.arm i)
  have prices := three_child_costs D B.one F valid (5/7) (by norm_num) ports f g h
  rw [(ceiling_iff_saturated valid).mpr sat] at prices
  have pa : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have pb : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have pc : (1 : ℝ) ≤ c := by exact_mod_cast hc
  linarith

end Multiflow.DoubleClique.Island
