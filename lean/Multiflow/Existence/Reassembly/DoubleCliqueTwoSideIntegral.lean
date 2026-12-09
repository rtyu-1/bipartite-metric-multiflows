import Multiflow.Existence.Reassembly.DoubleCliqueTwoSideNaturalPins
import Multiflow.Existence.Reassembly.DoubleCliquePartitionParity
import Multiflow.Existence.Reassembly.DoubleCliqueTwoSideForkBase
import Multiflow.Center.Configuration.DoubleCliqueArmedCenter

/-! Integral rounding for the complete bipartite metric with two poles.
The three complete splits have total real loss at most four. Their optima
are terminal partition costs with the same parity as the parent, so at
least one split preserves the optimum. -/
namespace Multiflow.DoubleClique.Island.TwoSide

open CenterSplit

private theorem optimal_price {r : ℕ} (G : Network 2 r) (c : Fin G.nE → ℕ)
    (dual : PinnedDuality G) (eu : InnerEuler G c) :
    ∃ (F : Stock G) (f : Pinned G) (z : ℕ), Optimal G c F ∧
      value F = (z : ℝ) ∧ pinnedCost c f = (z : ℝ) ∧
      z % 2 = (∑ i : Fin r, degree G c (G.terminal (.inr i))) % 2 := by
  classical
  obtain ⟨F,t,opt,pin,price⟩ := terminal_partition_duality dual c
  let z := ∑ e, dist (t (G.edge e).1) (t (G.edge e).2) * c e
  let f : Pinned G := ⟨fun v => natural (t v), fun a => congrArg natural (pin a)⟩
  have realPrice : (z : ℝ) = ∑ e, (dist (t (G.edge e).1) (t (G.edge e).2) : ℝ) * c e := by
    simp [z]
  refine ⟨F,f,z,opt,price.trans realPrice.symm,?_,partition_cost_mod_two G c eu t pin⟩
  rw [realPrice]
  unfold pinnedCost dualCost
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [lengthOf, f]
  rw [natural_distance]
  push_cast
  ring

private theorem inner_of_unitFour {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}
    (normal : UnitFour G c) : InnerEuler G c := by
  intro v ordinary
  rw [normal.2 v ordinary]
  exact ⟨2,rfl⟩

private theorem split_upper {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
    (P : FourFork G c v) (f : Pinned G) (S : Stock P.network)
    (valid : Feasible P.network P.capacity S) : value S ≤ pinnedCost c f := by
  let D := P.asRows
  let g : Pinned D.network := ⟨fun u => f.val (D.expansion.vertex u),
    fun s => (congrArg f.val (D.expansion.terminal s)).trans (f.property s)⟩
  have recovers : D.replacement g (f.val v) = f := by
    apply Subtype.ext
    funext x
    by_cases eq : x = v
    · subst x
      exact D.replacement_at g _
    · rw [D.replacement_off g _ x eq]
      simp [g,ForkRows.expansion]
  have short : D.chordCharge g ≤ D.starCharge g (f.val v) := by
    unfold ForkRows.chordCharge ForkRows.starCharge
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    simp only [Fintype.sum_bool]
    have h := siteDist_triangle (D.portLabel g (i,false)) (f.val v) (D.portLabel g (i,true))
    rw [siteDist_symm (D.portLabel g (i,false)) (f.val v)] at h
    omega
  have account := D.price_replacement g (f.val v)
  rw [recovers] at account
  have bound : value S ≤ pinnedCost D.capacity g :=
    weakDuality (pinned_admissible g.val g.property) valid
  have metric : (D.chordCharge g : ℝ) ≤ D.starCharge g (f.val v) := by exact_mod_cast short
  linarith

/-- At a four-valent ordinary vertex with a presentation of its four
nonloop arms, some complete split retains the optimal real objective.
Each child uses the same terminal degrees, including parallel edges. -/
theorem exists_lossless_split {r : ℕ} {G : Network 2 r} {c : Fin G.nE → ℕ}
    {v : Fin G.nV} (D : FourFork G c v) (normal : UnitFour G c)
    (unit : ∀ e, c e = 1) (dual : ∀ H : Network 2 r, PinnedDuality H) :
    ∃ σ : Equiv.Perm FourPorts, (σ = Equiv.refl _ ∨ σ = uncross ∨ σ = outsidePair) ∧
      ∃ (F : Stock G) (f : Pinned G) (S : Stock (D.permuted σ).network),
        Optimal G c F ∧ Optimal (D.permuted σ).network (D.permuted σ).capacity S ∧
        value F = pinnedCost c f ∧ value S = value F := by
  obtain ⟨F,f,z,best,reward,price,parity⟩ := optimal_price G c (dual G) (inner_of_unitFour normal)
  let A := D.permuted (Equiv.refl _)
  let B := D.permuted uncross
  let C := D.permuted outsidePair
  have child (P : FourFork G c v) :
      ∃ (S : Stock P.network) (g : Pinned P.network) (a : ℕ),
        Optimal P.network P.capacity S ∧ value S = (a : ℝ) ∧
        pinnedCost P.capacity g = (a : ℝ) ∧ a % 2 = z % 2 := by
    obtain ⟨S,g,a,opt,hs,hg,ha⟩ := optimal_price P.network P.capacity
      (dual _) (inner_of_unitFour (P.unitFour normal))
    exact ⟨S,g,a,opt,hs,hg,ha.trans ((congrArg (· % 2) P.blueDegree_split).trans parity.symm)⟩
  obtain ⟨X,g,a,okX,vX,pX,pa⟩ := child A
  obtain ⟨Y,h,b,okY,vY,pY,pb⟩ := child B
  obtain ⟨Z,j,d,okZ,vZ,pZ,pd⟩ := child C
  have bounded := three_child_costs D unit F best.1 1 le_rfl
    (fun i => by simpa only [unit,Nat.cast_one] using best.1.2 (D.arm i)) g h j
  change 3 * value F ≤ pinnedCost A.capacity g + pinnedCost B.capacity h +
    pinnedCost C.capacity j + 4 * 1 at bounded
  rw [reward,pX,pY,pZ] at bounded
  have total : 3*z ≤ a+b+d+4 := by exact_mod_cast bounded
  have choices : z ≤ a ∨ z ≤ b ∨ z ≤ d := by omega
  have equal (P : FourFork G c v) (S : Stock P.network) (opt : Optimal P.network P.capacity S)
      (high : (z : ℝ) ≤ value S) : value S = value F := by
    rw [reward]
    exact le_antisymm ((split_upper P f S opt.1).trans_eq price) high
  have tight := reward.trans price.symm
  rcases choices with ha | hb | hd
  · refine ⟨_,Or.inl rfl,F,f,X,best,okX,tight,equal A X okX ?_⟩
    rw [vX]; exact_mod_cast ha
  · refine ⟨_,Or.inr (Or.inl rfl),F,f,Y,best,okY,tight,equal B Y okY ?_⟩
    rw [vY]; exact_mod_cast hb
  · refine ⟨_,Or.inr (Or.inr rfl),F,f,Z,best,okZ,tight,equal C Z okZ ?_⟩
    rw [vZ]; exact_mod_cast hd

/-- The Eulerian integer bound for every size of the opposite terminal
part follows from the same finite pinned duality used in the spectrum. -/
theorem eulerBound_of_pinned_duality {r : ℕ}
    (dual : ∀ G : Network 2 r, PinnedDuality G) : EulerBound 2 r 1 := by
  by_contra failure
  let t : Terminal 2 r := .inl 0
  obtain ⟨B,one,nd,_⟩ := connected_positive_obstruction_of_failure failure (by decide) t dual
  obtain ⟨v,⟨D⟩⟩ := B.exists_fourFork_of_unit (by decide) t dual one nd
  obtain ⟨σ,_,F,f,S,_,opt,tight,same⟩ := exists_lossless_split D B.normal one dual
  let P := D.permuted σ
  apply B.bad
  apply P.lift_grid (by decide : 0 < 1) _ (pinned_admissible f.val f.property) S opt.1
    (tight.symm.trans same.symm).le
  exact B.smaller _ _ (P.unitFour B.normal)
    ((lt_or_eq_of_le P.ordinaryMass_le).imp id (fun eq => ⟨eq,P.fewer_vertices⟩))

end Multiflow.DoubleClique.Island.TwoSide
