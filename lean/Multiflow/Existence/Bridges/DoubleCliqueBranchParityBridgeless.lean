import Multiflow.Existence.Bridges.DoubleCliqueBranchParityDonorStock
import Multiflow.Center.TerminalArms.DoubleCliqueOrdinaryTwoPaths

/-! A two-branch obstruction forces a bridge in the physical ordinary
subgraph. In the bridgeless case each color routes two halves to one
donor site, which uses at most one half of any ordinary edge. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open CutParity TerminalArmEdge
open Multiflow.DegreeFour (Reach)
variable {n m : ℕ} {G : Network n m}

/-- A cut of actual ordinary vertices crossed by exactly this physical
ordinary edge. Terminal arms do not enter this definition. -/
def OrdinaryBridge (G : Network n m) (e : Fin G.nE) : Prop :=
  IsOrdinaryEdge G e ∧ ∃ side : Fin G.nV → Bool,
    side (G.edge e).1 ≠ side (G.edge e).2 ∧
    ∀ f, f ≠ e → IsOrdinaryEdge G f → side (G.edge f).1 = side (G.edge f).2

private theorem side_of_walk (side : Fin G.nV → Bool) {u w : Fin G.nV} (xs : PhysicalSteps G)
    (walk : G.WalksTo u xs w) (same : ∀ e ∈ xs.map Prod.fst, side (G.edge e).1 = side (G.edge e).2) :
    side u = side w := by
  induction xs generalizing u with
  | nil => exact congrArg side (show u = w from walk)
  | cons z rest ih =>
    obtain ⟨e,v⟩ := z
    have tail := ih walk.2 (fun j hj => same j (List.mem_cons_of_mem _ hj))
    have move := same e (by simp)
    rcases walk.1 with h|h
    · exact (show side u = side v by simpa [h] using move).trans tail
    · exact (show side v = side u by simpa [h] using move).symm.trans tail

theorem UniqueCenterFailure.two_paths_to_donor (B : UniqueCenterFailure n m) (no : ¬ ∃ e, OrdinaryBridge B.G e)
    {a : Index B.G} (D : ArmDonation a) : D.Linked := by
  classical
  have path := B.conn _ _ (ordinary a) (ordinary D.left)
  obtain ⟨xs,main,ord⟩ := path
  have valid (e) (he : e ∈ xs.map Prod.fst) : IsOrdinaryEdge B.G e := (ord e he).2
  have avoid (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e) :
      ∃ ys, B.G.WalksTo (base a) ys (base D.left) ∧
        ∀ j ∈ ys.map Prod.fst, IsOrdinaryEdge B.G j ∧ j ≠ e := by
    let P (j : Fin B.G.nE) := IsOrdinaryEdge B.G j ∧ j ≠ e
    let R := Reach B.G.edge P (base a)
    by_cases joins : R (base D.left)
    · exact FourValent.to_walk joins
    let side (v : Fin B.G.nV) := decide (R v)
    have closed (j : Fin B.G.nE) (ne : j ≠ e) (oj : IsOrdinaryEdge B.G j) :
        side (B.G.edge j).1 = side (B.G.edge j).2 := by
      have step : Reach B.G.edge P (B.G.edge j).1 (B.G.edge j).2 := .edge _ ⟨oj,ne⟩
      have equiv : R (B.G.edge j).1 ↔ R (B.G.edge j).2 := ⟨fun h => h.trans step,fun h => h.trans step.symm⟩
      simp only [side,decide_eq_decide]; exact equiv
    have cross : side (B.G.edge e).1 ≠ side (B.G.edge e).2 := by
      intro eq
      have all (j) (hj : j ∈ xs.map Prod.fst) : side (B.G.edge j).1 = side (B.G.edge j).2 := by
        by_cases same : j = e
        · exact same ▸ eq
        · exact closed j same (valid j hj)
      have bad := side_of_walk side xs main all
      have left : side (base a) = true := decide_eq_true (show R (base a) from .refl _)
      have right : side (base D.left) = false := decide_eq_false joins
      simp [left,right] at bad
    exact (no ⟨e,oe,side,cross,closed⟩).elim
  obtain ⟨l,r,wl,wr,ol,orr,dis,_,_⟩ := TwoPaths.of_no_bridge B.G (IsOrdinaryEdge B.G) _ _ ⟨xs,main,valid⟩ avoid
  exact ⟨l,r,wl,wr,ol,orr,dis⟩

/-- An explicit half-integral optimum on the original unit network in
the bridgeless two-branch case. -/
theorem UniqueCenterFailure.two_branch_grid_of_bridgeless (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (a b : Index B.G) (diff : base a ≠ base b) (only : branching B.G = {base a,base b})
    (no : ¬ ∃ e, OrdinaryBridge B.G e) : GridOpt B.G B.c 2 := by
  have opp := B.two_branch_opposite dual red blue a b diff only
  obtain ⟨D⟩ := B.donation dual a b only (by omega)
  have rev : dist (root b) (root a) = 1 := by
    suffices symm : ∀ s t : Terminal n m, dist s t = dist t s by rw [symm]; exact opp
    intro s t
    cases s <;> cases t <;> simp [dist,eq_comm]
  obtain ⟨E⟩ := B.donation dual b a (by rw [only,Finset.pair_comm]) (by omega)
  exact B.two_donations_grid dual red blue a b only opp D E (B.two_paths_to_donor no D) (B.two_paths_to_donor no E)

/-- When the obstruction has only two branching vertices, some physical
ordinary edge is the unique crossing of an ordinary cut. -/
theorem UniqueCenterFailure.bridge_of_two_branching (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (t : Terminal n m) (two : (branching B.G).card = 2) : ∃ e, OrdinaryBridge B.G e := by
  classical
  obtain ⟨u,v,ne,both⟩ := Finset.card_eq_two.mp two
  have arm (z : Fin B.G.nV) (atZ : z ∈ branching B.G) : ∃ a : Index B.G, base a = z := by
    have three := (Finset.mem_filter.mp atZ).2
    have pos : 0 < (ordinaryEdgesAt B.G z).card := by omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    have oz := ordinary_incident hi
    obtain ⟨e,s,join⟩ := (B.subcubic_at dual t z oz).1
    let a : Index B.G := ⟨e,z,s,oz,join⟩
    exact ⟨a,base_eq a oz join⟩
  obtain ⟨a,ea⟩ := arm u (by rw [both]; simp)
  obtain ⟨b,eb⟩ := arm v (by rw [both]; simp)
  by_contra no
  exact B.bad (B.two_branch_grid_of_bridgeless dual red blue a b (ea ▸ eb ▸ ne) (by rw [ea,eb,both]) no)

end
end Multiflow.DoubleClique.Island
