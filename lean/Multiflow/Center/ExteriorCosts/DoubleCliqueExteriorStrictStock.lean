import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
import Multiflow.Existence.Bridges.DoubleCliqueBridgeVertexDeletion
import Multiflow.Model.Duality.DoubleCliquePinnedPadding
import Multiflow.Existence.Reassembly.DoubleCliqueTwoSideIntegral

/-! A common saturated stock strictly underspends the exterior cost of
every nonconstant canonical split witness. The priced edge is an actual
ordinary edge away from the deleted star. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm
open private other filled from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate

variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

private theorem priced_outside (S : SingleArm D s) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (i : Fin 3) (x : Site n m) (ne : x ≠ natural s) (f : Pinned B.G)
    (realizes : S.profileOf (barrier s x i) = profile D f) :
    ∃ e, IsOrdinaryEdge B.G e ∧ e ∉ D.armSet ∧ 0 < lengthOf f.val e := by
  classical
  by_contra lack
  have flat (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e)
      (hu : (B.G.edge e).1 ≠ v) (hw : (B.G.edge e).2 ≠ v) :
      f.val (B.G.edge e).1 = f.val (B.G.edge e).2 := by
    have outside : e ∉ D.armSet := by
      intro member
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp member
      rcases D.joined k with h | h
      · exact hu (congrArg Prod.fst h)
      · exact hw (congrArg Prod.snd h)
    apply (siteDist_eq_zero _ _).mp
    by_contra nz
    have positive := Nat.pos_of_ne_zero nz
    exact lack ⟨e,oe,outside,by unfold lengthOf; positivity⟩
  obtain ⟨j,ij⟩ := (by decide +kernel : ∀ i : Fin 3, ∃ j, i ≠ j) i
  have eq := B.exterior_constant dual red blue hn hm v D.ordinary f.val flat
    (D.neighbor (port i)) (D.neighbor (port j)) (S.ordinary _ (other i)) (S.ordinary _ (other j))
    (D.away _) (D.away _)
  have atPort (k : Fin 3) : f.val (D.neighbor (port k)) = barrier s x i k := by
    have h := congrFun (congrArg Subtype.val realizes) (port k)
    change fill s (barrier s x i) (port k) = f.val (D.neighbor (port k)) at h
    simpa only [filled] using h.symm
  rw [atPort,atPort] at eq
  exact ne (by simpa [barrier,ij] using eq.symm)

/-- All split witnesses use one original stock. At each nonconstant
canonical barrier some positively priced exterior edge is strictly slack,
so the actual weighted exterior load is strictly below the capacity bill. -/
theorem SingleArm.strict_exterior_stock (S : SingleArm D s) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ R : Stock B.G, Optimal B.G B.c R ∧ SaturatedPairing B.G B.c R ∧
      ∀ (i : Fin 3) (x : Site n m) (f : Pinned B.G), x ≠ natural s →
        S.profileOf (barrier s x i) = profile D f →
        (∃ e, IsOrdinaryEdge B.G e ∧ e ∉ D.armSet ∧ 0 < lengthOf f.val e ∧ load R e < 1) ∧
        (∑ e ∈ Finset.univ \ D.armSet, lengthOf f.val e * load R e) < D.exteriorScore f := by
  classical
  obtain ⟨R,opt,sat,spare⟩ := B.saturated_interior (dual _)
  have swapDual : ∀ H : Network m n, PinnedDuality H := fun H => pinnedDuality_swap H (dual _)
  have red : EulerBound 2 m 1 := TwoSide.eulerBound_of_pinned_duality
    (pinnedDuality_mono (by decide) (by omega) hn le_rfl dual)
  have blue : EulerBound 2 n 1 := TwoSide.eulerBound_of_pinned_duality
    (pinnedDuality_mono (by decide) (by omega) hm le_rfl swapDual)
  refine ⟨R,opt,sat,?_⟩
  intro i x f ne realizes
  obtain ⟨e,oe,outside,pos⟩ := priced_outside S hn hm dual red blue i x ne f realizes
  refine ⟨⟨e,oe,outside,pos,spare e oe⟩,?_⟩
  unfold FourFork.exteriorScore
  apply Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (opt.1.2 j)
    ((pinned_admissible f.val f.property).1 j))
  refine ⟨e,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩,mul_lt_mul_of_pos_left ?_ pos⟩
  simpa only [B.one,Nat.cast_one] using spare e oe

end Multiflow.DoubleClique.Island.ExteriorPrice
