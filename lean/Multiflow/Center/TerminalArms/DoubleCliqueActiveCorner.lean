import Multiflow.Center.NeighborLabels.DoubleCliqueABBCornerTraffic
import Multiflow.Center.TerminalArms.DoubleCliqueArmCornerMasks

/-! Every active nomination admits an actual pure half from the terminal arm.
When two or three nominations are active, their common root also determines
the other terminal of each positive path on the selected port. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m} {S : SingleArm D s}

/-- In each of the three profiles a selected active ordinary port has a
pure half in a saturated corner stock. A second active nomination fixes
the actual terminal pair on that port. -/
theorem NaturalArmWitnesses.active_corner_pure (W : NaturalArmWitnesses S)
    (hn : 3 ≤ n) (hm : 3 ≤ m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i : Fin 3) (active : dist s (W.root i)=2) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      (∀ j, load F (D.arm (port j)) ≤ 1/2) ∧
      load F (D.arm (port i)) = 1/2 ∧ ∀ a∈F, 0<a.2 → a.1.uses (D.arm (port i)) = true →
        a.1.uses (D.arm (0,false)) = true ∧
          ((∃ j, j ≠ i ∧ dist s (W.root j)=2) →
            (a.1.src=s ∧ a.1.dst=W.root i) ∨ (a.1.src=W.root i ∧ a.1.dst=s)) := by
  by_cases another : ∃ j, j ≠ i ∧ dist s (W.root j)=2
  · obtain ⟨j,ji,aj⟩ := another
    obtain ⟨k,ik,jk⟩ := (by decide +kernel : ∀ i j : Fin 3, i≠j → ∃ k, i≠k ∧ j≠k) i j ji.symm
    have eq := S.same_side_nominees_eq (by omega) (by omega) dual j i ji _ _ aj active (W.price j) (W.price i)
    have sharp : S.price (barrierRow s (W.root i) j) = -2 := by simpa only [eq] using W.price j
    obtain ⟨F,valid,sat,empty,paths⟩ := S.two_corner_root_pairs (dual B.G) i j k ji.symm ik jk
      (W.root i) active (W.price i) sharp
      (S.two_active_corner_rows hn hm dual (W.root i) active i j k ji.symm ik jk (W.price i) sharp)
    obtain ⟨half,pure⟩ := paths i (.inl rfl)
    have cap (l : Fin 3) : load F (D.arm (port l)) ≤ 1/2 := by
      have cover := (by decide +kernel : ∀ i j k : Fin 3, i≠j → i≠k → j≠k →
        ∀ l : Fin 3, (l=i ∨ l=j) ∨ l=k) i j k ji.symm ik jk l
      rcases cover with kept|rfl
      · exact (paths l kept).1.le
      · rw [empty]; norm_num
    refine ⟨F,valid,sat,cap,half,?_⟩
    intro a ha pos used
    obtain ⟨arm,ends⟩ := pure a ha pos used
    exact ⟨arm,fun _ => ends⟩
  · obtain ⟨ij,ik,jk⟩ := (by decide +kernel : ∀ i : Fin 3, i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
    have opposite (j : Fin 3) (ji : j≠i) : dist s (W.root j)=1 := by
      have other : dist s (W.root j)≠2 := fun h => another ⟨j,ji,h⟩
      have far := W.table.barrier_distance j (natural (W.root j)) rfl
      rw [siteDist_symm,natural_distance] at far
      have bound (x y : Terminal n m) : dist x y ≤ 2 := by
        cases x <;> cases y <;> simp [dist] <;> split <;> decide
      have top := bound s (W.root j)
      omega
    obtain ⟨F,valid,sat,cap⟩ := (W.half_corner_iff hn hm dual (fun _ => true)).2
      ⟨⟨0,1,by decide,rfl,rfl⟩,fun _ _ _ _ => rfl⟩
    have halves (l) : load F (D.arm (port l)) ≤ 1/2 := by simpa using cap l
    obtain ⟨full,paths⟩ := S.abb_positive_turns F valid sat halves i (i+1) (i+2) ij ik jk
      _ _ (opposite _ ij.symm) (opposite _ ik.symm) (W.price _) (W.price _)
    refine ⟨F,valid,sat,halves,full i,?_⟩
    intro a ha pos used
    exact ⟨(paths a ha pos).1 used,fun h => (another h).elim⟩

end Multiflow.DoubleClique
