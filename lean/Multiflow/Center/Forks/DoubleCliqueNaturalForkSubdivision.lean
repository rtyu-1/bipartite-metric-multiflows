import Multiflow.Existence.Splitting.DoubleCliqueNaturalReductionFork

/-! A feasible stock can be carried into an edge subdivision at the
same or higher objective, by restricting the subdivided dual potential. -/
namespace Multiflow.DoubleClique.Island.Subdivision
variable {n m : ℕ} (G : Network n m) (e : Fin G.nE)

private def restrict (f : Pinned (network G e)) : Pinned G :=
  ⟨fun u => f.val u.castSucc, f.property⟩

private theorem cost_restrict (c : Fin G.nE → ℕ) (f : Pinned (network G e)) :
    pinnedCost c (restrict G e f) ≤ pinnedCost (capacity G e c) f := by
  classical
  let w (j : Fin G.nE) := lengthOf (G := G) (restrict G e f).val j * (c j : ℝ)
  have orig : pinnedCost c (restrict G e f) = (∑ j, if j=e then 0 else w j) + w e := by
    change (∑ j, w j) = _
    conv_rhs => rw [show w e = ∑ j, if j=e then w j else 0 by simp]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j=e <;> simp [h]
  rw [orig]
  unfold pinnedCost dualCost
  change _ ≤ ∑ j : Fin (G.nE + 2), _
  rw [Fin.sum_univ_add]
  have old (j : Fin G.nE) : lengthOf (G := network G e) f.val (j.castAdd 2) *
      (capacity G e c (j.castAdd 2) : ℝ) = if j=e then 0 else w j := by
    by_cases h : j=e <;> simp [h,w,lengthOf,network,capacity,restrict]
  simp_rw [old]
  apply add_le_add_left
  simp only [Fin.sum_univ_two,network,capacity,Fin.addCases_right,lengthOf,w,restrict]
  simp only [ite_true,if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  have tri := siteDist_triangle (f.val (G.edge e).1.castSucc) (f.val (Fin.last _))
    (f.val (G.edge e).2.castSucc)
  have h : (siteDist (f.val (G.edge e).1.castSucc) (f.val (G.edge e).2.castSucc) : ℝ) ≤
      siteDist (f.val (G.edge e).1.castSucc) (f.val (Fin.last _)) +
      siteDist (f.val (Fin.last _)) (f.val (G.edge e).2.castSucc) := by exact_mod_cast tri
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg _)

theorem real_subdivide (c : Fin G.nE → ℕ) (dual : PinnedDuality (network G e))
    (F : Stock G) (valid : Feasible G c F) :
    ∃ S : Stock (network G e), Feasible (network G e) (capacity G e c) S ∧ value F ≤ value S := by
  obtain ⟨S,g,nn,cap,pay⟩ := dual (fun j => (capacity G e c j : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value S = pinnedCost (capacity G e c) g at pay
  have bound : value F ≤ pinnedCost c (restrict G e g) := weakDuality
    (pinned_admissible _ (restrict G e g).property) valid
  exact ⟨S,⟨nn,cap⟩,(bound.trans (cost_restrict G e c g)).trans_eq pay.symm⟩

end Multiflow.DoubleClique.Island.Subdivision

namespace Multiflow.DoubleClique.Island.NaturalFork
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- A lower bound for every potential on the full split gives Hirai's
splittability certificate on the physical graph with two split vertices. -/
theorem single_of_child_prices (D : FourFork G c v) (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned G) (lower : ∀ p : Pinned D.network, pinnedCost c f ≤ pinnedCost D.capacity p) :
    SingleSplittableFork G c v := by
  obtain ⟨R,p,nn,cap,price⟩ := dual D.network (fun e => (D.capacity e : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value R = pinnedCost D.capacity p at price
  obtain ⟨Q,qok,qv⟩ := Subdivision.real_subdivide D.network ((1 : Fin 2).natAdd G.nE) D.capacity
    (dual _) R ⟨nn,cap⟩
  obtain ⟨S,sok,sv⟩ := Subdivision.real_subdivide D.singleNetwork (((0 : Fin 2).natAdd G.nE).castAdd 2)
    D.partialCapacity (dual _) Q qok
  refine ⟨D,fun F opt => ⟨S,sok,?_⟩⟩
  exact (weakDuality (pinned_admissible _ f.property) opt.1).trans
    (((lower p).trans_eq price.symm).trans (qv.trans sv))

end Multiflow.DoubleClique.Island.NaturalFork
