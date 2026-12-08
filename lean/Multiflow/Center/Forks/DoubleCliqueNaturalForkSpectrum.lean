import Multiflow.Center.Forks.DoubleCliqueNaturalForkResidual
import Multiflow.Center.Forks.DoubleCliqueNaturalForkThreeLinks
import Multiflow.Center.Forks.DoubleCliqueNaturalForkLinkGeodesics
import Multiflow.Center.TerminalArms.DoubleCliqueNaturalArmSpectrum

/-! A remaining natural-fork obstruction must exhibit three sharp
two-site potentials on the three actual physical pairings. Excluding
such a configuration suffices in the double-clique spectrum. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit ExteriorPrice

/-- The unsolved exchange step at a natural root. The three link prices
have their exact restoring capacities on all physical two-site tests. -/
structure LinkObstruction (n m : ℕ) where
  graph : Network n m
  capacity : Fin graph.nE → ℕ
  normal : UnitFour graph capacity
  unit : ∀ e, capacity e = 1
  pin : Pinned graph
  minimizes : pin ∈ minimizers graph capacity
  vertex : Fin graph.nV
  fork : FourFork graph capacity vertex
  distinct : ¬ ParallelAt graph capacity vertex
  loopless : ∀ e, 0<capacity e → graph.edge e ≠ (vertex,vertex)
  root : Terminal n m
  here : pin.val vertex = natural root
  shape : ResidualShape fork pin root
  critical : (i : Fin 3) → CriticalLink (fork.permuted (pairing i)) pin root
  stock : Stock graph
  optimal : Optimal graph capacity stock
  tight : value stock = pinnedCost capacity pin
  unit_pair : ∃ i j : Fin 3, i≠j ∧ (critical i).capacity=1 ∧ (critical j).capacity=1

/-- When one restoring capacity is two, every optimal stock saturates
the four arms and has the three prescribed crossing loads. -/
theorem LinkObstruction.full_at_two {n m : ℕ} (B : LinkObstruction n m) (k : Fin 3)
    (two : (B.critical k).capacity=2) (F : Stock B.graph) (opt : Optimal B.graph B.capacity F) :
    (∀ i, ((B.critical i).capacity : ℝ) = crossingLoad (B.fork.permuted (pairing i)) F) ∧
      ∀ i, load F ((ports B.fork).edge i)=1 := by
  have price : value F=pinnedCost B.capacity B.pin := (le_antisymm
    (B.optimal.2 F opt.1) (opt.2 B.stock B.optimal.1)).trans B.tight
  have sumLe := critical_sum_le_four B.fork B.unit B.pin B.root B.critical F opt.1 price
  have lower (i : Fin 3) : 1 ≤ (B.critical i).capacity := by rcases (B.critical i).cases with h|h <;> omega
  have total : (∑ i, (B.critical i).capacity)=4 := by
    rw [Fin.sum_univ_three] at sumLe ⊢
    have h := lower 0
    have j := lower 1
    have t := lower 2
    have which : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases which with hk|hk|hk <;> rw [hk] at two <;> omega
  exact loads_of_critical_sum_four B.fork B.unit B.pin B.root B.critical total F opt.1 price

/-- If one of the three capacities is two, every positive through-route
of any optimum follows the two split labels in the indicated order
for each of the three physical pairings. -/
theorem LinkObstruction.through_interval_at_two {n m : ℕ} (B : LinkObstruction n m)
    (k : Fin 3) (two : (B.critical k).capacity=2) (F : Stock B.graph) (opt : Optimal B.graph B.capacity F)
    (a : Fin 3) (z : Route B.graph × ℝ) (hz : z∈F) (pos : 0<z.2) (i j : Fin 4) (ne : i≠j)
    (T : Through (P:=ports (B.fork.permuted (pairing a))) (s:=B.graph.terminal z.1.src)
      (t:=B.graph.terminal z.1.dst) z.1.steps i j) :
    LinkInterval ((B.critical a).sites (slot i).1) ((B.critical a).sites (slot j).1) z.1.src z.1.dst := by
  have price := (le_antisymm (B.optimal.2 F opt.1) (opt.2 B.stock B.optimal.1)).trans B.tight
  exact (B.critical a).through_interval B.unit F opt.1 price ((B.full_at_two k two F opt).1 a)
    z hz pos i j ne T

/-- Any counterexample to the remaining distinct-neighbor natural-fork
statement gives a physical three-test obstruction. -/
theorem distinctNaturalForkInput_of_no_link_obstruction {n m : ℕ}
    (dual : ∀ H : Network n m, PinnedDuality H) (exclude : ¬ Nonempty (LinkObstruction n m)) :
    DistinctNaturalForkInput n m := by
  classical
  intro G c normal one f minim v ordinary noLoop distinct lab
  obtain ⟨s,here⟩ := lab
  by_contra noSplit
  haveI : IsEmpty (LoopReduction.loops c v) := ⟨fun e => noLoop e.val e.property.1 e.property.2⟩
  have deg := LoopReduction.degree_decompose c v normal.1
  have zero : Fintype.card (LoopReduction.loops c v) = 0 := Fintype.card_eq_zero
  rw [normal.2 v ordinary,zero,Nat.mul_zero,Nat.add_zero] at deg
  have effective : LoopReduction.effective c v = c := by
    funext e
    simp [LoopReduction.effective,noLoop e (by rw [one]; decide)]
  have R := LoopReduction.rows c v (r := 2) (by omega) normal.1 ordinary s
  rw [effective] at R
  let D : FourFork G c v := ⟨R.ordinary,R.arm,R.neighbor,R.live,R.away,R.joined,R.cover⟩
  have eu : InnerEuler G c := by
    intro x ox
    rw [normal.2 x ox]
    decide
  let E (i : Fin 3) := Classical.choice
    (criticalLink_of_no_split (D.permuted (pairing i)) eu dual f minim s here noSplit)
  obtain ⟨_,_,F,opt,_⟩ := all_minimizers_price c (dual G)
  have price := tight_at_minimizer c (dual G) opt minim
  exact exclude ⟨⟨G,c,normal,one,f,minim,v,D,distinct,noLoop,s,here,
    residual_of_no_split D one dual f minim s here noSplit,E,F,opt,price,
    two_unit_links D one f s E F opt.1 price⟩⟩

end Multiflow.DoubleClique.Island.NaturalFork

namespace Multiflow.DoubleClique
open Island NaturalFork

/-- Replace the distinct-neighbor splitting premise in the diagonal
spectrum by exclusion of three simultaneous sharp local-link prices. -/
theorem spectrum_of_natural_link_exclusion
    (dual : ∀ k, 3 ≤ k → ∀ H : Network k k, PinnedDuality H)
    (exclude : ∀ k, 3 ≤ k → ¬ Nonempty (LinkObstruction k k))
    (assemble : ∀ k, 3 ≤ k → NaturalArmAssembly k k)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_natural_arm_assembly dual (fun k hk =>
    distinctNaturalForkInput_of_no_link_obstruction (dual k hk) (exclude k hk)) assemble n m hn hm

/-- The same reduced fork assumption yields the two exact fixed-demand
double-triangle denominators together with its fixed-demand lower bound. -/
theorem triangle_of_natural_link_exclusion
    (dual : ∀ k, 3 ≤ k → ∀ H : Network k k, PinnedDuality H)
    (exclude : ∀ k, 3 ≤ k → ¬ Nonempty (LinkObstruction k k))
    (assemble : ∀ k, 3 ≤ k → NaturalArmAssembly k k) (lower : FixedTriangleLower) :
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleBound k} 4 := by
  obtain ⟨half,quarter⟩ := Triangle.doubleTriangle_of_full_spectrum
    (spectrum_of_natural_link_exclusion dual exclude assemble) lower
  exact ⟨fixedTriangle_joint_exact lower half,quarter⟩

end Multiflow.DoubleClique
