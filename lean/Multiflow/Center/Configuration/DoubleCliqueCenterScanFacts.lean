import Multiflow.Center.Forks.DoubleCliqueCenterProgressLoss
import Multiflow.Existence.Reductions.DoubleCliqueNoSleeveComponents

/-! Input conditions for using the central geometry on a physical component
after three rejected pairings. They follow from the tests and real duality. -/
namespace Multiflow.DoubleClique.Island.CenterProgress.Input

open CutParity NoSleeves
open private constantOrdinary from Multiflow.Existence.Reductions.DoubleCliqueNoSleeveComponents
open private ordinary_neighbor from Multiflow.Center.Forks.DoubleCliqueCenterProgressDegree

variable {n m : ℕ} (B : Input n m)

theorem rejected (dual : ∀ H : Network n m, PinnedDuality H) {v}
    (D : FourFork B.G B.c v) (F : Stock D.network) (feas : Feasible D.network D.capacity F) :
    value F < terminalCeiling B.G B.c := by
  obtain ⟨S,g,nn,cap,tight⟩ := dual D.network (fun i => (D.capacity i : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value S = pinnedCost D.capacity g at tight
  have opt := optimal_of_dual (pinned_admissible g.val g.property) (show Feasible _ _ S from ⟨nn,cap⟩) tight
  exact (opt.2 F feas).trans_lt (B.strict D S opt)

theorem noParallel (dual : ∀ H : Network n m, PinnedDuality H) {v}
    (ord : Ordinary B.G v) (loops : ∀ e, 0 < B.c e → B.G.edge e ≠ (v,v)) :
    ¬ ParallelAt B.G B.c v := by
  intro parallel
  have min : SaturatedCenter.pin B.G ∈ minimizers B.G B.c := by rw [B.uniquePin]; simp
  obtain ⟨D,F,feas,cost⟩ := FourFork.parallel_lossless dual B.normal ord loops parallel _ min
  rw [B.centerCost] at cost
  exact (not_le_of_gt (B.rejected dual D F feas)) cost

theorem other_ordinary (dual : ∀ H : Network n m, PinnedDuality H) {v} (D : FourFork B.G B.c v) :
    ∃ w, Ordinary B.G w ∧ w ≠ v := by
  obtain ⟨i,ord⟩ := ordinary_neighbor B D dual
  exact ⟨_,ord,D.away i⟩

theorem two_ordinary_ports (dual : ∀ H : Network n m, PinnedDuality H) {v} (D : FourFork B.G B.c v)
    (miss : BridgeSearch.scan B.G = none) :
    ∃ i j, i ≠ j ∧ Ordinary B.G (D.neighbor i) ∧ Ordinary B.G (D.neighbor j) := by
  classical
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (B.degree_of_bridge_miss D dual miss).1
  obtain ⟨oa,ta⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨ob,tb⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨i,rfl⟩ := D.cover a (by rw [B.one]; decide) ta
  obtain ⟨j,rfl⟩ := D.cover b (by rw [B.one]; decide) tb
  have ordinary (k : FourPorts) (e : IsOrdinaryEdge B.G (D.arm k)) : Ordinary B.G (D.neighbor k) := by
    rcases D.joined k with eq|eq
    · simpa only [eq] using e.2
    · simpa only [eq] using e.1
  exact ⟨i,j,fun h => ab (congrArg D.arm h),ordinary i oa,ordinary j ob⟩

/-- An ordinary vertex distinguishes a constant natural pin from the unique
center pin. Their cost difference is exactly the terminal's dominance slack. -/
theorem root_balance {v} (ord : Ordinary B.G v) :
    (∀ i, 2 * degree B.G B.c (B.G.terminal (.inl i)) <
      ∑ j, degree B.G B.c (B.G.terminal (.inl j))) ∧
    (∀ i, 2 * degree B.G B.c (B.G.terminal (.inr i)) <
      ∑ j, degree B.G B.c (B.G.terminal (.inr j))) := by
  classical
  have gap (s : Site n m) (ne : s ≠ .center) :
      0 < 2*(pinnedCost B.c (constantOrdinary (SaturatedCenter.pin B.G) s) - terminalCeiling B.G B.c) := by
    have different : constantOrdinary (SaturatedCenter.pin B.G) s ≠ SaturatedCenter.pin B.G := by
      intro same
      have h := congrFun (congrArg Subtype.val same) v
      exact ne (by simpa [constantOrdinary,ord,SaturatedCenter.pin_ordinary ord] using h)
    linarith [B.price_gap _ different]
  constructor
  · intro i
    have h := gap (.left i) (by simp)
    have eq := SaturatedCenter.constant_cost_gap B.noDirect (constantOrdinary (SaturatedCenter.pin B.G) (.left i)) (.left i)
      (fun v hv => by simp [constantOrdinary,hv])
    rw [eq] at h
    simp only at h
    unfold dominance at h
    exact_mod_cast (show 2 * (degree B.G B.c (B.G.terminal (.inl i)) : ℝ) <
      ∑ j, (degree B.G B.c (B.G.terminal (.inl j)) : ℝ) by linarith)
  · intro i
    have h := gap (.right i) (by simp)
    have eq := SaturatedCenter.constant_cost_gap B.noDirect (constantOrdinary (SaturatedCenter.pin B.G) (.right i)) (.right i)
      (fun v hv => by simp [constantOrdinary,hv])
    rw [eq] at h
    simp only at h
    unfold dominance at h
    exact_mod_cast (show 2 * (degree B.G B.c (B.G.terminal (.inr i)) : ℝ) <
      ∑ j, (degree B.G B.c (B.G.terminal (.inr j)) : ℝ) by linarith)

end Multiflow.DoubleClique.Island.CenterProgress.Input
