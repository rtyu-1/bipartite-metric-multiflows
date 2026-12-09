import Multiflow.Existence.Bridges.DoubleCliqueBranchParity
import Multiflow.Center.Matchings.DoubleCliqueCenterTwoLeaves

/-! When the only branching sites have different same-color roots, join
their two single arms through the ordinary graph and rotate all other
terminal arms locally. The rotations use no ordinary capacity. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open CutParity
variable {n m : ℕ} {G : Network n m}

private theorem vertices_ordinary {u v : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV))
    (walk : G.WalksTo u xs v) (interior : ∀ e ∈ xs.map Prod.fst, IsOrdinaryEdge G e) :
    ∀ w ∈ xs.map Prod.snd, Ordinary G w := by
  induction xs generalizing u with
  | nil => simp
  | cons h xs ih =>
    obtain ⟨e,z⟩ := h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | inside
    · have oe := interior e (by simp)
      rcases walk.1 with eq | eq
      · simpa only [eq] using oe.2
      · simpa only [eq] using oe.1
    · exact ih walk.2 (fun j hj => interior j (List.mem_cons_of_mem _ hj)) w inside

private theorem residual_count {A : Type} [Fintype A] [DecidableEq A] (a b : A) (ne : a ≠ b) :
    Fintype.card A = Fintype.card {f : A // f ≠ a ∧ f ≠ b} + 2 := by
  classical
  rw [Fintype.card_subtype]
  have eq : (Finset.univ.filter (fun x : A => x ≠ a ∧ x ≠ b)) = (Finset.univ.erase a).erase b := by
    ext x
    simp [and_comm]
  rw [eq,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  have two : 1 < Fintype.card A := Fintype.one_lt_card_iff.mpr ⟨a,b,ne⟩
  omega

open TerminalArmEdge (Index base root)

/-- The roots at the only two single-arm sites cannot form a strong pair.
Every other arm is physically rotated at its original base vertex. -/
theorem UniqueCenterFailure.two_branch_roots (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (a b : Index B.G)
    (diff : base a ≠ base b) (only : branching B.G = {base a, base b}) :
    dist (root a) (root b) ≠ 2 := by
  classical
  intro strong
  let A := {e : Index B.G // e ≠ a ∧ e ≠ b}
  let edge : A ↪ Fin B.G.nE := ⟨fun z => z.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  let site (z : A) := base z.val
  let label (z : A) := root z.val
  have both (f : Index B.G) : f.val ∈ armsAt B.G (base f) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, root f, TerminalArmEdge.joins f⟩
  have fork (w) (ow : Ordinary B.G w) : (armsAt B.G w).card + (ordinaryEdgesAt B.G w).card = 4 := by
    obtain ⟨D⟩ := B.at_vertex dual (root a) w ow
    exact arm_ordinary_sum D B.one
  have singles (j : Index B.G) (loc : base j ∈ branching B.G) :
      ∀ f : Index B.G, base f = base j → f = j := by
    have three := (Finset.mem_filter.mp loc).2
    have sum := fork _ (TerminalArmEdge.ordinary j)
    have one : (armsAt B.G (base j)).card = 1 := by omega
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
    intro f eq
    have l := both f
    have r := both j
    rw [eq,hz,Finset.mem_singleton] at l
    rw [hz,Finset.mem_singleton] at r
    exact Subtype.ext (l.trans r.symm)
  have au := singles a (by rw [only]; simp)
  have bv := singles b (by rw [only]; simp)
  have noSingle (w : Fin B.G.nV) : ¬ ∃! z : A, site z = w := by
    rintro ⟨z,hw,uniq⟩
    have ow : Ordinary B.G w := hw ▸ TerminalArmEdge.ordinary z.val
    have wa : w ≠ base a := fun e => z.property.1 (au z.val (hw.trans e))
    have wb : w ≠ base b := fun e => z.property.2 (bv z.val (hw.trans e))
    have card : armsAt B.G w = {edge z} := by
      ext e
      rw [Finset.mem_singleton]
      constructor
      · intro h
        obtain ⟨t,join⟩ := (Finset.mem_filter.mp h).2
        let f : Index B.G := ⟨e,w,t,ow,join⟩
        have fx : base f = w := TerminalArmEdge.base_eq f ow join
        let g : A := ⟨f,fun eq => wa (fx.symm.trans (congrArg base eq)),
          fun eq => wb (fx.symm.trans (congrArg base eq))⟩
        exact congrArg edge (uniq g fx)
      · rintro rfl
        exact hw ▸ both z.val
    have sum := fork w ow
    rw [card,Finset.card_singleton] at sum
    have bran : w ∈ branching B.G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    simp [only,wa,wb] at bran
  obtain ⟨σ,same,moves⟩ := ArmCycles.rotate_fibers site noSingle
  have ord (z : A) : Ordinary B.G (site z) := TerminalArmEdge.ordinary z.val
  have joins (z : A) : B.G.Joins (edge z) (site z) (B.G.terminal (label z)) := TerminalArmEdge.joins z.val
  have gain (z : A) : dist (label z) (label (σ z)) = 2 := B.distinct_same_color_arms dual
    (ord z) _ _ (edge.injective.ne (moves z).symm) _ _ (joins z) (by rw [← same z]; exact joins (σ z))
  obtain ⟨xs,walk,within⟩ := B.conn (base a) (base b) (TerminalArmEdge.ordinary a) (TerminalArmEdge.ordinary b)
  have size : terminalCeiling B.G B.c = (Fintype.card A : ℝ) + 2 := by
    rw [B.terminal_count]
    exact_mod_cast residual_count a b (fun eq => diff (congrArg base eq))
  apply B.bad
  apply ArmCycles.routes_with_two_leaves edge site label ord joins σ same gain moves B.one strong
    (TerminalArmEdge.joins a) (TerminalArmEdge.joins b) (TerminalArmEdge.ordinary a) xs walk
    (vertices_ordinary xs walk (fun e he => (within e he).2)) _ size
  intro z
  exact ⟨fun eq => z.property.1 (Subtype.ext eq),fun eq => z.property.2 (Subtype.ext eq)⟩

end
end Multiflow.DoubleClique.Island
