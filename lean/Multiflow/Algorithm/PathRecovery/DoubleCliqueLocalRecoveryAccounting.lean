import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryShares
import Multiflow.Model.Duality.DoubleCliqueRealOptimum
import Multiflow.Existence.InternalEdges.DoubleCliqueForcedShares

/-! Mark edge traversals by the terminal reached through a bank. Continuation
at an actual sleeve preserves its root, so marking commutes with every finite
real branching and with terminal-to-terminal assembly. -/
namespace Multiflow.DoubleClique.RealSewing
variable {n m : ℕ} {G : Network n m} {I J : Type} {A : I → Type} [∀ i, Fintype (A i)]
  (S : System G I A)

theorem expected_by_root (mark : Terminal n m → ℝ) (bill : Sigma A → ℝ) (i : I) :
    expected S (fun z => mark (S.root z.1) * bill z) i = mark (S.root i) * expected S bill i := by
  rw [expected_step,expected_step,Finset.mul_sum]
  apply Fintype.sum_congr
  intro a
  cases h : S.step i a with
  | terminal p eq =>
    simp only [next,h,Option.elim_none,add_zero]
    ring
  | sleeve j p same pos eq =>
    have lower : S.distance j < S.distance i := by omega
    simp only [next,h,Option.elim_some]
    rw [expected_by_root mark bill j,same]
    ring
termination_by S.distance i

variable [Fintype I] [DecidableEq I] [Fintype J] {N : ℕ} (P : Assembly S J N)

/-- The full physical bill on root-facing fragments, marked by the reached
terminal, equals the two marked contributions emitted by every center. -/
theorem Assembly.root_marginals (mark : Terminal n m → ℝ) (bill : Sigma A → ℝ) :
    (∑ j, P.centerWeight j *
      (mark (S.root (P.left j)) * expected S bill (P.left j) +
       mark (S.root (P.right j)) * expected S bill (P.right j))) =
      ∑ i, ∑ a, P.mass i * S.prob i a * (mark (S.root i) * bill ⟨i,a⟩) := by
  have h := real_marginals S _ P.mass P.balance (fun z => mark (S.root z.1) * bill z)
  simp_rw [expected_by_root] at h
  rw [← h]
  unfold entrances
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro j
  simp [add_mul,ite_mul,Finset.sum_add_distrib,mul_add]

noncomputable def edgeBill (e : Fin G.nE) (z : Sigma A) : ℝ :=
  fragmentPrice S (fun f => if f = e then 1 else 0) z

omit [Fintype I] [DecidableEq I] in
theorem expected_edge_nonneg (e : Fin G.nE) (i : I) : 0 ≤ expected S (edgeBill S e) i := by
  unfold expected eval
  apply List.sum_nonneg
  intro w hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
  apply mul_nonneg (toRoot_nonneg S i z hz)
  apply List.sum_nonneg
  intro y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Nat.cast_nonneg _

/-- A sleeve unused by mixed-color journeys is charged by its root color
after arbitrary matching, splitting and loop erasure. The right-hand side
contains only the physical middle records and the single-step fragment
marginals, with each fragment's own root. -/
theorem Assembly.marked_edge_marginals (mark : Terminal n m → Bool) (hN : 0 < N)
    (adm : Admissible G (fun f => (S.length f : ℝ) / N))
    (proper : ∀ z ∈ P.journeys, 0 < z.1 → z.2.Proper)
    (e : Fin G.nE) (pos : 0 < S.length e)
    (noMixed : markedLoad (routeStock P.journeys) e
      (fun s t => if mark s = mark t then 0 else 1) = 0) :
    let flag (s : Terminal n m) : ℝ := if mark s then 1 else 0
    markedLoad (routeStock P.journeys) e (fun s _ => flag s) =
      (∑ j, P.centerWeight j *
        (((P.middle j).price (fun f => if f = e then 1 else 0) : ℝ) * flag (S.root (P.left j)))) +
      ∑ i, ∑ a, P.mass i * S.prob i a * (flag (S.root i) * edgeBill S e ⟨i,a⟩) := by
  classical
  dsimp only
  let l := fun f : Fin G.nE => if f = e then 1 else 0
  let flag (s : Terminal n m) : ℝ := if mark s then 1 else 0
  have nn (j : J) : 0 ≤ P.bankPrice l j := add_nonneg (Nat.cast_nonneg _)
    (add_nonneg (expected_edge_nonneg S e _) (expected_edge_nonneg S e _))
  rw [P.positive_edge_by_endpoints hN adm proper e pos] at noMixed
  have each := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun j _ => mul_nonneg (P.nonneg j) (mul_nonneg (nn j)
      (by split <;> norm_num : 0 ≤ (if mark (S.root (P.left j)) = mark (S.root (P.right j))
        then (0 : ℝ) else 1))))).mp noMixed
  rw [P.positive_edge_by_endpoints hN adm proper e pos,← P.root_marginals S flag (edgeBill S e),
    ← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro j
  change P.centerWeight j * (P.bankPrice l j * flag (S.root (P.left j))) =
    P.centerWeight j * (_ * flag (S.root (P.left j))) + P.centerWeight j * _
  by_cases eq : mark (S.root (P.left j)) = mark (S.root (P.right j))
  · have same : flag (S.root (P.left j)) = flag (S.root (P.right j)) := by simp [flag,eq]
    rw [← same]
    unfold bankPrice edgeBill
    ring
  · have zero := each j (Finset.mem_univ _)
    simp only [if_neg eq,mul_one] at zero
    rcases mul_eq_zero.mp zero with hw|hp
    · simp [hw]
    · have left := expected_edge_nonneg S e (P.left j)
      have right := expected_edge_nonneg S e (P.right j)
      have mid : 0 ≤ ((P.middle j).price l : ℝ) := Nat.cast_nonneg _
      change (P.middle j).price l + (expected S (edgeBill S e) (P.left j) +
        expected S (edgeBill S e) (P.right j)) = (0 : ℝ) at hp
      have r0 : expected S (edgeBill S e) (P.right j) = 0 := by linarith
      have l0 : expected S (edgeBill S e) (P.left j) = 0 := by linarith
      have m0 : ((P.middle j).price l : ℝ) = 0 := by linarith
      change P.centerWeight j * ((((P.middle j).price l : ℝ) +
        (expected S (edgeBill S e) (P.left j) + expected S (edgeBill S e) (P.right j))) * _) = _
      simp [m0,l0,r0,l] at *

end Multiflow.DoubleClique.RealSewing

namespace Multiflow.DoubleClique.RealSewing
open Island
variable {n m : ℕ} {G : Network n m}

private theorem red_tag_eq (F : Stock G) (e : Fin G.nE) :
    tagColorLoad F e (fun r => terminalBlue r.src) false =
      markedLoad F e (fun s _ => if !terminalBlue s then 1 else 0) := by
  change (F.map fun a => (if a.1.uses e = true ∧ terminalBlue a.1.src = false then 1 else 0) * a.2).sum =
    (F.map fun a => if a.1.uses e then a.2 * (if !terminalBlue a.1.src then 1 else 0) else 0).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases h : a.1.uses e <;> cases hb : terminalBlue a.1.src <;> simp [h,hb]

private theorem mixed_free (c : Fin G.nE → ℕ) (dual : PinnedDuality G) {F : Stock G}
    (opt : Optimal G c F) {e : Fin G.nE} (ord : IsOrdinaryEdge G e)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    (pos : 0 < cutLength c e) :
    markedLoad F e (fun s t => if (!terminalBlue s) = (!terminalBlue t) then 0 else 1) = 0 := by
  have full := minimizing_sleeve_full_same_color c dual (fun f => f = e ∧ IsOrdinaryEdge G f)
    (fun f hf _ h => h.1.symm ▸ core f hf) opt ⟨rfl,ord⟩ pos
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨⟨r,w⟩,mem,rfl⟩ := List.mem_map.mp hx
  by_cases used : r.uses e = true
  · by_cases zero : w = 0
    · simp [zero]
    · have d := full.2 r w mem (lt_of_le_of_ne (opt.1.1 _ mem) (Ne.symm zero)) used
      have color : terminalBlue r.src = terminalBlue r.dst := by
        generalize r.src = s at d ⊢
        generalize r.dst = t at d ⊢
        cases s <;> cases t <;> simp_all [dist,terminalBlue]
      simp [used,color]
  · simp [used]

variable {I J : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype J] {S : System G I A} {N : ℕ} (P : Assembly S J N)

/-- The original red coordinate is the sum of physical center and bank
charges. Mixed terminal pairs vanish on a positively priced ordinary sleeve
in the reduced graph, even when the stock contains mixed paths elsewhere. -/
theorem Assembly.red_sleeve (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    (price : S.length = cutLength c) (hN : 0 < N)
    (adm : Admissible G (fun f => (S.length f : ℝ) / N))
    (cap : ∀ f, P.edgeMass f ≤ c f) (full : ∀ f, 0 < S.length f → P.edgeMass f = c f)
    (proper : ∀ z ∈ P.journeys, 0 < z.1 → z.2.Proper)
    (e : Fin G.nE) (ord : IsOrdinaryEdge G e) (pos : 0 < cutLength c e)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2)) :
    let red (s : Terminal n m) : ℝ := if !terminalBlue s then 1 else 0
    tagColorLoad (routeStock P.journeys) e (fun r => terminalBlue r.src) false =
      (∑ j, P.centerWeight j *
        (((P.middle j).price (fun f => if f = e then 1 else 0) : ℝ) * red (S.root (P.left j)))) +
      ∑ i, ∑ a, P.mass i * S.prob i a * (red (S.root i) * edgeBill S e ⟨i,a⟩) := by
  dsimp only
  rw [red_tag_eq]
  exact P.marked_edge_marginals S (fun s => !terminalBlue s) hN adm proper e (price ▸ pos)
    (mixed_free c dual (P.optimal hN c adm cap full).1 ord core pos)

end Multiflow.DoubleClique.RealSewing
