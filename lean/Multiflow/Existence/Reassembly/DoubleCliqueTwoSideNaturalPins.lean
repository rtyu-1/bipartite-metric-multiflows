import Multiflow.Model.Duality.DoubleCliqueOptimalPrice
import Mathlib.Tactic.FinCases

/-! For a two-terminal bank, the doubled site metric is the sum of two
ordinary complete-bipartite terminal metrics. Each minimizing potential
therefore has two minimizing extensions that map every vertex to a
terminal. These are the zero-extensions in the (2,r)-metric theorem. -/
namespace Multiflow.DoubleClique.Island.TwoSide
noncomputable section
variable {r : ℕ} {G : Network 2 r}

/-- Round toward one of the two poles. A midpoint incident with the
chosen pole moves to that pole; all other midpoints move to their own
terminal in the opposite bank. -/
def rounded (i : Fin 2) : Site 2 r → Terminal 2 r
  | .center => .inl i
  | .left a => .inl a
  | .right b => .inr b
  | .midpoint a b => if a=i then .inl a else .inr b

theorem rounded_natural (i : Fin 2) (t : Terminal 2 r) : rounded i (natural t)=t := by
  cases t <;> rfl

set_option maxHeartbeats 600000 in
theorem distance_split (x y : Site 2 r) :
    dist (rounded 0 x) (rounded 0 y) + dist (rounded 1 x) (rounded 1 y) = siteDist x y := by
  rcases x with _|i|a|⟨i,a⟩ <;> rcases y with _|j|b|⟨j,b⟩ <;>
    (try fin_cases i) <;> (try fin_cases j) <;>
    simp [rounded,siteDist,leftPrice,rightPrice,dist] <;> split_ifs <;> omega

def roundedPin (f : Pinned G) (i : Fin 2) : Pinned G :=
  ⟨fun v => natural (rounded i (f.val v)),fun s => by simp [f.property,rounded_natural]⟩

theorem length_split (f : Pinned G) (e : Fin G.nE) :
    lengthOf (roundedPin f 0).val e + lengthOf (roundedPin f 1).val e = 2 * lengthOf f.val e := by
  unfold lengthOf roundedPin
  simp only [natural_distance,Nat.cast_mul,Nat.cast_ofNat]
  have eq := distance_split (f.val (G.edge e).1) (f.val (G.edge e).2)
  have h : (dist (rounded 0 (f.val (G.edge e).1)) (rounded 0 (f.val (G.edge e).2)) : ℝ) +
      dist (rounded 1 (f.val (G.edge e).1)) (rounded 1 (f.val (G.edge e).2)) =
      siteDist (f.val (G.edge e).1) (f.val (G.edge e).2) := by exact_mod_cast eq
  linarith only [h]

theorem cost_split (c : Fin G.nE → ℕ) (f : Pinned G) :
    pinnedCost c (roundedPin f 0) + pinnedCost c (roundedPin f 1) = 2*pinnedCost c f := by
  unfold pinnedCost dualCost
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [←add_mul,length_split]
  ring

theorem rounded_minimizers (c : Fin G.nE → ℕ) (f : Pinned G) (opt : f ∈ minimizers G c) (i : Fin 2) :
    roundedPin f i ∈ minimizers G c := by
  have low := (mem_minimizers c f).mp opt
  have eq := cost_split c f
  have x := low (roundedPin f 0)
  have y := low (roundedPin f 1)
  apply (mem_minimizers _ _).mpr
  intro g
  have z := low g
  fin_cases i <;> dsimp <;> linarith

/-- The real optimum is attained by a terminal partition for the metric
of K₂,r, whenever the pinned-potential duality holds on this topology. -/
theorem terminal_partition_duality (dual : PinnedDuality G) (c : Fin G.nE → ℕ) :
    ∃ (F : Stock G) (t : Fin G.nV → Terminal 2 r), Optimal G c F ∧
      (∀ b, t (G.terminal b)=b) ∧
      value F = ∑ e, (dist (t (G.edge e).1) (t (G.edge e).2) : ℝ) * c e := by
  obtain ⟨F,f,nn,cap,pay⟩ := dual (fun e => (c e:ℝ)) (fun _ => Nat.cast_nonneg _)
  have feas : Feasible G c F := ⟨nn,cap⟩
  change value F = pinnedCost c f at pay
  have low (g : Pinned G) : value F ≤ pinnedCost c g :=
    weakDuality (pinned_admissible g.val g.property) feas
  have fm : f ∈ minimizers G c := (mem_minimizers _ _).mpr (fun g => pay ▸ low g)
  have eq : pinnedCost c (roundedPin f 0) = pinnedCost c f :=
    ((mem_minimizers _ _).mp (rounded_minimizers c f fm 0) f).antisymm ((mem_minimizers _ _).mp fm _)
  refine ⟨F,(fun v => rounded 0 (f.val v)),⟨feas,fun H ok => ?_⟩,?_,?_⟩
  · exact (weakDuality (pinned_admissible f.val f.property) ok).trans_eq pay.symm
  · intro b
    simp [f.property,rounded_natural]
  · rw [pay,←eq]
    unfold pinnedCost dualCost lengthOf roundedPin
    apply Finset.sum_congr rfl
    intro e _
    rw [natural_distance]
    push_cast
    ring

end
end Multiflow.DoubleClique.Island.TwoSide
