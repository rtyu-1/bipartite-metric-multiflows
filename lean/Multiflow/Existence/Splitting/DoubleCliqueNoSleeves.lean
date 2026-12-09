import Multiflow.Existence.InternalEdges.DoubleCliqueNeutralRounding
import Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
import Multiflow.Complexity.Arithmetic.DoubleCliqueZeroComponents
import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-! Optima of a connected ordinary component with no priced ordinary edge.
A midpoint label permits pooling one color into its owner and all other
roots. At the center, the minimum cost is exactly the terminal ceiling. -/
namespace Multiflow.DoubleClique.NoSleeves

open Island

variable {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)

/-- A component after the direct terminal edges have been separated off.
Terminal loops of positive capacity are counted as direct edges as well. -/
def NoDirect : Prop := ∀ e s t, G.Joins e (G.terminal s) (G.terminal t) → c e = 0

private theorem optimal_at (dual : PinnedDuality G) (f : Pinned G)
    (hf : f ∈ minimizers G c) : ∃ F : Stock G, Optimal G c F ∧ value F = pinnedCost c f := by
  obtain ⟨_,_,F,opt,_⟩ := all_minimizers_price c dual
  exact ⟨F,opt,tight_at_minimizer c dual opt hf⟩

private theorem has_ordinary_step (nd : NoDirect c) {F : Stock G} (valid : Feasible G c F)
    {r : Route G} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w) :
    ∃ e v xs, r.steps = (e,v)::xs ∧ CutParity.Ordinary G v ∧
      G.Joins e (G.terminal r.src) v ∧ G.WalksTo v xs (G.terminal r.dst) := by
  have walk := r.walksTo
  cases h : r.steps with
  | nil =>
    rw [h] at walk
    exact (r.distinct (G.terminal_injective walk)).elim
  | cons z xs =>
    rw [h] at walk
    refine ⟨z.1,z.2,xs,rfl,?_,walk.1,walk.2⟩
    intro t eq
    have used : r.uses z.1 = true := by simp [Route.uses,h]
    have hp := positive_used_capacity valid mem pos used
    exact hp.ne' (nd z.1 r.src t (eq ▸ walk.1))

/-- At a constant ordinary midpoint, the endpoints of every positively
weighted route attain equality in the triangle inequality at this label. -/
theorem positive_midpoint_interval (nd : NoDirect c) (f : Pinned G) (a : Fin n) (b : Fin m)
    (allMid : ∀ v, CutParity.Ordinary G v → f.val v = .midpoint a b)
    {F : Stock G} (valid : Feasible G c F) (tight : value F = pinnedCost c f)
    {r : Route G} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w) :
    siteDist (natural r.src) (.midpoint a b) + siteDist (.midpoint a b) (natural r.dst) =
      siteDist (natural r.src) (natural r.dst) := by
  obtain ⟨e,v,xs,shape,ord,adj,walk⟩ := has_ordinary_step c nd valid mem pos
  have interval := (geodesic_piece_of_positive_route f.val f.property valid tight mem pos
    [(e,v)] [] xs (by simpa using shape) ⟨adj,rfl⟩ rfl walk).2
  simpa [allMid v ord,siteDist] using interval

/-- A constant midpoint forces all red-red positive paths through its red
owner. The pooled two-root optimum therefore lifts with the same objective
on every physical edge, even when the optimum uses cross-color paths. -/
theorem midpoint (two : EulerBound 2 m 1) (even : InnerEuler G c)
    (dual : PinnedDuality G) (nd : NoDirect c) (f : Pinned G) (hf : f ∈ minimizers G c)
    (a : Fin n) (b : Fin m) (allMid : ∀ v, CutParity.Ordinary G v → f.val v = .midpoint a b) :
    GridOpt G c 1 := by
  obtain ⟨F,opt,tight⟩ := optimal_at c dual f hf
  let tag := Pooling.ownerTag (m := m) a
  have different (x : Route G × ℝ) (hx : x ∈ F) (pos : 0 < x.2) : tag x.1.src ≠ tag x.1.dst := by
    rcases x with ⟨r,w⟩
    change tag r.src ≠ tag r.dst
    have interval := positive_midpoint_interval c nd f a b allMid opt.1 tight hx pos
    have ne := r.distinct
    cases hs : r.src with
    | inr i => cases ht : r.dst <;> simp_all [tag,Pooling.ownerTag]
    | inl i =>
      cases ht : r.dst with
      | inr j => simp [tag,Pooling.ownerTag]
      | inl j =>
        have ij : i ≠ j := by rintro rfl; exact ne (hs.trans ht.symm)
        by_cases hi : i = a <;> by_cases hj : j = a <;>
          simp_all [tag,Pooling.ownerTag,natural,siteDist,leftPrice,rightPrice,eq_comm]
  exact Pooling.gridOpt_of_separated_optimum tag (Pooling.owner_metric a) F opt different
    (two (Pooling.network G tag) c (Pooling.innerEuler G tag c even))

private noncomputable def flag (v : Fin G.nV) : ℝ := by
  classical
  exact if ∃ t, v = G.terminal t then 1 else 0

private theorem flag_sum (v : Fin G.nV) :
    (∑ t, if v = G.terminal t then (1:ℝ) else 0) = flag (G := G) v := by
  classical
  by_cases h : ∃ t, v = G.terminal t
  · obtain ⟨t,rfl⟩ := h
    simp [flag,G.terminal_injective.eq_iff]
  · simp [flag,h,show ∀ t, v ≠ G.terminal t from fun t he => h ⟨t,he⟩]

theorem center_cost (nd : NoDirect c) (f : Pinned G)
    (allCenter : ∀ v, CutParity.Ordinary G v → f.val v = .center) :
    pinnedCost c f = terminalCeiling G c := by
  classical
  unfold pinnedCost dualCost terminalCeiling degree
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  let u := (G.edge e).1
  let v := (G.edge e).2
  have term (w : Fin G.nV) :
      (∑ t, if w = G.terminal t then (c e : ℝ) else 0) = (c e : ℝ) * flag (G := G) w := by
    rw [← flag_sum,Finset.mul_sum]
    simp [mul_ite]
  rw [Finset.sum_add_distrib,term,term,← mul_add]
  rw [mul_comm (lengthOf f.val e)]
  change (c e : ℝ) * lengthOf f.val e = (c e : ℝ) * (flag u + flag v)
  by_cases hu : ∃ t, u = G.terminal t <;> by_cases hv : ∃ t, v = G.terminal t
  · obtain ⟨s,hs⟩ := hu
    obtain ⟨t,ht⟩ := hv
    have dead := nd e s t (Or.inl (by rw [← hs,← ht]))
    simp [dead]
  · obtain ⟨s,hs⟩ := hu
    have ov : CutParity.Ordinary G v := fun t h => hv ⟨t,h⟩
    change (c e : ℝ) * ((siteDist (f.val u) (f.val v) : ℝ) / 2) = _
    rw [allCenter v ov,hs,f.property]
    cases s <;> simp [flag,hv,natural,siteDist,leftPrice,rightPrice]
  · obtain ⟨t,ht⟩ := hv
    have ou : CutParity.Ordinary G u := fun s h => hu ⟨s,h⟩
    change (c e : ℝ) * ((siteDist (f.val u) (f.val v) : ℝ) / 2) = _
    rw [allCenter u ou,ht,f.property]
    cases t <;> simp [flag,hu,natural,siteDist,leftPrice,rightPrice]
  · change (c e : ℝ) * ((siteDist (f.val u) (f.val v) : ℝ) / 2) = _
    rw [allCenter u (fun t h => hu ⟨t,h⟩),allCenter v (fun t h => hv ⟨t,h⟩)]
    simp [flag,hu,hv,siteDist]

/-- At an all-center minimizer the exact unresolved input is the
terminal-saturated free-pairing theorem on this network. -/
theorem center (dual : PinnedDuality G) (nd : NoDirect c) (f : Pinned G)
    (hf : f ∈ minimizers G c) (allCenter : ∀ v, CutParity.Ordinary G v → f.val v = .center)
    (round : ∀ F : Stock G, Feasible G c F → SaturatedPairing G c F →
      ∃ H : Stock G, Feasible G c H ∧ SaturatedPairing G c H ∧ OnGrid 2 H) :
    GridOpt G c 2 := by
  obtain ⟨F,opt,tight⟩ := optimal_at c dual f hf
  obtain ⟨H,hv,hs,hg⟩ := round F opt.1 ((ceiling_iff_saturated opt.1).mp
    (tight.trans (center_cost c nd f allCenter)))
  exact ⟨H,⟨hv,fun _ h => (value_le_ceiling h).trans_eq ((ceiling_iff_saturated hv).mpr hs).symm⟩,hg⟩

/-- Connectivity in the positive-capacity ordinary subgraph. -/
def Connected : Prop := ∀ u v, CutParity.Ordinary G u → CutParity.Ordinary G v →
  ∃ steps, G.WalksTo u steps v ∧ ∀ e ∈ steps.map Prod.fst,
    0 < c e ∧ CutParity.Ordinary G (G.edge e).1 ∧ CutParity.Ordinary G (G.edge e).2

def Absent : Prop := ∀ e, 0 < c e → CutParity.Ordinary G (G.edge e).1 →
  CutParity.Ordinary G (G.edge e).2 → cutLength c e = 0

private theorem constant_of_walk (f : Pinned G) (hf : f ∈ minimizers G c)
    (steps : PhysicalSteps G) {u v} (walk : G.WalksTo u steps v)
    (zero : ∀ e ∈ steps.map Prod.fst, cutLength c e = 0) : f.val u = f.val v := by
  induction steps generalizing u with
  | nil => exact congrArg f.val walk
  | cons z xs ih =>
    have eq := (cutLength_zero_iff c z.1).mp (zero _ List.mem_cons_self) f hf
    apply Eq.trans _ (ih walk.2 (fun e he => zero e (List.mem_cons_of_mem _ he)))
    rcases walk.1 with h|h
    · simpa only [h] using eq
    · simpa only [h] using eq.symm

theorem half_of_integral (h : GridOpt G c 1) : GridOpt G c 2 := by
  obtain ⟨F,opt,grid⟩ := h
  refine ⟨F,opt,?_⟩
  intro z hz
  obtain ⟨s,hs⟩ := grid z hz
  simp only [Nat.cast_one,one_mul] at hs
  exact ⟨2*s,by simp [hs]⟩

/-- A connected component without direct terminal edges or priced ordinary
edges needs only the two-root theorem and terminal-saturated half rounding. -/
theorem connected (two : EulerBound 2 m 1) (even : InnerEuler G c) (dual : PinnedDuality G)
    (nd : NoDirect c) (conn : Connected c) (absent : Absent c)
    (core : ∀ f ∈ minimizers G c, ∀ v, CutParity.Ordinary G v → CoreSite (f.val v))
    (round : ∀ F : Stock G, Feasible G c F → SaturatedPairing G c F →
      ∃ H : Stock G, Feasible G c H ∧ SaturatedPairing G c H ∧ OnGrid 2 H) : GridOpt G c 2 := by
  classical
  have pos := (all_minimizers_price c dual).1
  have nonempty : (minimizers G c).Nonempty := by
    apply Finset.card_pos.mp
    unfold cutScale at pos
    omega
  obtain ⟨f,hf⟩ := nonempty
  by_cases hb : ∃ v, CutParity.Ordinary G v
  · obtain ⟨u,ou⟩ := hb
    have eq (v) (ov : CutParity.Ordinary G v) : f.val v = f.val u := by
      obtain ⟨xs,walk,inside⟩ := conn v u ov ou
      exact constant_of_walk c f hf xs walk (fun e he =>
        absent e (inside e he).1 (inside e he).2.1 (inside e he).2.2)
    cases h : f.val u with
    | left a => have h' := core f hf u ou; rw [h] at h'; cases h'
    | right b => have h' := core f hf u ou; rw [h] at h'; cases h'
    | center => exact center c dual nd f hf (fun v ov => (eq v ov).trans h) round
    | midpoint a b =>
      exact half_of_integral c (midpoint c two even dual nd f hf a b (fun v ov => (eq v ov).trans h))
  · exact center c dual nd f hf (fun v ov => (hb ⟨v,ov⟩).elim) round

end Multiflow.DoubleClique.NoSleeves
