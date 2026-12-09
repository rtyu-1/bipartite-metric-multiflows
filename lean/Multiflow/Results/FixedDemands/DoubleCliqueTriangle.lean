import Multiflow.Model.Networks.DoubleCliqueModel
import Multiflow.Results.FixedDemands.DoubleTriangleGrid
import Multiflow.Existence.Reassembly.CrossingBanks

/-! The (3,3) entry of the free metric problem implies the prescribed
double-triangle theorem on the original physical edges. The generic
distance is 2 or 1, while the older Γ development uses 4 or 2. -/
namespace Multiflow.DoubleClique
namespace Triangle

private def label (b : Bool) (i : Fin 3) : Terminal 3 3 :=
  if b then .inr i else .inl i

def network (G : Instance) : Network 3 3 where
  nV := G.nV
  nE := G.nE
  edge := G.edge
  terminal := Sum.elim (G.terminal false) (G.terminal true)
  terminal_injective := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (G.terminal_injective h).2
    · exact False.elim (Bool.false_ne_true (G.terminal_injective h).1)
    · exact False.elim (Bool.false_ne_true (G.terminal_injective h).1.symm)
    · exact congrArg Sum.inr (G.terminal_injective h).2

@[simp] private theorem terminal_label (G : Instance) (b : Bool) (i : Fin 3) :
    (network G).terminal (label b i) = G.terminal b i := by cases b <;> rfl

private theorem walk_iff (G : Instance) (xs : List (Fin G.nE × Fin G.nV)) (u v) :
    (network G).WalksTo u xs v ↔ G.WalksTo u xs v := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => exact and_congr_right (fun _ => ih x.2)

theorem innerEuler_of_joint {G : Instance} (eu : G.JointEuler) :
    InnerEuler (network G) G.capacity := by
  intro v ordinary
  have ht (b : Bool) (i : Fin 3) : G.terminal b i ≠ v := by
    simpa using (ordinary (label b i)).symm
  have zero : G.demandDegree v = 0 := by
    simp [Instance.demandDegree, Commodity.all, Instance.source, Instance.target, ht]
  have hd : degree (network G) G.capacity v = G.supplyDegree v := by
    unfold Instance.supplyDegree
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    rfl
  rw [hd, Nat.even_iff]
  simpa [zero] using eu v

private theorem same_dist (k : Commodity) :
    dist (label k.side k.pair.left) (label k.side k.pair.right) = 2 := by
  rcases k with ⟨b,p⟩
  cases b <;> cases p <;> decide

/-- All internal vertices of a stemmed prescribed route are old vertices,
so it is a proper terminal path in the free metric model. -/
private def asMetric {G : Instance} (p : Multiflow.Route (Stems.attach G)) :
    Route (network (Stems.attach G)) where
  src := label p.commodity.side p.commodity.pair.left
  dst := label p.commodity.side p.commodity.pair.right
  distinct := by
    have h := same_dist p.commodity
    intro eq
    rw [eq] at h
    generalize label p.commodity.side p.commodity.pair.right = t at h
    cases t <;> simp [dist] at h
  steps := p.steps
  walksTo := by
    rw [terminal_label, terminal_label, walk_iff]
    exact p.walksTo
  simple := by rw [terminal_label]; exact p.simple
  interior := by
    intro v hv t
    obtain ⟨q,rfl⟩ := Stems.extend_surjective p
    rw [Stems.extend_interior] at hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    cases t <;> exact Stems.old_ne_fresh _ _

private theorem metric_candidate {G : Instance} (feas : G.FractionallyFeasible) :
    ∃ H : Stock (network (Stems.attach G)),
      Feasible _ (Stems.attach G).capacity H ∧
      Gamma.prescribedTarget (fun j => (G.demand j : ℝ)) = 2 * value H := by
  obtain ⟨P,nn,hq,hc⟩ := Stems.extend_fractional feas
  let lift (Q : RealStock (Stems.attach G)) := Q.map fun a => (asMetric a.1,a.2)
  have loads (Q : RealStock (Stems.attach G)) (e) : load (lift Q) e = Q.load e := by
    induction Q with
    | nil => rfl
    | cons a tail ih =>
      change (if a.1.uses e then a.2 else 0) + load (lift tail) e = _ + _
      rw [ih]
      rfl
  have scores (Q : RealStock (Stems.attach G)) : value (lift Q) = 2 * (Q.map Prod.snd).sum := by
    induction Q with
    | nil => simp [lift,value]
    | cons a tail ih =>
      change (dist (label a.1.commodity.side a.1.commodity.pair.left)
        (label a.1.commodity.side a.1.commodity.pair.right) : ℝ) * a.2 + value (lift tail) = _
      rw [same_dist, ih]
      simp [mul_add]
  refine ⟨lift P, ⟨?_,fun e => (loads P e).le.trans (hc e)⟩,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact nn b hb
  · have h : RealStock.amount P = fun j => (G.demand j : ℝ) := funext hq
    rw [Gamma.prescribedTarget, ← h, Gamma.quota_sum, scores]
    ring

private theorem canonical {G : Instance} (p : Route (network G)) :
    ∃ r : Gamma.FreeRoute G, r.reward = 2 * dist p.src p.dst ∧
      ∀ e, r.uses e = true → p.uses e = true := by
  rcases p with ⟨s,t,ne,xs,walk,nd,interior⟩
  have hw := (walk_iff G xs _ _).mp walk
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      have h : i ≠ j := fun eq => ne (congrArg Sum.inl eq)
      obtain ⟨r,_,keep⟩ := Gamma.routed_walk (h := false) h xs hw
      exact ⟨.same r,by simp [dist,h,Gamma.FreeRoute.reward],
        fun e he => List.contains_iff_mem.mpr (keep e he)⟩
    | inr j => exact ⟨.cross ⟨i,j,xs,hw,nd⟩,rfl,fun _ he => he⟩
  | inr i =>
    cases t with
    | inl j =>
      obtain ⟨rev,back,keep⟩ := Gamma.reverse_walk xs hw
      obtain ⟨ys,hy,simple,sub⟩ := Gamma.erase_walk rev back
      exact ⟨.cross ⟨j,i,ys,hy,simple⟩,rfl,fun e he => List.contains_iff_mem.mpr
        (keep e ((sub.map Prod.fst).subset (List.contains_iff_mem.mp he)))⟩
    | inr j =>
      have h : i ≠ j := fun eq => ne (congrArg Sum.inr eq)
      obtain ⟨r,_,keep⟩ := Gamma.routed_walk (h := true) h xs hw
      exact ⟨.same r,by simp [dist,h,Gamma.FreeRoute.reward],
        fun e he => List.contains_iff_mem.mpr (keep e he)⟩

private theorem canonical_stock {G : Instance} (F : Stock (network G)) {P : ℝ → Prop}
    (nn : ∀ a ∈ F, 0 ≤ a.2) (weights : ∀ a ∈ F, P a.2) :
    ∃ Q : Gamma.FreeStock G, (∀ a ∈ Q, 0 ≤ a.2) ∧
      (∀ e, Gamma.freeLoad Q e ≤ load F e) ∧ Gamma.objective Q = 2 * value F ∧
      ∀ a ∈ Q, P a.2 := by
  induction F with
  | nil => exact ⟨[],by simp,fun e => by rfl,by simp [Gamma.objective,value],by simp⟩
  | cons a tail ih =>
    obtain ⟨r,reward,keep⟩ := canonical a.1
    obtain ⟨Q,qn,ql,qv,qg⟩ := ih (fun b hb => nn b (List.mem_cons_of_mem _ hb))
      (fun b hb => weights b (List.mem_cons_of_mem _ hb))
    have pos := nn a List.mem_cons_self
    refine ⟨(r,a.2)::Q,?_,?_,?_,?_⟩
    · exact List.forall_mem_cons.mpr ⟨pos,qn⟩
    · intro e
      change (if r.uses e then a.2 else 0) + Gamma.freeLoad Q e ≤
        (if a.1.uses e then a.2 else 0) + load tail e
      apply add_le_add _ (ql e)
      by_cases h : r.uses e = true
      · simp [h,keep e h]
      · simp [h]; split <;> simp [pos]
    · change a.2 * (r.reward : ℝ) + Gamma.objective Q =
        2 * ((dist a.1.src a.1.dst : ℝ) * a.2 + value tail)
      rw [reward, Nat.cast_mul, Nat.cast_ofNat, qv]
      ring
    · exact List.forall_mem_cons.mpr ⟨weights a List.mem_cons_self,qg⟩

/-- Convert a free metric stock to the algorithm's fifteen oriented terminal
pairs on the same supply edges. This applies to arbitrary real capacities. -/
theorem real_free_stock {G : Instance} (F : Stock (network G)) (c : Fin G.nE → ℝ)
    (nn : ∀ a ∈ F, 0 ≤ a.2) (cap : ∀ e, load F e ≤ c e) :
    ∃ Q : Gamma.FreeStock G, Gamma.FreeValid c Q ∧ Gamma.objective Q = 2 * value F := by
  obtain ⟨Q,qn,ql,qv,_⟩ := canonical_stock (P := fun _ => True) F nn (fun _ _ => trivial)
  exact ⟨Q,⟨qn,fun e => (ql e).trans (cap e)⟩,qv⟩

/-- The reduction from a metric optimum to the original six quotas preserves
every positive denominator, also when some private stems have capacity zero. -/
theorem fixedGrid_of_metric {G : Instance} {k : ℕ} (feas : G.FractionallyFeasible)
    (bound : GridOpt (network (Stems.attach G)) (Stems.attach G).capacity k) :
    ∃ N : NatStock G, (∀ j, N.amount j = k * G.demand j) ∧
      ∀ e, N.load e ≤ k * G.capacity e := by
  obtain ⟨F,⟨valid,opt⟩,grid⟩ := bound
  obtain ⟨H,ok,hval⟩ := metric_candidate feas
  obtain ⟨Q,nn,loadQ,qv,qg⟩ := canonical_stock
    (P := fun q => ∃ z : ℕ, (k : ℝ) * q = (z : ℝ)) F valid.1 grid
  apply Gamma.fixedGrid_of_stem_target Q ⟨nn,fun e => (loadQ e).trans (valid.2 e)⟩ _ qg
  rw [qv,hval]
  linarith only [opt H ok]

theorem problem51_of_spectrum (half : EulerBound 3 3 2) : DoubleTriangleExistence := by
  intro G eu feas
  exact fixedGrid_of_metric feas (half _ _
    (innerEuler_of_joint ((Stems.jointEuler_iff G).mpr eu)))

theorem quarter_of_spectrum (quarter : GeneralBound 3 3 4) {G : Instance}
    (feas : G.FractionallyFeasible) : ∃ N : NatStock G,
      (∀ j, N.amount j = 4 * G.demand j) ∧ ∀ e, N.load e ≤ 4 * G.capacity e :=
  fixedGrid_of_metric feas (quarter _ _)

/-- The published fixed-demand lower bound and the quarter-grid metric upper
bound give the least denominator for all six fixed quotas. -/
theorem fixed_exact_of_spectrum (lower : FixedTriangleLower) (quarter : GeneralBound 3 3 4) :
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleBound k} 4 :=
  fixedTriangle_exact lower (fun _ feas => quarter_of_spectrum quarter feas)

end Triangle
end Multiflow.DoubleClique
