import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRestrictionStock

/-! Account for both ends of every visit to a physical island. A boundary
price may depend on the individual edge and on the selected physical copy. -/
namespace Multiflow.DoubleClique.CutParity.Restriction

variable {n m p q : ℕ} {G : Network n m}
variable (U : Finset (Fin G.nV)) (ordinary : ∀ t, G.terminal t ∉ U)
variable (label : Fin G.nE → Bool → Terminal p q)

def boundary (e : Fin G.nE) : Bool := decide (((G.edge e).1 ∈ U) ≠ ((G.edge e).2 ∈ U))

private theorem visit_interior {U : Finset (Fin G.nV)} (v : Visit G U) (z : Fin G.nE × Fin G.nV)
    (hz : z ∈ v.mid) : boundary U z.1 = false := by
  have ends := endpoints_visited v.mid v.walk
    (List.mem_map.mpr ⟨z,hz,rfl⟩ : z.1 ∈ v.mid.map Prod.fst)
  have inside (w) (hw : w ∈ v.a.val :: v.mid.map Prod.snd) : w ∈ U :=
    (List.mem_cons.mp hw).elim (fun h => h ▸ v.a.property) (v.inside w)
  simp [boundary,inside _ ends.1,inside _ ends.2]

private theorem visit_fee (fee : Fin G.nE → ℝ) (support : ∀ e, boundary U e = false → fee e = 0)
    (v : Visit G U) :
    (v.steps.map fun z => fee z.1).sum = fee v.enter + fee v.leave := by
  have zero : (v.mid.map fun z => fee z.1).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact support _ (visit_interior v z hz)
  simp [Visit.steps,zero]

theorem boundary_length (fee : Fin G.nE → ℝ) (support : ∀ e, boundary U e = false → fee e = 0)
    (r : Route G) :
    pathLength fee r = ((routesVisits U ordinary r).map fun v => fee v.enter + fee v.leave).sum := by
  have filtered (xs : Island.PhysicalSteps G) :
      (xs.map fun z => fee z.1).sum =
        ((xs.filter fun z => visible G U z.1).map fun z => fee z.1).sum := by
    induction xs with
    | nil => rfl
    | cons z xs ih =>
      cases h : visible G U z.1
      · have no : ¬((G.edge z.1).1 ∈ U ∨ (G.edge z.1).2 ∈ U) := by simpa [visible] using h
        have bs : boundary U z.1 = false := by simp [boundary,not_or.mp no |>.1,not_or.mp no |>.2]
        simp [h,support _ bs,ih]
      · simp [h,ih]
  rw [pathLength_eq_steps,filtered,← visits_edges U ordinary r]
  induction routesVisits U ordinary r with
  | nil => rfl
  | cons v V ih =>
    simpa [visit_fee U fee support,List.sum_append] using
      congrArg (fun x => fee v.enter + fee v.leave + x) ih

noncomputable def paidLoad (F : Stock G) (which : Route G → Fin G.nE → Bool)
    (fee : Fin G.nE → Bool → ℝ) : ℝ :=
  ∑ e, (fee e false * Island.tagColorLoad F e (fun r => which r e) false +
    fee e true * Island.tagColorLoad F e (fun r => which r e) true)

private theorem paidLoad_cons (z : Route G × ℝ) (F : Stock G) (which : Route G → Fin G.nE → Bool)
    (fee : Fin G.nE → Bool → ℝ) :
    paidLoad (z::F) which fee =
      pathLength (fun e => fee e (which z.1 e)) z.1 * z.2 + paidLoad F which fee := by
  unfold paidLoad pathLength
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have cons (b) : Island.tagColorLoad (z::F) e (fun r => which r e) b =
      (if z.1.uses e = true ∧ which z.1 e = b then 1 else 0) * z.2 +
        Island.tagColorLoad F e (fun r => which r e) b := rfl
  rw [cons,cons]
  cases hu : z.1.uses e <;> cases hc : which z.1 e <;> simp [hu,hc] <;> ring

/-- Paying each visited stub its physical fee suffices to reach the sum of
the fees times the original color-resolved loads. Only positive original
weights have label compatibility obligations. -/
theorem paidLoad_le_reward (F : Stock G) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (which : Route G → Fin G.nE → Bool) (fee : Fin G.nE → Bool → ℝ)
    (support : ∀ e, boundary U e = false → ∀ b, fee e b = 0)
    (tight : ∀ z ∈ F, 0 < z.2 → ∀ v ∈ routesVisits U ordinary z.1,
      fee v.enter (which z.1 v.enter) + fee v.leave (which z.1 v.leave) ≤
        dist (label v.enter (which z.1 v.enter)) (label v.leave (which z.1 v.leave))) :
    paidLoad F which fee ≤ weightedReward F (fun r => visitReward U ordinary label (which r) r) := by
  induction F with
  | nil =>
    have zero (e b) : Island.tagColorLoad ([] : Stock G) e (fun r => which r e) b = 0 := rfl
    simp [paidLoad,zero,weightedReward]
  | cons z F ih =>
    rw [paidLoad_cons]
    have rest := ih (fun a ha => nn a (.tail _ ha)) (fun a ha => tight a (.tail _ ha))
    suffices head : pathLength (fun e => fee e (which z.1 e)) z.1 * z.2 ≤
        (visitReward U ordinary label (which z.1) z.1 : ℝ) * z.2 from add_le_add head rest
    rcases (nn z List.mem_cons_self).eq_or_lt with eq | pos
    · simp [← eq]
    apply mul_le_mul_of_nonneg_right _ pos.le
    rw [boundary_length U ordinary _ (fun e he => support e he _) z.1]
    have pay := tight z List.mem_cons_self pos
    unfold visitReward
    generalize hx : routesVisits U ordinary z.1 = V at pay ⊢
    clear hx
    induction V with
    | nil => simp
    | cons v V ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add]
      exact add_le_add (pay v List.mem_cons_self) (ih (fun w hw => pay w (.tail _ hw)))

theorem boundary_visible {e : Fin G.nE} (yes : boundary U e = true) : visible G U e = true := by
  by_cases a : (G.edge e).1 ∈ U <;> by_cases b : (G.edge e).2 ∈ U <;>
    simp [boundary,visible,a,b] at *

private theorem billing (F : Stock G) (sleeve : Fin G.nE → Bool) (color : Route G → Bool)
    (fee : Fin G.nE → Bool → ℝ) (c : Fin G.nE → ℕ)
    (support : ∀ e, boundary U e = false → ∀ b, fee e b = 0)
    (balanced : ∀ e, visible G U e = true → sleeve e = true → ∀ b,
      2 * Island.tagColorLoad F e color b ≤ (c e : ℝ))
    (sat : ∀ e, boundary U e = true → load F e = (c e : ℝ)) :
    (∑ e, (fee e false + fee e true) * (c e : ℝ)) =
      paidLoad F (assignment sleeve color false) fee + paidLoad F (assignment sleeve color true) fee := by
  unfold paidLoad
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases hc : boundary U e
  · simp [support e hc]
  · have full := sat e hc
    cases hs : sleeve e
    · simp [assignment,hs,const_color_load,full,add_mul]
    · have add := Island.tagColorLoad_add F e color
      have bounds := balanced e (boundary_visible U hc) hs
      have eq (b : Bool) : 2 * Island.tagColorLoad F e color b = (c e : ℝ) := by
        have b₀ := bounds false
        have b₁ := bounds true
        cases b <;> linarith
      simp only [assignment,hs,if_true]
      have same : Island.tagColorLoad F e color true = Island.tagColorLoad F e color false := by
        linarith [eq false,eq true]
      rw [← eq false,same]
      ring

/-- The actual local network attains the complete priced boundary target,
retaining original slack on each unsplit visible physical edge. The visit
inequality involves just the two port labels on each positive original path. -/
theorem reaches_boundary_target (sleeve : Fin G.nE → Bool) (color : Route G → Bool)
    (fee : Fin G.nE → Bool → ℝ) (c : Fin G.nE → ℕ) (F : Stock G) (hf : Feasible G c F)
    (support : ∀ e, boundary U e = false → ∀ b, fee e b = 0)
    (balanced : ∀ e, visible G U e = true → sleeve e = true → ∀ b,
      2 * Island.tagColorLoad F e color b ≤ (c e : ℝ))
    (sat : ∀ e, boundary U e = true → load F e = (c e : ℝ))
    (pay : ∀ d z, z ∈ F → 0 < z.2 → ∀ v ∈ routesVisits U ordinary z.1,
      let w := assignment sleeve color d z.1
      fee v.enter (w v.enter) + fee v.leave (w v.leave) ≤
        dist (label v.enter (w v.enter)) (label v.leave (w v.leave))) :
    ∃ H : Stock (localNetwork G U label), Feasible _ (localCap G c U label) H ∧
      (∀ e, visible G U e = true → sleeve e = false → ∀ b,
        load H (copyEdge (G := G) e b) ≤ load F e) ∧
      (∑ e, (fee e false + fee e true) * (c e : ℝ)) ≤ value H := by
  obtain ⟨H,feas,loads,gain⟩ := feasible_doubled_stock U ordinary label sleeve color c F hf balanced
  refine ⟨H,feas,loads,?_⟩
  rw [billing U F sleeve color fee c support balanced sat]
  have one (d : Bool) := paidLoad_le_reward U ordinary label F hf.1
    (assignment sleeve color d) fee support (pay d)
  exact (add_le_add (one false) (one true)).trans gain

end Multiflow.DoubleClique.CutParity.Restriction
