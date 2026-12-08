import Multiflow.Existence.InternalEdges.DoubleCliqueDirectTerminalEdges
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare

/-! When all positive-capacity ordinary edges have zero aggregate length,
ordinary sites with different minimizing labels can be solved independently.
The proof partitions physical capacities and pastes pinned potentials on each
part, so disconnected ordinary graphs require no extra connectivity premise. -/
namespace Multiflow.DoubleClique.NoSleeves

open Island CutParity
variable {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)

private def inside (f : Pinned G) (q : Site n m) (v : Fin G.nV) : Prop := Ordinary G v ∧ f.val v = q
private def incident (f : Pinned G) (q : Site n m) (e : Fin G.nE) : Prop :=
  inside f q (G.edge e).1 ∨ inside f q (G.edge e).2

noncomputable def partCapacity (f : Pinned G) (q : Site n m) (e : Fin G.nE) : ℕ := by
  classical
  exact if incident f q e then c e else 0

private noncomputable def labels (f : Pinned G) : Finset (Site n m) := by
  classical
  exact (Finset.univ.filter (Ordinary G)).image f.val

private theorem label_mem (f : Pinned G) (q : Site n m) : q ∈ labels f ↔ ∃ v, inside f q v := by
  classical
  simp [labels,inside]

private theorem terminal_of_notOrd (v : Fin G.nV) (h : ¬ Ordinary G v) : ∃ t, v = G.terminal t := by
  classical
  by_contra no
  exact h (fun t eq => no ⟨t,eq⟩)

private theorem incident_pin (f : Pinned G) (hf : f ∈ minimizers G c) (no : Absent c)
    {q e} (pos : 0 < c e) (touch : incident f q e) :
    (inside f q (G.edge e).1 ∨ ∃ t, (G.edge e).1 = G.terminal t) ∧
    (inside f q (G.edge e).2 ∨ ∃ t, (G.edge e).2 = G.terminal t) := by
  by_cases l : Ordinary G (G.edge e).1 <;> by_cases r : Ordinary G (G.edge e).2
  · have same := (cutLength_zero_iff c e).mp (no e pos l r) f hf
    rcases touch with a|b
    · exact ⟨Or.inl a,Or.inl ⟨r,same.symm.trans a.2⟩⟩
    · exact ⟨Or.inl ⟨l,same.trans b.2⟩,Or.inl b⟩
  · exact ⟨Or.inl (touch.resolve_right (fun h => r h.1)),Or.inr (terminal_of_notOrd _ r)⟩
  · exact ⟨Or.inr (terminal_of_notOrd _ l),Or.inl (touch.resolve_left (fun h => l h.1))⟩
  · exact ⟨Or.inr (terminal_of_notOrd _ l),Or.inr (terminal_of_notOrd _ r)⟩

private theorem incident_unique (f : Pinned G) (hf : f ∈ minimizers G c) (no : Absent c)
    {e q r} (hp : 0 < c e) (hq : incident f q e) (hr : incident f r e) : q = r := by
  have sides := incident_pin c f hf no hp hq
  have same {v : Fin G.nV} (a : inside f q v ∨ ∃ t, v = G.terminal t)
      (b : inside f r v) : q = r := by
    rcases a with a|⟨t,ht⟩
    · exact a.2.symm.trans b.2
    · exact (b.1 t ht).elim
  exact hr.elim (same sides.1) (same sides.2)

private theorem assigned (nd : NoDirect c) {e} (pos : 0 < c e) (f : Pinned G) :
    ∃ q ∈ labels f, incident f q e := by
  by_cases l : Ordinary G (G.edge e).1
  · exact ⟨_,(label_mem f _).mpr ⟨_,l,rfl⟩,Or.inl ⟨l,rfl⟩⟩
  by_cases r : Ordinary G (G.edge e).2
  · exact ⟨_,(label_mem f _).mpr ⟨_,r,rfl⟩,Or.inr ⟨r,rfl⟩⟩
  obtain ⟨s,hs⟩ := terminal_of_notOrd _ l
  obtain ⟨t,ht⟩ := terminal_of_notOrd _ r
  exact (pos.ne' (nd e s t (Or.inl (by rw [← hs,← ht])))).elim

private theorem sum_parts (f : Pinned G) (hf : f ∈ minimizers G c) (no : Absent c)
    (nd : NoDirect c) (e : Fin G.nE) : ∑ q ∈ labels f, partCapacity c f q e = c e := by
  classical
  by_cases pos : 0 < c e
  · obtain ⟨q,hq,inc⟩ := assigned c nd pos f
    rw [Finset.sum_eq_single q]
    · simp [partCapacity,inc]
    · intro r _ ne
      exact if_neg (fun hr => ne (incident_unique c f hf no pos hr inc))
    · exact fun h => (h hq).elim
  · simp [partCapacity,Nat.eq_zero_of_not_pos pos]

private theorem part_euler (f : Pinned G) (hf : f ∈ minimizers G c) (no : Absent c)
    (eu : InnerEuler G c) (q : Site n m) : InnerEuler G (partCapacity c f q) := by
  classical
  intro v ov
  by_cases yes : inside f q v
  · convert eu v ov using 1
    unfold degree
    apply Finset.sum_congr rfl
    intro e _
    by_cases i : incident f q e
    · simp [partCapacity,i]
    · have l : (G.edge e).1 ≠ v := fun eq => i (Or.inl (eq ▸ yes))
      have r : (G.edge e).2 ≠ v := fun eq => i (Or.inr (eq ▸ yes))
      simp [l,r]
  · have zero : degree G (partCapacity c f q) v = 0 := by
      unfold degree
      apply Finset.sum_eq_zero
      intro e _
      by_cases i : incident f q e
      · by_cases p : 0 < c e
        · have sides := incident_pin c f hf no p i
          have away {u : Fin G.nV} (h : inside f q u ∨ ∃ t, u = G.terminal t) : u ≠ v := by
            rintro rfl
            exact h.elim yes (fun ⟨t,eq⟩ => ov t eq)
          simp [away sides.1,away sides.2]
        · simp [partCapacity,Nat.eq_zero_of_not_pos p]
      · simp [partCapacity,i]
    rw [zero]
    exact Even.zero

private noncomputable def paste (f g : Pinned G) (q : Site n m) : Pinned G := by
  classical
  refine ⟨fun v => if inside f q v then g.val v else f.val v,?_⟩
  intro t
  dsimp only
  split <;> first | exact f.property t | exact g.property t

private theorem paste_cost (f : Pinned G) (hf : f ∈ minimizers G c) (no : Absent c)
    (q : Site n m) (g : Pinned G) :
    pinnedCost c (paste f g q) + pinnedCost (partCapacity c f q) f =
      pinnedCost c f + pinnedCost (partCapacity c f q) g := by
  classical
  unfold pinnedCost dualCost
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases inc : incident f q e
  · by_cases p : 0 < c e
    · have side := incident_pin c f hf no p inc
      have eq {v : Fin G.nV} (h : inside f q v ∨ ∃ t, v = G.terminal t) :
          (paste f g q).val v = g.val v := by
        rcases h with h|⟨t,rfl⟩
        · simp [paste,h]
        · rw [(paste f g q).property,g.property]
      simp only [partCapacity,if_pos inc,lengthOf,eq side.1,eq side.2]
      ring
    · simp [partCapacity,Nat.eq_zero_of_not_pos p]
  · have a : ¬ inside f q (G.edge e).1 := fun h => inc (Or.inl h)
    have b : ¬ inside f q (G.edge e).2 := fun h => inc (Or.inr h)
    simp [partCapacity,inc,lengthOf,paste,a,b]

private noncomputable def constantOrdinary (f : Pinned G) (q : Site n m) : Pinned G := by
  classical
  refine ⟨fun v => if Ordinary G v then q else f.val v,?_⟩
  intro t
  have hn : ¬ Ordinary G (G.terminal t) := fun h => h t rfl
  simp [hn,f.property]

private theorem constant_cost (f : Pinned G) (hf : f ∈ minimizers G c) (no : Absent c)
    (q : Site n m) : pinnedCost (partCapacity c f q) (constantOrdinary f q) =
      pinnedCost (partCapacity c f q) f := by
  classical
  unfold pinnedCost dualCost
  apply Finset.sum_congr rfl
  intro e _
  by_cases p : 0 < c e <;> by_cases i : incident f q e
  · have sides := incident_pin c f hf no p i
    have eq {v : Fin G.nV} (h : inside f q v ∨ ∃ t, v = G.terminal t) :
        (constantOrdinary f q).val v = f.val v := by
      rcases h with h|⟨t,rfl⟩
      · simp [constantOrdinary,h.1,h.2]
      · rw [(constantOrdinary f q).property,f.property]
    simp [lengthOf,eq sides.1,eq sides.2]
  · simp [partCapacity,i]
  all_goals simp [partCapacity,Nat.eq_zero_of_not_pos p]

private theorem part_min (f : Pinned G) (hf : f ∈ minimizers G c) (no : Absent c)
    (q : Site n m) : f ∈ minimizers G (partCapacity c f q) := by
  apply (mem_minimizers _ _).mpr
  intro g
  have le := (mem_minimizers c f).mp hf (paste f g q)
  linarith [paste_cost c f hf no q g]

/-- The terminal-saturated free-pairing implication at one capacity vector. -/
def SaturatedHalfAt (d : Fin G.nE → ℕ) : Prop :=
  ∀ F : Stock G, Feasible G d F → SaturatedPairing G d F →
    ∃ H : Stock G, Feasible G d H ∧ SaturatedPairing G d H ∧ OnGrid 2 H

def SaturatedHalf (G : Network n m) : Prop := ∀ (d : Fin G.nE → ℕ), InnerEuler G d → SaturatedHalfAt d

private def MidpointSolvable (G : Network n m) : Prop := ∀ (d : Fin G.nE → ℕ), InnerEuler G d →
  PinnedDuality G → NoDirect d → ∀ f ∈ minimizers G d, ∀ a b,
    (∀ v, Ordinary G v → f.val v = .midpoint a b) → GridOpt G d 1

private theorem piece (solve : MidpointSolvable G) (even : InnerEuler G c) (dual : PinnedDuality G)
    (nd : NoDirect c) (no : Absent c) (f : Pinned G) (hf : f ∈ minimizers G c)
    (core : ∀ v, Ordinary G v → CoreSite (f.val v))
    (round : .center ∈ labels f → SaturatedHalfAt (partCapacity c f .center))
    (q : Site n m) (hq : q ∈ labels f) : GridOpt G (partCapacity c f q) 2 := by
  let d := partCapacity c f q
  let g := constantOrdinary f q
  have eu := part_euler c f hf no even q
  have gd : g ∈ minimizers G d := (mem_minimizers _ _).mpr (fun j =>
    (constant_cost c f hf no q).trans_le ((mem_minimizers _ _).mp (part_min c f hf no q) j))
  have direct : NoDirect d := by
    intro e s t adj
    simp [d,partCapacity,nd e s t adj]
  have eq (v : Fin G.nV) (h : Ordinary G v) : g.val v = q := by simp [g,constantOrdinary,h]
  obtain ⟨v,ov,qv⟩ := (label_mem f q).mp hq
  have hcore := qv ▸ core v ov
  cases hcore with
  | center => exact center d dual direct g gd eq (round hq)
  | midpoint a b => exact half_of_integral d (solve d eu dual direct g gd a b eq)

private theorem join_parts (f : Pinned G) (S : Finset (Site n m))
    (stock : ∀ q ∈ S, ∃ F : Stock G, Feasible G (partCapacity c f q) F ∧
      value F = pinnedCost (partCapacity c f q) f ∧ OnGrid 2 F) :
    ∃ F : Stock G, (∀ z ∈ F, 0 ≤ z.2) ∧
      (∀ e, load F e ≤ ∑ q ∈ S, (partCapacity c f q e : ℝ)) ∧
      value F = ∑ q ∈ S, pinnedCost (partCapacity c f q) f ∧ OnGrid 2 F := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [load],by simp [value],fun _ hz => by simp at hz⟩
  | @insert q S fresh ih =>
    obtain ⟨H,hn,hb,hv,hg⟩ := ih (fun i hi => stock i (Finset.mem_insert_of_mem hi))
    obtain ⟨F,ff,fv,fg⟩ := stock q (Finset.mem_insert_self _ _)
    refine ⟨F++H,fun z hz => (List.mem_append.mp hz).elim (ff.1 z) (hn z),?_,?_,
      fun z hz => (List.mem_append.mp hz).elim (fg z) (hg z)⟩
    · intro e
      simpa [load,fresh] using add_le_add (ff.2 e) (hb e)
    · rw [Finset.sum_insert fresh,← fv,← hv]
      simp [value]

private theorem without_direct (solve : MidpointSolvable G) (even : InnerEuler G c) (dual : PinnedDuality G)
    (nd : NoDirect c) (no : Absent c) (f : Pinned G) (hf : f ∈ minimizers G c)
    (core : ∀ v, Ordinary G v → CoreSite (f.val v))
    (round : .center ∈ labels f → SaturatedHalfAt (partCapacity c f .center)) : GridOpt G c 2 := by
  classical
  obtain ⟨F,nn,cap,val,grid⟩ := join_parts c f (labels f) (fun q hq => by
    obtain ⟨H,opt,grid⟩ := piece c solve even dual nd no f hf core round q hq
    exact ⟨H,opt.1,tight_at_minimizer _ dual opt (part_min c f hf no q),grid⟩)
  have sum (e) : (∑ q ∈ labels f, (partCapacity c f q e : ℝ)) = (c e : ℝ) := by
    exact_mod_cast sum_parts c f hf no nd e
  have fv : value F = pinnedCost c f := by
    rw [val]
    unfold pinnedCost dualCost
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.mul_sum,sum]
  exact ⟨F,⟨⟨nn,fun e => (cap e).trans_eq (sum e)⟩,fun H h =>
    (weakDuality (pinned_admissible f.val f.property) h).trans_eq fv.symm⟩,grid⟩

/-- For a fixed minimizing core potential, only the center-labeled part
ever requires saturated rounding. All midpoint parts use the two-root
theorem, and direct terminal edges are routed integrally. -/
private theorem reduce_center (solve : MidpointSolvable G) (even : InnerEuler G c) (dual : PinnedDuality G)
    (no : Absent c) (f : Pinned G) (hf : f ∈ minimizers G c)
    (core : ∀ v, Ordinary G v → CoreSite (f.val v))
    (round : (∃ v, Ordinary G v ∧ f.val v = .center) →
      SaturatedHalfAt (partCapacity (residual G c) f .center)) : GridOpt G c 2 := by
  apply residual_gridOpt G c dual
  apply without_direct _ solve (fun v ov => by rw [residual_degree G c ov]; exact even v ov)
    dual (residual_noDirect G c) _ f (by simpa only [residual_minimizers] using hf) core
    (fun h => round ((label_mem f .center).mp h))
  · intro e p u v
    have active : 0 < c e := by
      unfold residual at p
      split at p <;> omega
    simpa only [cutLength,residual_minimizers] using no e active u v

theorem of_center_part (two : EulerBound 2 m 1) (even : InnerEuler G c) (dual : PinnedDuality G)
    (no : Absent c) (f : Pinned G) (hf : f ∈ minimizers G c)
    (core : ∀ v, Ordinary G v → CoreSite (f.val v))
    (round : (∃ v, Ordinary G v ∧ f.val v = .center) →
      SaturatedHalfAt (partCapacity (residual G c) f .center)) : GridOpt G c 2 :=
  reduce_center c (fun d => midpoint d two) even dual no f hf core round

/-- Pooling both colors simultaneously requires only the two-by-two
integral theorem for the midpoint parts, regardless of the original sizes. -/
theorem of_center_part_square (square : EulerBound 2 2 1) (even : InnerEuler G c) (dual : PinnedDuality G)
    (no : Absent c) (f : Pinned G) (hf : f ∈ minimizers G c)
    (core : ∀ v, Ordinary G v → CoreSite (f.val v))
    (round : (∃ v, Ordinary G v ∧ f.val v = .center) →
      SaturatedHalfAt (partCapacity (residual G c) f .center)) : GridOpt G c 2 :=
  reduce_center c (midpoint_square square) even dual no f hf core round

theorem centerPart_innerEuler (even : InnerEuler G c) (no : Absent c) (f : Pinned G)
    (hf : f ∈ minimizers G c) : InnerEuler G (partCapacity (residual G c) f .center) := by
  apply part_euler _ f (by simpa only [residual_minimizers] using hf) _
    (fun v ov => by rw [residual_degree G c ov]; exact even v ov)
  intro e p u v
  have hp : 0 < c e := by unfold residual at p; split at p <;> omega
  simpa only [cutLength,residual_minimizers] using no e hp u v

/-- No-sleeve case, including disconnected ordinary cores, terminal loops,
parallel direct edges and isolated vertices. -/
theorem gridOpt (two : EulerBound 2 m 1) (even : InnerEuler G c) (dual : PinnedDuality G)
    (no : Absent c) (core : ∀ f ∈ minimizers G c, ∀ v, Ordinary G v → CoreSite (f.val v))
    (round : SaturatedHalf G) : GridOpt G c 2 := by
  classical
  have pos := (all_minimizers_price c dual).1
  obtain ⟨f,hf⟩ : (minimizers G c).Nonempty := Finset.card_pos.mp (by unfold cutScale at pos; omega)
  apply of_center_part c two even dual no f hf (core f hf)
  intro _
  exact round _ (centerPart_innerEuler c even no f hf)

end Multiflow.DoubleClique.NoSleeves
