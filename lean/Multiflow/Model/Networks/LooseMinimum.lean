import Multiflow.Model.Duality.MinimumGammaBlockers
import Multiflow.Model.Networks.MinimumDirect
import Multiflow.Model.Networks.LooseCore
import Multiflow.Model.Networks.PrescribedTight
import Multiflow.Model.Networks.TriangleStarInput

/-! In a minimum counterexample, individual slack witnesses imply uniqueness
of the central tight potential on the entire positive support. Zero-degree
sites can be assigned arbitrary labels without affecting cost. -/
namespace Multiflow.Minimum
open Gamma Components SaturatedTerminals

/-- All positive ordinary-to-ordinary edges can individually be left slack,
with all six original half-quotas met on the *same* stock as that edge's slack. -/
def WhollyLoose (G : Instance) : Prop :=
  ∀ e, 0 < G.capacity e → ¬ Terminal G (G.edge e).1 → ¬ Terminal G (G.edge e).2 →
    ∃ F : RealStock G, (∀ x ∈ F, 0 ≤ x.2) ∧ (∀ k, F.amount k = enlargedQuota G k) ∧
      (∀ j, F.load j ≤ (G.capacity j : ℝ)) ∧ F.load e < (G.capacity e : ℝ)

/-- Include precisely the vertices with positive supply incidence. -/
def Active (G : Instance) (v : Fin G.nV) : Prop :=
  ∃ e, 0 < G.capacity e ∧ 0 < incidences G v e

private theorem eq_along {G : Instance} {f : Fin G.nV → Label} (loose : WhollyLoose G)
    (fp : NaturalPins G f) (tight : natMapCost G f = 2 * Enlarged.sixSum G.demand)
    {e : Fin G.nE} (pos : 0 < G.capacity e) {a b : Fin G.nV} (na : ¬Terminal G a) (nb : ¬Terminal G b)
    (ha : 0 < incidences G a e) (hb : 0 < incidences G b e) : f a = f b := by
  have ends {w : Fin G.nV} (hi : 0 < incidences G w e) : (G.edge e).1 = w ∨ (G.edge e).2 = w := by
    by_contra! h
    simp [incidences,hit,h.1,h.2] at hi
  by_cases same : a=b
  · exact congrArg f same
  have nj (j : (G.edge e).1 = a ∨ (G.edge e).1 = b) : ¬ Terminal G (G.edge e).1 := by
    rcases j with h|h
    · rw [h]; exact na
    · rw [h]; exact nb
  have nl (j : (G.edge e).2 = a ∨ (G.edge e).2 = b) : ¬ Terminal G (G.edge e).2 := by
    rcases j with h|h
    · rw [h]; exact na
    · rw [h]; exact nb
  have ij : ((G.edge e).1=a ∧ (G.edge e).2=b) ∨ ((G.edge e).1=b ∧ (G.edge e).2=a) := by
    rcases ends ha with h|h <;> rcases ends hb with j|j <;> simp_all
  obtain ⟨F,hn,hq,hc,sl⟩ := loose e pos (nj (ij.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)))
    (nl (ij.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)))
  have exactCost : realMapCost (fun j => (G.capacity j : ℝ)) f = prescribedTarget (enlargedQuota G) := by
    rw [← natMapCost_cast,enlargedTarget_cast,tight]
  have full := (Unarmed.prescribed_tight F hn hq hc f fp exactCost).1
  have hnprice : ¬0 < edgePrice f e := fun h => sl.ne (full e h)
  have z : edgePrice f e = 0 := le_antisymm (le_of_not_gt hnprice) (Nat.cast_nonneg _)
  unfold edgePrice at z
  have ze : dist (f (G.edge e).1) (f (G.edge e).2) = 0 := by exact_mod_cast z
  have he := (dist_eq_zero _ _).mp ze
  rcases ij with ⟨h,j⟩|⟨h,j⟩
  · simpa only [h,j] using he
  · simpa only [h,j] using he.symm

private theorem constant_support {G : Instance} (min : Minimal G) (loose : WhollyLoose G)
    {f : Fin G.nV → Label} (pin : NaturalPins G f) (tight : natMapCost G f = 2 * Enlarged.sixSum G.demand)
    {a b : Fin G.nV} (ha : Active G a) (hb : Active G b) (na : ¬Terminal G a) (nb : ¬Terminal G b) :
    f a = f b := by
  obtain ⟨j,pj,aj⟩ := ha
  obtain ⟨i,pi,bi⟩ := hb
  have reach := Components.support_connected min j i pj pi
  revert b
  induction reach with
  | refl =>
    intro b bn bm
    exact eq_along loose pin tight pj na bn aj bm
  | @tail m n prev edge ih =>
    intro b bn bm
    obtain ⟨pm,pn,t,nt,tm,tn⟩ := edge
    exact (ih pm nt tm).trans (eq_along loose pin tight pn nt bn tn bm)

private theorem entry_load {G : Instance} (F : RealStock G) (hn : ∀ x ∈ F,0 ≤ x.2) {p w}
    (hx : (p,w) ∈ F) {e} (hu : p.uses e) : w ≤ F.load e := by
  induction F with
  | nil => simp at hx
  | cons x xs ih =>
    obtain ⟨q,r⟩ := x
    change w ≤ (if q.uses e then r else 0) + RealStock.load xs e
    rcases List.mem_cons.mp hx with eq|later
    · cases eq
      rw [if_pos hu]
      have hh (L : RealStock G) (nn : ∀ x ∈ L,0 ≤ x.2) : 0 ≤ L.load e := by
        induction L with
        | nil => exact le_rfl
        | cons pw l ihn =>
          change 0 ≤ (if pw.1.uses e then pw.2 else 0) + RealStock.load l e
          apply add_nonneg _ (ihn (fun x hm => nn x (List.mem_cons_of_mem _ hm)))
          split <;> first | exact nn _ List.mem_cons_self | exact le_rfl
      exact le_add_of_nonneg_right (hh xs (fun x hm => hn x (List.mem_cons_of_mem _ hm)))
    · apply (ih (fun x hm => hn x (List.mem_cons_of_mem _ hm)) later).trans
      apply le_add_of_nonneg_left
      split <;> first | exact hn _ List.mem_cons_self | exact le_rfl

private theorem route_visits_ordinary {G : Instance} (min : Minimal G) (F : RealStock G)
    (hn : ∀ x ∈ F, 0 ≤ x.2) (hc : ∀ e, F.load e ≤ (G.capacity e : ℝ))
    (p : Route G) (w : ℝ) (mem : (p,w) ∈ F) (hp : 0 < w) :
    ∃ z ∈ G.source p.commodity :: p.steps.map Prod.snd, Active G z ∧ ¬Terminal G z := by
  have hw := p.walksTo
  cases h : p.steps with
  | nil =>
    rw [h] at hw
    change G.source p.commodity = G.target p.commodity at hw
    have hh := (G.terminal_injective hw).2
    have hne (t : Pair) : t.left ≠ t.right := by cases t <;> decide
    exact False.elim (hne _ hh)
  | cons st rest =>
    obtain ⟨e,z⟩ := st
    rw [h] at hw
    have hu : p.uses e := List.contains_iff_mem.mpr (by simp [h])
    have hpos : 0 < G.capacity e := by
      exact_mod_cast hp.trans_le ((entry_load F hn mem hu).trans (hc e))
    have hj : G.Joins e (G.source p.commodity) z := hw.1
    have iz : 0 < incidences G z e := by rcases hj with j|j <;> simp [incidences,hit,j]
    refine ⟨z,by simp,⟨e,hpos,iz⟩,?_⟩
    intro ht
    apply no_direct_terminals min e hpos
    have hs : Terminal G (G.source p.commodity) := ⟨_,_,rfl⟩
    rcases hj with eq|eq <;> simp [eq,hs,ht]

/-- Every positive ordinary site has the center label in an exact pinned map.
Each edge can use its own loose stock; the given minimum supplies the
ordinary support connectivity and forbids terminal-to-terminal edges. -/
theorem loose_central {G : Instance} (min : Minimal G) (positive : ∀ k, 0 < G.demand k)
    (loose : WhollyLoose G) {f : Fin G.nV → Label} (pin : NaturalPins G f)
    (tight : natMapCost G f = 2 * Enlarged.sixSum G.demand)
    (v : Fin G.nV) (nv : ¬Terminal G v) (av : Active G v) : f v = 0 := by
  have feas : Enlarged.FractionallyFeasible G := min.1.2.2.2.1
  obtain ⟨F,hn,hq,hc⟩ := (prescribed_enlarged_iff G).mpr feas
  have exactCost : realMapCost (fun j => (G.capacity j : ℝ)) f = prescribedTarget (enlargedQuota G) := by
    rw [← natMapCost_cast,enlargedTarget_cast,tight]
  have geo := (Unarmed.prescribed_tight F hn hq hc f pin exactCost).2
  apply six_intervals
  intro k
  have mass : 0 < F.amount k := by
    rw [hq]; unfold enlargedQuota; exact div_pos (Nat.cast_pos.mpr (positive _)) (by norm_num)
  obtain ⟨⟨p,w⟩,mem,hk,hp⟩ := positive_entry F k mass
  obtain ⟨z,visited,az,nz⟩ := route_visits_ordinary min F hn hc p w mem hp
  have hi := visit_on_interval pin p visited (geo (p,w) mem hp)
  change p.commodity = k at hk
  simpa only [hk,← constant_support min loose pin tight av az nv nz] using hi

/-- A single noncentral label on a positive ordinary site forces the full
two-unit gap on the original integer graph, without any min–max assumption. -/
theorem loose_gap_on_support {G : Instance} (min : Minimal G) (positive : ∀ k, 0 < G.demand k)
    (loose : WhollyLoose G) {f : Fin G.nV → Label} (pin : NaturalPins G f)
    (v : Fin G.nV) (nv : ¬Terminal G v) (av : Active G v) (nz : f v ≠ 0) :
    2 * Enlarged.sixSum G.demand + 2 ≤ natMapCost G f := by
  have bad := min.1
  have hf := (prescribed_enlarged_iff G).mpr bad.2.2.2.1
  have lower := prescribed_weak_duality hf pin
  rw [enlargedTarget_cast,← natMapCost_cast,Nat.cast_le] at lower
  have neq : natMapCost G f ≠ 2 * Enlarged.sixSum G.demand :=
    fun h => nz (loose_central min positive loose pin h v nv av)
  obtain ⟨m,hm⟩ := natMapCost_even G bad.2.2.1 f pin
  omega


/-- Natural labels on the true terminals and label zero everywhere else. -/
noncomputable def physicalCenter (G : Instance) (v : Fin G.nV) : Label := by
  classical
  exact if h : ∃ a : Bool × Fin 3, G.terminal a.1 a.2 = v then
    naturalLabel h.choose.1 h.choose.2 else 0

theorem physicalCenter_pin (G : Instance) : NaturalPins G (physicalCenter G) := by
  classical
  intro s i
  have hh : ∃ a : Bool × Fin 3, G.terminal a.1 a.2 = G.terminal s i := ⟨(s,i),rfl⟩
  have he := G.terminal_injective hh.choose_spec
  simp only [physicalCenter,dif_pos hh,he.1,he.2]

theorem physicalCenter_ordinary {G : Instance} {v : Fin G.nV} (h : ¬Terminal G v) :
    physicalCenter G v = 0 := by
  have hn : ¬∃ a : Bool × Fin 3, G.terminal a.1 a.2 = v := by
    rintro ⟨⟨b,i⟩,he⟩; exact h ⟨b,i,he⟩
  simp [physicalCenter,hn]

private theorem sum_hit (G : Instance) (v : Fin G.nV) :
    ∑ a : Fin 6, hit (Stems.site G a) v = (if Terminal G v then 1 else 0) := by
  classical
  by_cases ht : Terminal G v
  · obtain ⟨b,i,rfl⟩ := ht
    have ht : Terminal G (G.terminal b i) := ⟨b,i,rfl⟩
    simp only [if_pos ht,← Stems.site_tag G b i,hit,(Stems.site_injective G).eq_iff]
    simp
  · have hn (a : Fin 6) : v ≠ Stems.site G a := by
      obtain ⟨b,i,rfl⟩ := Stems.tag_surj a
      intro h
      exact ht ⟨b,i,(Stems.site_tag G b i).symm.trans h.symm⟩
    simp [hit,hn,ht]

/-- The candidate center has exactly target cost on the real minimum graph;
terminal capacities, positive direct-edge elimination and the handshake
for the six given quotas account for every original edge. -/
theorem physicalCenter_cost {G : Instance} (min : Minimal G) :
    natMapCost G (physicalCenter G) = 2 * Enlarged.sixSum G.demand := by
  classical
  have distance (v : Fin G.nV) (hv : Terminal G v) : dist 0 (physicalCenter G v) = 2 := by
    obtain ⟨b,i,rfl⟩ := hv
    rw [physicalCenter_pin]
    exact (by decide : ∀ b i, dist 0 (naturalLabel b i) = 2) b i
  have line (e : Fin G.nE) : G.capacity e * dist (physicalCenter G (G.edge e).1) (physicalCenter G (G.edge e).2) =
      ∑ a : Fin 6, 2 * (G.capacity e * incidences G (Stems.site G a) e) := by
    rw [← Finset.mul_sum,← Finset.mul_sum]
    simp only [incidences,Finset.sum_add_distrib,sum_hit]
    by_cases h0 : G.capacity e = 0
    · simp [h0]
    have no := no_direct_terminals min e (Nat.pos_of_ne_zero h0)
    by_cases h₁ : Terminal G (G.edge e).1 <;> by_cases h₂ : Terminal G (G.edge e).2
    · exact False.elim (no ⟨h₁,h₂⟩)
    · simp [h₁,h₂,physicalCenter_ordinary h₂,dist_symm (physicalCenter G (G.edge e).1) 0,
        distance _ h₁,Nat.mul_comm]
    · simp [h₁,h₂,physicalCenter_ordinary h₁,distance _ h₂,Nat.mul_comm]
    · simp [h₁,h₂,physicalCenter_ordinary h₁,physicalCenter_ordinary h₂,(dist_eq_zero 0 0).mpr rfl]
  have sat (a : Fin 6) : 2 * G.supplyDegree (Stems.site G a) = G.demandDegree (Stems.site G a) := by
    obtain ⟨b,i,rfl⟩ := Stems.tag_surj a
    rw [Stems.site_tag]
    have hi := min.1.2.1 (G.terminal b i)
    rw [min.1.1.1 b i]
    omega
  unfold natMapCost
  calc
    _ = ∑ e, ∑ a : Fin 6, 2 * (G.capacity e * incidences G (Stems.site G a) e) :=
      Finset.sum_congr rfl (fun e _ => line e)
    _ = ∑ a : Fin 6, 2 * G.supplyDegree (Stems.site G a) := by
      rw [Finset.sum_comm]; simp only [← Finset.mul_sum,supply_charge]
    _ = _ := by simp only [sat,six_degrees,Enlarged.sixSum]

private theorem costs_eq_on_active {G : Instance} {f g : Fin G.nV → Label}
    (equal : ∀ v, Active G v → f v = g v) : natMapCost G f = natMapCost G g := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases hc : G.capacity e = 0
  · simp [hc]
  · have hp := Nat.pos_of_ne_zero hc
    have h₁ := equal (G.edge e).1 ⟨e,hp,by simp [incidences,hit]⟩
    have h₂ := equal (G.edge e).2 ⟨e,hp,by simp [incidences,hit]⟩
    rw [h₁,h₂]

/-- This equivalence states precisely what uniqueness means when any
isolated vertices are still present. -/
theorem loose_tight_iff_center {G : Instance} (min : Minimal G) (positive : ∀ k, 0 < G.demand k)
    (loose : WhollyLoose G) {f : Fin G.nV → Label} (pin : NaturalPins G f) :
    natMapCost G f = 2 * Enlarged.sixSum G.demand ↔
      ∀ v, Active G v → f v = physicalCenter G v := by
  constructor
  · intro tight v av
    by_cases ht : Terminal G v
    · obtain ⟨b,i,rfl⟩ := ht
      exact (pin b i).trans (physicalCenter_pin G b i).symm
    · exact (loose_central min positive loose pin tight v ht av).trans (physicalCenter_ordinary ht).symm
  · intro equal
    exact (costs_eq_on_active equal).trans (physicalCenter_cost min)

theorem loose_tight_iff_center_of_triangle_star {G : Instance} (input : TriangleStar.IntegralPacking)
    (min : Minimal G) (loose : WhollyLoose G) {f : Fin G.nV → Label} (pin : NaturalPins G f) :
    natMapCost G f = 2 * Enlarged.sixSum G.demand ↔
      ∀ v, Active G v → f v = physicalCenter G v := by
  obtain ⟨_,hi,he,hf,hb⟩ := min.1
  exact loose_tight_iff_center min (TriangleStar.positive_of_counterexample input G hi he hf hb) loose pin

end Multiflow.Minimum
