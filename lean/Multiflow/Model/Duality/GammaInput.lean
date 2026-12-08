import Multiflow.Model.Duality.GammaDuality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The exact real-capacity Karzanov minimax input

H. Hirai, *Bounded fractionality of the multiflow feasibility problem for
demand graph K3 + K3 and related maximization problems*, JCTB 102 (2012),
Theorem 2.1, equations (2.1) and (2.3). Revised preprint, pp. 4–5:
https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1645revision.pdf

The free packing admits all fifteen unordered pairs. The edge capacities
and path weights are arbitrary nonnegative real numbers. The published
scaled terminal rewards are 4 within a triple and 2 across triples.
`KarzanovMinMax` is a proposition handed to downstream implications.
-/
namespace Multiflow.Gamma

/-- With endpoints oriented within either cross-color route from A to B,
these nine pairs and the six monochromatic commodities exhaust all fifteen
unordered terminal pairs. -/
structure CrossRoute (G : Instance) where
  a : Fin 3
  b : Fin 3
  steps : List (Fin G.nE × Fin G.nV)
  walksTo : G.WalksTo (G.terminal false a) steps (G.terminal true b)
  simple : (G.terminal false a :: steps.map Prod.snd).Nodup

inductive FreeRoute (G : Instance) where
  | same : Route G → FreeRoute G
  | cross : CrossRoute G → FreeRoute G

abbrev FreeStock (G : Instance) := List (FreeRoute G × ℝ)

def FreeRoute.uses {G : Instance} : FreeRoute G → Fin G.nE → Bool
  | .same p,e => p.uses e
  | .cross p,e => (p.steps.map Prod.fst).contains e

def FreeRoute.reward {G : Instance} : FreeRoute G → Nat
  | .same _ => 4
  | .cross _ => 2

noncomputable def freeLoad {G : Instance} (F : FreeStock G) (e : Fin G.nE) : ℝ :=
  (F.map (fun x => if x.1.uses e then x.2 else 0)).sum

noncomputable def objective {G : Instance} (F : FreeStock G) : ℝ :=
  (F.map (fun x => x.2 * (x.1.reward : ℝ))).sum

noncomputable def realMapCost {G : Instance} (c : Fin G.nE → ℝ) (f : Fin G.nV → Label) : ℝ :=
  ∑ e, c e * edgePrice f e

def FreeValid {G : Instance} (c : Fin G.nE → ℝ) (F : FreeStock G) : Prop :=
  (∀ entry ∈ F, 0 ≤ entry.2) ∧ ∀ e, freeLoad F e ≤ c e

private theorem reward_bound {G : Instance} {f : Fin G.nV → Label} (pin : NaturalPins G f)
    (r : FreeRoute G) : (r.reward : ℝ) ≤ ∑ e, if r.uses e then edgePrice f e else 0 := by
  cases r with
  | same p => exact routeLength_ge_four pin p
  | cross p =>
    have seg := walk_bound f p.steps p.walksTo
    rw [pin,pin] at seg
    have tab : ∀ a b : Fin 3, dist (naturalLabel false a) (naturalLabel true b) = 2 := by decide
    rw [tab] at seg
    let edges := p.steps.map Prod.fst
    have used : Finset.univ.filter (fun e => (FreeRoute.cross p).uses e = true) = edges.toFinset := by
      ext e; simp [FreeRoute.uses,edges,List.contains_iff_mem]
    rw [← Finset.sum_filter,used,List.sum_toFinset _ (edges_nodup _ p.walksTo p.simple)]
    simpa [FreeRoute.reward,edges,List.map_map,Function.comp_def] using seg

/-- Weak duality is proved on all fifteen free commodities. -/
theorem free_weak_duality {G : Instance} {c : Fin G.nE → ℝ} {F : FreeStock G}
    (ok : FreeValid c F) {f : Fin G.nV → Label} (pin : NaturalPins G f) :
    objective F ≤ realMapCost c f := by
  have pay (B : FreeStock G) (nn : ∀ x ∈ B, 0 ≤ x.2) :
      objective B ≤ ∑ e, freeLoad B e * edgePrice f e := by
    induction B with
    | nil => simp [objective,freeLoad]
    | cons x rest ih =>
      have tail := ih (fun y hy => nn y (List.mem_cons_of_mem _ hy))
      have hp := mul_le_mul_of_nonneg_left (reward_bound pin x.1) (nn x (by simp))
      rw [Finset.mul_sum] at hp
      have ex : ∑ e, (if x.1.uses e then x.2 else 0) * edgePrice f e =
          ∑ e, x.2 * (if x.1.uses e then edgePrice f e else 0) := by
        apply Finset.sum_congr rfl
        intro e _; split <;> simp
      simpa only [objective,freeLoad,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ex]
        using add_le_add hp tail
  exact (pay F ok.1).trans (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (ok.2 e) (Nat.cast_nonneg _)))

/-- Karzanov's real-capacity minimax theorem in its attained-certificate
form, restricted to the six-terminal K₃,₃ metric. It makes no Euler or
integrality assertion. No instance or axiom is registered for this Prop. -/
def KarzanovMinMax : Prop :=
  ∀ (G : Instance) (c : Fin G.nE → ℝ), (∀ e, 0 ≤ c e) →
    ∃ F : FreeStock G, ∃ f : Fin G.nV → Label,
      FreeValid c F ∧ NaturalPins G f ∧ objective F = realMapCost c f

/-- The real objective can attain a specified lower bound exactly when
every pinned Γ map costs at least that bound. -/
theorem threshold_iff (mm : KarzanovMinMax) (G : Instance) (c : Fin G.nE → ℝ)
    (nn : ∀ e, 0 ≤ c e) (b : ℝ) :
    (∃ F : FreeStock G, FreeValid c F ∧ b ≤ objective F) ↔
      ∀ f : Fin G.nV → Label, NaturalPins G f → b ≤ realMapCost c f := by
  constructor
  · rintro ⟨F,ok,h⟩ f pin
    exact h.trans (free_weak_duality ok pin)
  · intro lower
    obtain ⟨F,f,ok,pin,eq⟩ := mm G c nn
    exact ⟨F,ok,eq.symm ▸ lower f pin⟩

/-- Complementary to the threshold characterization, failure has a single
actual minimizing pinned potential as a strict witness. -/
theorem failure_witness (mm : KarzanovMinMax) (G : Instance) (c : Fin G.nE → ℝ)
    (nn : ∀ e, 0 ≤ c e) (b : ℝ) (fail : ¬ ∃ F : FreeStock G, FreeValid c F ∧ b ≤ objective F) :
    ∃ f : Fin G.nV → Label, NaturalPins G f ∧ realMapCost c f < b ∧
      ∀ g, NaturalPins G g → realMapCost c f ≤ realMapCost c g := by
  obtain ⟨F,f,ok,pin,eq⟩ := mm G c nn
  refine ⟨f,pin,lt_of_not_ge (fun h => fail ⟨F,ok,eq.symm ▸ h⟩),?_⟩
  intro g gp
  exact eq ▸ free_weak_duality ok gp

/-- If every free packing attaining the target fills a positive edge, some
tight pinned Γ map prices that edge positively. This proof uses the minimum
of the finitely many positive slack/price ratios to choose an actual shave. -/
theorem tight_map_pricing_full_edge (mm : KarzanovMinMax) (G : Instance) (c : Fin G.nE → ℝ)
    (nn : ∀ e, 0 ≤ c e) (target : ℝ) (e : Fin G.nE) (positive : 0 < c e)
    (attained : ∃ F : FreeStock G, FreeValid c F ∧ target ≤ objective F)
    (full : ∀ F : FreeStock G, FreeValid c F → target ≤ objective F → freeLoad F e = c e) :
    ∃ f : Fin G.nV → Label, NaturalPins G f ∧ target = realMapCost c f ∧ 0 < edgePrice f e := by
  classical
  by_contra no
  have lower := (threshold_iff mm G c nn target).mp attained
  let A := Finset.univ.filter (fun f : Fin G.nV → Label => NaturalPins G f ∧ 0 < edgePrice f e)
  let ratio (f : Fin G.nV → Label) := (realMapCost c f - target) / edgePrice f e
  have positiveRatio (f) (h : f ∈ A) : 0 < ratio f := by
    obtain ⟨pin,price⟩ := (Finset.mem_filter.mp h).2
    have neq : target ≠ realMapCost c f := fun eq => no ⟨f,pin,eq,price⟩
    exact div_pos (sub_pos.mpr (lt_of_le_of_ne (lower f pin) neq)) price
  let S := insert (c e) (A.image ratio)
  have ne : S.Nonempty := Finset.insert_nonempty _ _
  let δ := S.min' ne
  have hp : 0 < δ := by
    have := S.min'_mem ne
    rcases Finset.mem_insert.mp this with eq | hr
    · change 0 < S.min' ne; rw [eq]; exact positive
    · obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hr
      change 0 < S.min' ne
      rw [← eq]
      exact positiveRatio f hf
  have hcap : δ ≤ c e := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  let shaved := Function.update c e (c e - δ)
  have sc (j) : 0 ≤ shaved j := by
    by_cases eq : j=e
    · subst j; simpa [shaved] using sub_nonneg.mpr hcap
    · simpa [shaved,eq] using nn j
  have cost (f : Fin G.nV → Label) : realMapCost shaved f = realMapCost c f - δ * edgePrice f e := by
    have term j : shaved j * edgePrice f j = c j * edgePrice f j - (if j=e then δ * edgePrice f e else 0) := by
      by_cases eq : j=e
      · subst j; simp [shaved,sub_mul]
      · simp [shaved,eq]
    simp only [realMapCost,term,Finset.sum_sub_distrib]
    simp
  have enough (f : Fin G.nV → Label) (pin : NaturalPins G f) : target ≤ realMapCost shaved f := by
    rw [cost]
    by_cases p : 0 < edgePrice f e
    · have hf : f ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pin,p⟩
      have hratio : δ ≤ ratio f := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f,hf,rfl⟩))
      have mul := (le_div_iff₀ p).mp hratio
      linarith only [mul]
    · have z : edgePrice f e = 0 := le_antisymm (le_of_not_gt p) (Nat.cast_nonneg _)
      simpa [z] using lower f pin
  obtain ⟨F,ok,att⟩ := (threshold_iff mm G shaved sc target).mpr enough
  have back (j) : shaved j ≤ c j := by
    by_cases eq : j=e
    · subst j; simpa [shaved] using sub_le_self (c e) hp.le
    · simp [shaved,eq]
  have saturated := full F ⟨ok.1,fun j => (ok.2 j).trans (back j)⟩ att
  have strict := ok.2 e
  simp only [shaved,Function.update_self,saturated] at strict
  linarith

end Multiflow.Gamma
