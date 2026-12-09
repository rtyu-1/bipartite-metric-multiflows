import Multiflow.Model.Duality.GammaInput
import Multiflow.Existence.Splitting.SaturatedTerminals
import Multiflow.Existence.Reassembly.Stems

/-! # Γ feasibility on real-capacity saturated-terminal networks

The six terminal incidence bounds may already be imposed on the network
itself or by adding private stems. They involve the actual capacity of
every incident edge. Supplied pair quotas can be arbitrary nonnegative
real numbers, including zero and half units.
-/

namespace Multiflow.Gamma
open SaturatedTerminals

def FreeRoute.first {G : Instance} : FreeRoute G → Fin G.nV
  | .same p => G.source p.commodity
  | .cross p => G.terminal false p.a

def FreeRoute.last {G : Instance} : FreeRoute G → Fin G.nV
  | .same p => G.target p.commodity
  | .cross p => G.terminal true p.b

private def flags {G : Instance} (v : Fin G.nV) (r : FreeRoute G) : Nat :=
  hit v r.first + hit v r.last

private theorem flags_bound {G : Instance} (v : Fin G.nV) (r : FreeRoute G) :
    flags v r ≤ ∑ e, if r.uses e then incidences G v e else 0 := by
  cases r with
  | same p =>
    change endpoints G v p.commodity ≤ ∑ e, if p.uses e then incidences G v e else 0
    rw [route_charge]; omega
  | cross p =>
    have nonempty : p.steps ≠ [] := by
      intro emp
      have w := p.walksTo
      rw [emp] at w
      exact Bool.false_ne_true (G.terminal_injective w).1
    have used : Finset.univ.filter (fun e => (FreeRoute.cross p).uses e = true) =
        (p.steps.map Prod.fst).toFinset := by ext e; simp [FreeRoute.uses,List.contains_iff_mem]
    rw [← Finset.sum_filter,used,List.sum_toFinset _ (edges_nodup _ p.walksTo p.simple)]
    have h := walk_charge v _ p.walksTo nonempty
    simp only [flags,FreeRoute.first,FreeRoute.last,List.map_map,Function.comp_def]
    omega

noncomputable def degreeFor (G : Instance) (d : Commodity → ℝ) (v : Fin G.nV) : ℝ :=
  (Commodity.all.map (fun k => d k * (endpoints G v k : ℝ))).sum

/-- Saturated physical terminal capacity. A loop contributes twice. -/
def TerminalCaps (G : Instance) (c : Fin G.nE → ℝ) (d : Commodity → ℝ) : Prop :=
  ∀ a : Fin 6, (∑ e, c e * (incidences G (Stems.site G a) e : ℝ)) ≤ degreeFor G d (Stems.site G a)

def PrescribedFeasible (G : Instance) (c : Fin G.nE → ℝ) (d : Commodity → ℝ) : Prop :=
  ∃ F : RealStock G, (∀ x ∈ F, 0 ≤ x.2) ∧ (∀ k, F.amount k = d k) ∧ ∀ e, F.load e ≤ c e

noncomputable def prescribedTarget (d : Commodity → ℝ) := 4 * (Commodity.all.map d).sum

private noncomputable def endpointMass {G : Instance} (F : FreeStock G) (v : Fin G.nV) : ℝ :=
  (F.map (fun x => x.2 * (flags v x.1 : ℝ))).sum

private theorem endpoint_bound {G : Instance} {F : FreeStock G} {c : Fin G.nE → ℝ}
    (valid : FreeValid c F) (v : Fin G.nV) :
    endpointMass F v ≤ ∑ e, c e * (incidences G v e : ℝ) := by
  have pay (B : FreeStock G) (nn : ∀ x ∈ B, 0 ≤ x.2) :
      endpointMass B v ≤ ∑ e, freeLoad B e * (incidences G v e : ℝ) := by
    induction B with
    | nil => simp [endpointMass,freeLoad]
    | cons x rest ih =>
      have tail := ih (fun y hy => nn y (List.mem_cons_of_mem _ hy))
      have rr : (flags v x.1 : ℝ) ≤ ∑ e, if x.1.uses e then (incidences G v e : ℝ) else 0 := by
        exact_mod_cast flags_bound v x.1
      have hp := mul_le_mul_of_nonneg_left rr (nn x (by simp))
      rw [Finset.mul_sum] at hp
      have ex : ∑ e, (if x.1.uses e then x.2 else 0) * (incidences G v e : ℝ) =
          ∑ e, x.2 * (if x.1.uses e then (incidences G v e : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro e _; split <;> simp
      simpa only [endpointMass,freeLoad,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ex]
        using add_le_add hp tail
  exact (pay F valid.1).trans (Finset.sum_le_sum
    (fun e _ => mul_le_mul_of_nonneg_right (valid.2 e) (Nat.cast_nonneg _)))

private theorem sumFlags {G : Instance} (r : FreeRoute G) :
    ∑ a : Fin 6, (flags (Stems.site G a) r : ℝ) = 2 := by
  have one (b : Bool) (i : Fin 3) : ∑ a : Fin 6, (hit (Stems.site G a) (G.terminal b i) : ℝ) = 1 := by
    simp only [← Stems.site_tag G b i,hit,(Stems.site_injective G).eq_iff,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    simp
  cases r with
  | same p => simp only [flags,FreeRoute.first,FreeRoute.last,Instance.source,Instance.target,
                Nat.cast_add,Finset.sum_add_distrib,one]; norm_num
  | cross p => simp only [flags,FreeRoute.first,FreeRoute.last,Nat.cast_add,Finset.sum_add_distrib,one]; norm_num

private theorem total_masses {G : Instance} (F : FreeStock G) :
    ∑ a : Fin 6, endpointMass F (Stems.site G a) = 2 * (F.map Prod.snd).sum := by
  induction F with
  | nil => simp [endpointMass]
  | cons x rest ih =>
    simp only [endpointMass,List.map_cons,List.sum_cons,Finset.sum_add_distrib,← Finset.mul_sum,
      sumFlags] at *
    linarith

private theorem total_degrees (G : Instance) (d : Commodity → ℝ) :
    ∑ a : Fin 6, degreeFor G d (Stems.site G a) = 2 * (Commodity.all.map d).sum := by
  have one (b : Bool) (i : Fin 3) : ∑ a : Fin 6, (hit (Stems.site G a) (G.terminal b i) : ℝ) = 1 := by
    simp only [← Stems.site_tag G b i,hit,(Stems.site_injective G).eq_iff,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    simp
  unfold degreeFor
  generalize Commodity.all = l
  induction l with
  | nil => simp
  | cons k l ih =>
    have head : ∑ a : Fin 6, (endpoints G (Stems.site G a) k : ℝ) = 2 := by
      simp only [endpoints,Nat.cast_add,Finset.sum_add_distrib,Instance.source,Instance.target,one]
      norm_num
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,← Finset.mul_sum,ih,head]
    ring

private noncomputable def crossMass {G : Instance} (F : FreeStock G) : ℝ :=
  (F.map (fun x => match x.1 with | .same _ => 0 | .cross _ => x.2)).sum

private theorem score_split {G : Instance} (F : FreeStock G) :
    objective F + 2 * crossMass F = 4 * (F.map Prod.snd).sum := by
  induction F with
  | nil => simp [objective,crossMass]
  | cons x rest ih =>
    rcases x with ⟨p,w⟩
    cases p <;> simp only [objective,crossMass,List.map_cons,List.sum_cons,FreeRoute.reward,Nat.cast_ofNat] at * <;>
      linarith

/-- The total terminal incidence budget bounds the free objective. -/
theorem objective_le_prescribedTarget {G : Instance} {c : Fin G.nE → ℝ} {d : Commodity → ℝ}
    (caps : TerminalCaps G c d) (F : FreeStock G) (ok : FreeValid c F) :
    objective F ≤ prescribedTarget d := by
  have bound := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => (endpoint_bound ok (Stems.site G a)).trans (caps a))
  rw [total_masses, total_degrees] at bound
  have nn : ∀ x ∈ F, 0 ≤ (match x.1 with | .same _ => (0 : ℝ) | .cross _ => x.2) := by
    intro x hx
    cases h : x.1 <;> simp [h, ok.1 x hx]
  have cross : 0 ≤ crossMass F := (sum_ge_entry F _ nn).1
  unfold prescribedTarget
  linarith only [bound, cross, score_split F]

/-- Discard cross-part paths without changing any retained path or its weight. -/
def samePart {G : Instance} : FreeStock G → RealStock G
  | [] => []
  | (.same p,w) :: rest => (p,w) :: samePart rest
  | (.cross _,_) :: rest => samePart rest

private theorem same_properties {G : Instance} (F : FreeStock G) (nn : ∀ x ∈ F, 0 ≤ x.2)
    (zero : crossMass F = 0) :
    (∀ x ∈ samePart F, 0 ≤ x.2) ∧ (∀ e, RealStock.load (samePart F) e = freeLoad F e) ∧
    ∀ v, degreeFor G (RealStock.amount (samePart F)) v = endpointMass F v := by
  induction F with
  | nil => simp [samePart,degreeFor,endpointMass,freeLoad,RealStock.load,Stock.load,
             RealStock.amount,Stock.amount,Stock.weightWhere,Commodity.all]
  | cons entry rest ih =>
    rcases entry with ⟨p,w⟩
    have nt := fun x hx => nn x (List.mem_cons_of_mem _ hx)
    have np (B : FreeStock G) (nr : ∀ x ∈ B, 0 ≤ x.2) : 0 ≤ crossMass B := by
      apply (sum_ge_entry _ _ ?_).1
      intro x hx; cases h : x.1 <;> simp [h,nr x hx]
    have wpos : 0 ≤ w := nn (p,w) (by simp)
    cases p with
    | same p =>
      have z : crossMass rest = 0 := by simpa [crossMass] using zero
      obtain ⟨n,l,d⟩ := ih nt z
      refine ⟨?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact wpos
        · exact n x h
      · intro e
        simp only [samePart,RealStock.load,Stock.load,Stock.weightWhere,freeLoad,List.map_cons,List.sum_cons,
          FreeRoute.uses] at *
        rw [l]
      · intro v
        change (Commodity.all.map _).sum = _
        rw [endpoint_exchange]
        have dh := d v
        unfold degreeFor at dh
        rw [endpoint_exchange] at dh
        simpa [samePart,endpointMass,flags,FreeRoute.first,FreeRoute.last,endpoints] using
          congrArg (fun t : ℝ => w * (endpoints G v p.commodity : ℝ) + t) dh
    | cross p =>
      have z : w + crossMass rest = 0 := by simpa [crossMass] using zero
      have nrest := np rest nt
      have wz : w = 0 := by linarith only [wpos,nrest,z]
      obtain ⟨n,l,d⟩ := ih nt (by linarith only [wz,z])
      simpa [samePart,freeLoad,endpointMass,wz] using And.intro n (And.intro l d)

theorem degree_injective (G : Instance) (d s : Commodity → ℝ)
    (degs : ∀ a, degreeFor G d (Stems.site G a) = degreeFor G s (Stems.site G a)) : d = s := by
  have pins {b c : Bool} {i j : Fin 3} : G.terminal b i = G.terminal c j ↔ b=c ∧ i=j :=
    ⟨G.terminal_injective,fun ⟨rfl,rfl⟩ => rfl⟩
  funext k
  rcases k with ⟨b,p⟩
  have h₀ := degs (Stems.tag b 0)
  have h₁ := degs (Stems.tag b 1)
  have h₂ := degs (Stems.tag b 2)
  cases b <;> cases p <;> simp [Stems.site_tag,degreeFor,endpoints,hit,Instance.source,Instance.target,
    Pair.left,Pair.right,Commodity.all,pins] at h₀ h₁ h₂ <;> linarith

/-- On an instance satisfying its physical terminal capacity bounds, a free
packing attaining the full prescribed target gives a true six-quota stock. -/
theorem recover_samePart {G : Instance} {c : Fin G.nE → ℝ} {d : Commodity → ℝ}
    (caps : TerminalCaps G c d) (F : FreeStock G) (ok : FreeValid c F)
    (enough : prescribedTarget d ≤ objective F) :
    (∀ x ∈ samePart F, 0 ≤ x.2) ∧ (∀ k, (samePart F).amount k = d k) ∧
      ∀ e, (samePart F).load e = freeLoad F e := by
  have ll (a) := (endpoint_bound ok (Stems.site G a)).trans (caps a)
  have ld := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ll a)
  rw [total_masses, total_degrees] at ld
  have nn : ∀ x ∈ F, 0 ≤ (match x.1 with | .same _ => (0:ℝ) | .cross _ => x.2) := by
    intro x hx; cases h : x.1 <;> simp [h,ok.1 x hx]
  have pos : 0 ≤ crossMass F := (sum_ge_entry F _ nn).1
  have score := score_split F
  unfold prescribedTarget at enough
  have cz : crossMass F = 0 := by linarith
  have total : (F.map Prod.snd).sum = (Commodity.all.map d).sum := by linarith
  obtain ⟨gn,gl,gd⟩ := same_properties F ok.1 cz
  refine ⟨gn,?_,gl⟩
  intro k
  apply congrFun (degree_injective G (RealStock.amount (samePart F)) d ?_) k
  intro a
  rw [gd]
  have nonneg (i) : 0 ≤ degreeFor G d (Stems.site G i) - endpointMass F (Stems.site G i) := sub_nonneg.mpr (ll i)
  have deficit := Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ a)
  rw [Finset.sum_sub_distrib,total_degrees,total_masses,total,sub_self] at deficit
  linarith only [deficit,nonneg a]

theorem recover_prescribed_loads {G : Instance} {c : Fin G.nE → ℝ} {d : Commodity → ℝ}
    (caps : TerminalCaps G c d) (F : FreeStock G) (ok : FreeValid c F)
    (enough : prescribedTarget d ≤ objective F) :
    ∃ P : RealStock G, (∀ x ∈ P, 0 ≤ x.2) ∧ (∀ k, P.amount k = d k) ∧
      ∀ e, P.load e = freeLoad F e :=
  ⟨samePart F, recover_samePart caps F ok enough⟩

theorem recover_prescribed {G : Instance} {c : Fin G.nE → ℝ} {d : Commodity → ℝ}
    (caps : TerminalCaps G c d) (F : FreeStock G) (ok : FreeValid c F)
    (enough : prescribedTarget d ≤ objective F) : PrescribedFeasible G c d := by
  obtain ⟨P,nn,hq,hc⟩ := recover_prescribed_loads caps F ok enough
  exact ⟨P,nn,hq,fun e => (hc e).le.trans (ok.2 e)⟩

private def promote {G : Instance} (F : RealStock G) : FreeStock G :=
  F.map (fun x => (FreeRoute.same x.1,x.2))

private theorem promote_load {G : Instance} (F : RealStock G) (e : Fin G.nE) :
    freeLoad (promote F) e = F.load e := by
  induction F with
  | nil => rfl
  | cons x rest ih =>
    simp only [promote,freeLoad,List.map_cons,List.sum_cons,FreeRoute.uses] at *
    change _ = (if x.1.uses e then x.2 else 0) + RealStock.load rest e
    rw [ih]

private theorem promote_score {G : Instance} (F : RealStock G) :
    objective (promote F) = prescribedTarget (RealStock.amount F) := by
  unfold prescribedTarget
  rw [quota_sum]
  simp [promote,objective,List.map_map,Function.comp_def,FreeRoute.reward,List.sum_map_mul_right,mul_comm]

theorem free_of_prescribed {G : Instance} {c : Fin G.nE → ℝ} {d : Commodity → ℝ}
    (feas : PrescribedFeasible G c d) :
    ∃ F : FreeStock G, FreeValid c F ∧ prescribedTarget d ≤ objective F := by
  obtain ⟨P,nn,q,l⟩ := feas
  refine ⟨promote P,⟨?_,fun e => (promote_load P e).le.trans (l e)⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact nn y hy
  · rw [promote_score,show RealStock.amount P = d from funext q]

/-- A prescribed real stock bounds every pinned map from below, directly by
weak duality for its free packing. This direction requires no min–max input. -/
theorem prescribed_weak_duality {G : Instance} {c : Fin G.nE → ℝ} {d : Commodity → ℝ}
    (h : PrescribedFeasible G c d) {f : Fin G.nV → Label} (pin : NaturalPins G f) :
    prescribedTarget d ≤ realMapCost c f := by
  obtain ⟨F,ok,enough⟩ := free_of_prescribed h
  exact enough.trans (free_weak_duality ok pin)

/-- Exact Γ feasibility for arbitrary real capacities and prescribed quotas
on a network whose six terminal incidence capacities satisfy `TerminalCaps`. -/
theorem prescribed_iff (mm : KarzanovMinMax) (G : Instance) (c : Fin G.nE → ℝ)
    (d : Commodity → ℝ) (nn : ∀ e, 0 ≤ c e) (caps : TerminalCaps G c d) :
    PrescribedFeasible G c d ↔
      ∀ f : Fin G.nV → Label, NaturalPins G f → prescribedTarget d ≤ realMapCost c f := by
  rw [← threshold_iff mm G c nn]
  exact ⟨free_of_prescribed,fun ⟨F,ok,enough⟩ => recover_prescribed caps F ok enough⟩

/-- In the saturated-terminal prescribed problem, universal fullness of a
positive edge forces a tight priced map, using the published free minimax
theorem and no regularity assumption on the starting real stock. -/
theorem full_edge_witness (mm : KarzanovMinMax) {G : Instance} {c : Fin G.nE → ℝ}
    {d : Commodity → ℝ} (nn : ∀ e, 0 ≤ c e) (caps : TerminalCaps G c d)
    (feas : PrescribedFeasible G c d) (e : Fin G.nE) (pos : 0 < c e)
    (full : ∀ F : RealStock G, (∀ x ∈ F, 0 ≤ x.2) → (∀ k, F.amount k = d k) →
      (∀ j, F.load j ≤ c j) → F.load e = c e) :
    ∃ f : Fin G.nV → Label, NaturalPins G f ∧ prescribedTarget d = realMapCost c f ∧
      0 < edgePrice f e := by
  apply tight_map_pricing_full_edge mm G c nn _ e pos (free_of_prescribed feas)
  intro F ok enough
  obtain ⟨P,hn,hq,hl⟩ := recover_prescribed_loads caps F ok enough
  exact (hl e).symm.trans (full P hn hq (fun j => (hl j).le.trans (ok.2 j)))

end Multiflow.Gamma
