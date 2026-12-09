import Multiflow.Model.Duality.DoubleCliquePrice
import Mathlib.Data.Fintype.List
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-! The real multiflow objective attains a maximum at every nonnegative
real capacity vector. Indexing by simple physical routes gives a compact
feasible set, including networks with no terminal paths. -/
namespace Multiflow.DoubleClique
noncomputable section
open Finset
variable {n m : ℕ} {G : Network n m}

private instance finiteRoutes : Finite (Route G) := by
  let code (p : Route G) : Terminal n m × Terminal n m ×
      {L : List (Fin G.nE × Fin G.nV) // L.Nodup} :=
    (p.src,p.dst,⟨p.steps,List.Nodup.of_map Prod.snd p.simple.tail⟩)
  apply Finite.of_injective code
  intro p q eq
  have a := congrArg Prod.fst eq
  have b := congrArg (fun z => z.2.1) eq
  have c := congrArg (fun z => z.2.2.val) eq
  cases p
  cases q
  simp only [code] at a b c
  cases a; cases b; cases c
  rfl

private theorem sees_edge (p : Route G) : ∃ e, p.uses e=true := by
  cases h : p.steps with
  | nil =>
    have same := p.walksTo
    rw [h] at same
    exact (p.distinct (G.terminal_injective same)).elim
  | cons z rest => exact ⟨z.1,by simp [Route.uses,h]⟩

/-- Real primal attainment for the physical route model, independent of
any duality or geometric representation theorem. -/
theorem real_stock_maximum (C : Fin G.nE → ℝ) (nonneg : ∀ e, 0≤C e) :
    ∃ F : Stock G, (∀ z∈F, 0≤z.2) ∧ (∀ e, load F e≤C e) ∧
    ∀ H : Stock G, (∀ z∈H, 0≤z.2) → (∀ e, load H e≤C e) → value H≤value F := by
  classical
  letI : Fintype (Route G) := Fintype.ofFinite _
  let reward (r : Route G) := (dist r.src r.dst : ℝ)
  let use (e : Fin G.nE) (r : Route G) : ℝ := if r.uses e then 1 else 0
  let eval (k z : Route G → ℝ) := ∑ r, k r*z r
  let bound := ∑ e, C e
  let box : Set (Route G → ℝ) := Set.Icc 0 (fun _ => bound)
  let caps : Set (Route G → ℝ) := ⋂ e, {z | eval (use e) z ≤ C e}
  have continuousEval (k) : Continuous (eval k) :=
    continuous_finset_sum _ fun r _ => continuous_const.mul (continuous_apply r)
  have closed : IsClosed caps := isClosed_iInter fun e => isClosed_le (continuousEval _) continuous_const
  have zero : (0 : Route G → ℝ) ∈ box ∩ caps := by
    refine ⟨⟨le_refl _,fun _ => sum_nonneg fun e _ => nonneg e⟩,?_⟩
    simpa [caps,eval] using nonneg
  have compact : IsCompact (box ∩ caps) := isCompact_Icc.inter_right closed
  obtain ⟨z,⟨inBox,inCaps⟩,best⟩ := compact.exists_isMaxOn ⟨_,zero⟩ (continuousEval reward).continuousOn
  let F : Stock G := univ.toList.map (fun r => (r,z r))
  have invoice (k : Route G → ℝ) : (F.map (fun u => k u.1*u.2)).sum=eval k z := by
    simp [F,eval,List.map_map,Function.comp_def,sum_map_toList]
  have cost (k : Route G → ℝ) (H : Stock G) :
      (H.map (fun u => k u.1*u.2)).sum=eval k (fun r => (H.map fun u => if u.1=r then u.2 else 0).sum) := by
    induction H with
    | nil => simp [eval]
    | cons u H ih =>
      simp only [List.map_cons,List.sum_cons,ih,eval,mul_add,sum_add_distrib,mul_ite,mul_zero]
      simp
  have edge (H : Stock G) (e : Fin G.nE) : (H.map (fun u => use e u.1*u.2)).sum=load H e := by
    simp [use,load,ite_mul]
  have posWeight (r : Route G) : 0 ≤ z r := inBox.1 r
  refine ⟨F,?_,?_,?_⟩
  · intro u hu
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
    exact posWeight r
  · intro e
    rw [←edge,invoice]
    exact Set.mem_iInter.mp inCaps e
  · intro H nn hc
    let weight (r : Route G) := (H.map fun u => if u.1=r then u.2 else 0).sum
    have hw (r) : 0≤weight r := by
      apply List.sum_nonneg
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      split <;> first | exact nn u hu | exact le_rfl
    have ec (e) : eval (use e) weight ≤ C e := (cost _ H).symm.trans_le ((edge H e).trans_le (hc e))
    have boxW : weight ∈ box := by
      refine ⟨hw,?_⟩
      intro r
      obtain ⟨e,he⟩ := sees_edge r
      have les := single_le_sum (f:=fun q => use e q*weight q)
        (fun q _ => mul_nonneg (by unfold use; split <;> norm_num) (hw q)) (mem_univ r)
      have bnd := single_le_sum (f:=C) (fun q _ => nonneg q) (mem_univ e)
      simpa [use,he] using (les.trans ((ec e).trans bnd))
    have win := best (show weight ∈ box ∩ caps from ⟨boxW,Set.mem_iInter.mpr ec⟩)
    exact (cost reward H).trans_le (win.trans_eq (invoice reward).symm)

end
end Multiflow.DoubleClique
