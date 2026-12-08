import Multiflow.Model.Duality.DoubleCliqueRealStockMaximum
import Multiflow.Model.Duality.FiniteOptimalMultipliers
import Batteries.Tactic.OpenPrivate

/-! Finite path-packing linear programming duality on the original
network. The dual lengths may be arbitrary nonnegative reals. -/
namespace Multiflow.DoubleClique
noncomputable section
open Finset Multiflow.LinearProgramming
open private sees_edge from Multiflow.Model.Duality.DoubleCliqueRealStockMaximum
variable {n m : ℕ} {G : Network n m}

private theorem reward_le_two (p : Route G) : (dist p.src p.dst : ℝ) ≤ 2 := by
  cases a : p.src <;> cases b : p.dst <;> simp [dist] <;> split <;> norm_num

private theorem sum_on_used (l : Fin G.nE → ℝ) (pos : ∀ e, 0≤l e) (p : Route G)
    (e : Fin G.nE) (used : p.uses e=true) : l e ≤ pathLength l p := by
  simpa only [used,if_true,pathLength] using single_le_sum (s:=univ)
    (f:=fun i => if p.uses i then l i else 0) (fun i _ => by dsimp only; split <;> first | apply pos | exact le_rfl) (mem_univ e)

private theorem clipped {l : Fin G.nE → ℝ} (adm : Admissible G l) :
    Admissible G (fun e => min (l e) 2) := by
  have pos (e) : 0 ≤ min (l e) 2 := le_min (adm.1 _) (by norm_num)
  refine ⟨pos,fun p => ?_⟩
  by_cases over : ∃ e, p.uses e=true ∧ 2≤l e
  · obtain ⟨e,used,large⟩ := over
    exact (reward_le_two p).trans (by simpa only [min_eq_right large] using sum_on_used _ pos p e used)
  · have eq : pathLength (fun e => min (l e) 2) p = pathLength l p := by
      apply sum_congr rfl
      intro e _
      by_cases used : p.uses e=true
      · have bound : l e≤2 := le_of_not_ge fun h => over ⟨e,used,h⟩
        simp [used,min_eq_left bound]
      · simp [used]
    rw [eq]
    exact adm.2 p

/-- At every nonnegative real edge-capacity vector there is a feasible
physical stock attaining the cost of an admissible edge length. Every
chosen length is at most the maximum terminal reward, two. -/
theorem path_linear_duality (C : Fin G.nE → ℝ) (nonneg : ∀ e, 0≤C e) :
    ∃ (F : Stock G) (l : Fin G.nE → ℝ), (∀ z∈F, 0≤z.2) ∧ (∀ e, load F e≤C e) ∧
      Admissible G l ∧ (∀ e, l e≤2) ∧ value F=∑ e, l e*C e := by
  classical
  letI : Fintype (Route G) := Fintype.ofFinite _
  let I := Fin G.nE ⊕ Route G
  let A : I → Fin G.nE → ℝ := Sum.elim (fun i e => if i=e then 1 else 0)
    (fun p e => if p.uses e then 1 else 0)
  let b : I → ℝ := Sum.elim (fun _ => 0) (fun p => (dist p.src p.dst : ℝ))
  have edge (i) (z : Fin G.nE → ℝ) : dot (A (.inl i)) z=z i := by simp [dot,A,ite_mul]
  have path (p) (z : Fin G.nE → ℝ) : dot (A (.inr p)) z=pathLength z p := by simp [dot,A,pathLength,ite_mul]
  have legal (z : Fin G.nE → ℝ) : (∀ i, b i≤dot (A i) z) ↔ Admissible G z := by
    constructor
    · intro h; exact ⟨fun e => (h (.inl e)).trans_eq (edge e z),fun p => (h (.inr p)).trans_eq (path p z)⟩
    · intro h i; cases i with
      | inl e => exact (h.1 e).trans_eq (edge e z).symm
      | inr p => exact (h.2 p).trans_eq (path p z).symm
  have cont (k : Fin G.nE → ℝ) : Continuous (dot k) :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
  let box : Set (Fin G.nE → ℝ) := Set.Icc 0 (fun _ => 2)
  let good : Set (Fin G.nE → ℝ) := ⋂ i : I, {z | b i≤dot (A i) z}
  have closed : IsClosed good := isClosed_iInter fun i => isClosed_le continuous_const (cont (A i))
  have compact : IsCompact (box ∩ good) := isCompact_Icc.inter_right closed
  have two : (fun _ => 2 : Fin G.nE → ℝ) ∈ box ∩ good := by
    refine ⟨⟨fun _ => by norm_num,le_rfl⟩,Set.mem_iInter.mpr ((legal _).mpr ⟨fun _ => by norm_num,fun p => ?_⟩)⟩
    obtain ⟨e,hit⟩ := sees_edge p
    exact (reward_le_two p).trans (sum_on_used (fun _ => 2) (fun _ => by norm_num) p e hit)
  obtain ⟨l,⟨inBox,inGood⟩,best⟩ := compact.exists_isMinOn ⟨_,two⟩ (cont C).continuousOn
  have feas : ∀ i, b i≤dot (A i) l := Set.mem_iInter.mp inGood
  have strict : ∃ z, ∀ i : I, b i < dot (A i) z := by
    refine ⟨fun _ => 3,?_⟩
    intro i
    cases i with
    | inl e => rw [edge]; norm_num [b]
    | inr p =>
      obtain ⟨e,hit⟩ := sees_edge p
      rw [path]
      exact (lt_of_le_of_lt (reward_le_two _) (by norm_num : (2:ℝ)<3)).trans_le (sum_on_used (fun _ => 3) (fun _ => by norm_num) p e hit)
  have minimal (z) (hz : ∀ i, b i≤dot (A i) z) : dot C l ≤ dot C z := by
    let y (e : Fin G.nE) := min (z e) 2
    have adm := clipped ((legal _).mp hz)
    have ok : y∈box ∩ good := ⟨⟨adm.1,fun e => min_le_right _ _⟩,Set.mem_iInter.mpr ((legal _).mpr adm)⟩
    exact (best ok).trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (nonneg e))
  obtain ⟨μ,nn,support,columns⟩ := optimal_multipliers A b C l feas strict minimal
  let F : Stock G := univ.toList.map (fun p => (p,μ (.inr p)))
  have cap (e) : μ (.inl e)+load F e=C e := by
    have eq := columns e
    rw [Fintype.sum_sum_type] at eq
    simpa [A,F,load,List.map_map,Function.comp_def,sum_map_toList,mul_ite] using eq
  have sumCost := calc
    ∑ i, μ i*b i = ∑ i, μ i*dot (A i) l := by
      apply sum_congr rfl
      intro i _
      by_cases h : μ i=0
      · simp [h]
      · rw [support i h]
    _ = ∑ e, l e*C e := by
      simp only [dot,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      simp_rw [←mul_assoc,←sum_mul,columns]
      ring
  refine ⟨F,l,fun u hu => ?_,fun e => ?_,(legal _).mp feas,inBox.2,?_⟩
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    exact nn _
  · linarith only [cap e,nn (.inl e)]
  · rw [Fintype.sum_sum_type] at sumCost
    simpa [F,b,value,List.map_map,Function.comp_def,sum_map_toList,mul_comm] using sumCost

end
end Multiflow.DoubleClique
