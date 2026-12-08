import Multiflow.Results.Unweighted.DoubleCliqueHiraiPaths
import Multiflow.Model.Duality.DoubleCliqueRealStockMaximum
import Multiflow.Model.Duality.FiniteOptimalMultipliers

/-! Finite-path LP duality with real capacities and arbitrary real rewards.
Paths are simple and may traverse other terminals. -/
namespace Multiflow.MetricThreeSplit
open DoubleClique DoubleClique.HiraiPaths
open Finset Multiflow.LinearProgramming
noncomputable section
variable {n m : ℕ} {G : Network n m}

def reward (μ : Terminal n m → Terminal n m → ℝ) (F : Paths G) :=
  (F.map fun z => μ z.1.src z.1.dst * z.2).sum

def Feasible (C : Fin G.nE → ℝ) (F : Paths G) := (∀ z ∈ F, 0 ≤ z.2) ∧ ∀ e, edgeLoad F e ≤ C e

private instance finitePaths : Finite (Path G) := by
  let code (p : Path G) : Terminal n m × Terminal n m ×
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

private theorem sees_edge (p : Path G) : ∃ e, p.uses e=true := by
  cases h : p.steps with
  | nil =>
    have same := p.walksTo
    rw [h] at same
    exact (p.distinct (G.terminal_injective same)).elim
  | cons z rest => exact ⟨z.1,by simp [Path.uses,h]⟩

def physicalLength (l : Fin G.nE → ℝ) (p : Path G) : ℝ :=
  ∑ e, if p.uses e then l e else 0

def PriceFeasible (μ : Terminal n m → Terminal n m → ℝ) (G : Network n m)
    (l : Fin G.nE → ℝ) : Prop :=
  (∀ e, 0 ≤ l e) ∧ ∀ p : Path G, (μ p.src p.dst : ℝ) ≤ physicalLength l p

private theorem sum_on_used (l : Fin G.nE → ℝ) (pos : ∀ e, 0≤l e) (p : Path G)
    (e : Fin G.nE) (used : p.uses e=true) : l e ≤ physicalLength l p := by
  simpa only [used,if_true,physicalLength] using single_le_sum (s:=univ)
    (f:=fun i => if p.uses i then l i else 0) (fun i _ => by dsimp only; split <;> first | apply pos | exact le_rfl) (mem_univ e)

private theorem clipped (μ : Terminal n m → Terminal n m → ℝ) (M : ℝ) (M0 : 0 ≤ M)
    (bound : ∀ p : Path G, (μ p.src p.dst : ℝ) ≤ M) {l : Fin G.nE → ℝ} (adm : PriceFeasible μ G l) :
    PriceFeasible μ G (fun e => min (l e) M) := by
  have pos (e) : 0 ≤ min (l e) M := le_min (adm.1 _) M0
  refine ⟨pos,fun p => ?_⟩
  by_cases over : ∃ e, p.uses e=true ∧ M≤l e
  · obtain ⟨e,used,large⟩ := over
    exact (bound p).trans (by simpa only [min_eq_right large] using sum_on_used _ pos p e used)
  · have eq : physicalLength (fun e => min (l e) M) p = physicalLength l p := by
      apply sum_congr rfl
      intro e _
      by_cases used : p.uses e=true
      · have bound : l e≤M := le_of_not_ge fun h => over ⟨e,used,h⟩
        simp [used,min_eq_left bound]
      · simp [used]
    rw [eq]
    exact adm.2 p

/-- The primal and dual optima coincide for the given finite reward table.
The returned price for each physical edge lies between zero and M. -/
theorem flow_price (μ : Terminal n m → Terminal n m → ℝ) (M : ℝ) (M0 : 0 ≤ M)
    (bound : ∀ p : Path G, (μ p.src p.dst : ℝ) ≤ M)
    (C : Fin G.nE → ℝ) (nonneg : ∀ e, 0 ≤ C e) :
    ∃ (F : Paths G) (l : Fin G.nE → ℝ), (∀ z ∈ F, 0 ≤ z.2) ∧
      (∀ e, edgeLoad F e ≤ C e) ∧ PriceFeasible μ G l ∧ (∀ e, l e ≤ M) ∧
      reward μ F = (∑ e, l e * C e) ∧
      (∀ z ∈ F, 0 < z.2 → physicalLength l z.1 = (μ z.1.src z.1.dst : ℝ)) ∧
      (∀ e, 0 < l e → edgeLoad F e = C e) := by
  classical
  letI : Fintype (Path G) := Fintype.ofFinite _
  let I := Fin G.nE ⊕ Path G
  let A : I → Fin G.nE → ℝ := Sum.elim (fun i e => if i=e then 1 else 0)
    (fun p e => if p.uses e then 1 else 0)
  let b : I → ℝ := Sum.elim (fun _ => 0) (fun p => (μ p.src p.dst : ℝ))
  have edge (i) (z : Fin G.nE → ℝ) : dot (A (.inl i)) z=z i := by simp [dot,A,ite_mul]
  have path (p) (z : Fin G.nE → ℝ) : dot (A (.inr p)) z=physicalLength z p := by simp [dot,A,physicalLength,ite_mul]
  have legal (z : Fin G.nE → ℝ) : (∀ i, b i≤dot (A i) z) ↔ PriceFeasible μ G z := by
    constructor
    · intro h; exact ⟨fun e => (h (.inl e)).trans_eq (edge e z),fun p => (h (.inr p)).trans_eq (path p z)⟩
    · intro h i; cases i with
      | inl e => exact (h.1 e).trans_eq (edge e z).symm
      | inr p => exact (h.2 p).trans_eq (path p z).symm
  have cont (k : Fin G.nE → ℝ) : Continuous (dot k) :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
  let box : Set (Fin G.nE → ℝ) := Set.Icc 0 (fun _ => M)
  let good : Set (Fin G.nE → ℝ) := ⋂ i : I, {z | b i≤dot (A i) z}
  have closed : IsClosed good := isClosed_iInter fun i => isClosed_le continuous_const (cont (A i))
  have compact : IsCompact (box ∩ good) := isCompact_Icc.inter_right closed
  have top_feasible : (fun _ => M : Fin G.nE → ℝ) ∈ box ∩ good := by
    refine ⟨⟨fun _ => M0,le_rfl⟩,Set.mem_iInter.mpr ((legal _).mpr ⟨fun _ => M0,fun p => ?_⟩)⟩
    obtain ⟨e,hit⟩ := sees_edge p
    exact (bound p).trans (sum_on_used (fun _ => M) (fun _ => M0) p e hit)
  obtain ⟨l,⟨inBox,inGood⟩,best⟩ := compact.exists_isMinOn ⟨_,top_feasible⟩ (cont C).continuousOn
  have feas : ∀ i, b i≤dot (A i) l := Set.mem_iInter.mp inGood
  have strict : ∃ z, ∀ i : I, b i < dot (A i) z := by
    refine ⟨fun _ => M+1,?_⟩
    intro i
    cases i with
    | inl e => rw [edge]; change (0 : ℝ) < M+1; linarith
    | inr p =>
      obtain ⟨e,hit⟩ := sees_edge p
      rw [path]
      exact (lt_of_le_of_lt (bound _) (by linarith : M < M+1)).trans_le (sum_on_used (fun _ => M+1) (fun _ => add_nonneg M0 zero_le_one) p e hit)
  have minimal (z) (hz : ∀ i, b i≤dot (A i) z) : dot C l ≤ dot C z := by
    let y (e : Fin G.nE) := min (z e) M
    have adm := clipped μ M M0 bound ((legal _).mp hz)
    have ok : y∈box ∩ good := ⟨⟨adm.1,fun e => min_le_right _ _⟩,Set.mem_iInter.mpr ((legal _).mpr adm)⟩
    exact (best ok).trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (nonneg e))
  obtain ⟨weights,nn,support,columns⟩ := optimal_multipliers A b C l feas strict minimal
  let F : Paths G := univ.toList.map (fun p => (p,weights (.inr p)))
  have cap (e) : weights (.inl e)+edgeLoad F e=C e := by
    have eq := columns e
    rw [Fintype.sum_sum_type] at eq
    simpa [A,F,edgeLoad,List.map_map,Function.comp_def,sum_map_toList,mul_ite] using eq
  have sumCost := calc
    ∑ i, weights i*b i = ∑ i, weights i*dot (A i) l := by
      apply sum_congr rfl
      intro i _
      by_cases h : weights i=0
      · simp [h]
      · rw [support i h]
    _ = ∑ e, l e*C e := by
      simp only [dot,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      simp_rw [←mul_assoc,←sum_mul,columns]
      ring
  refine ⟨F,l,fun u hu => ?_,fun e => ?_,(legal _).mp feas,inBox.2,?_,?_,?_⟩
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    exact nn _
  · linarith only [cap e,nn (.inl e)]
  · rw [Fintype.sum_sum_type] at sumCost
    simpa [F,b,reward,List.map_map,Function.comp_def,sum_map_toList,mul_comm] using sumCost
  · intro z hz pos
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
    exact (path p l).symm.trans (support (.inr p) (ne_of_gt pos)).symm
  · intro e pos
    have zero : weights (.inl e) = 0 := by
      by_cases z : weights (.inl e) = 0
      · exact z
      · exact False.elim (pos.ne' ((support (.inl e) z).trans (edge e l)).symm)
    simpa [zero] using cap e


theorem length_eq (l : Fin G.nE → ℝ) (p : Path G) :
    physicalLength l p = (p.steps.map (fun z => l z.1)).sum := by
  have eq : Finset.univ.filter (fun e => p.uses e = true) = (p.steps.map Prod.fst).toFinset := by
    ext e
    simp [Path.uses,List.contains_iff_mem]
  unfold physicalLength
  rw [← Finset.sum_filter,eq,List.sum_toFinset _ (edges_nodup _ p.walksTo p.simple)]
  simp [List.map_map,Function.comp_def]

theorem walk_price {μ : Terminal n m → Terminal n m → ℝ} (diag : ∀ s, μ s s = 0)
    {l : Fin G.nE → ℝ} (legal : PriceFeasible μ G l) (s t : Terminal n m)
    (xs : List (Fin G.nE × Fin G.nV)) (w : G.WalksTo (G.terminal s) xs (G.terminal t)) :
    μ s t ≤ (xs.map fun z => l z.1).sum := by
  by_cases eq : s=t
  · subst t
    rw [diag]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      exact legal.1 _
  obtain ⟨ys,walk,nd,sub⟩ := Sewing.erase_walk xs w
  let p : Path G := ⟨s,t,eq,ys,walk,nd⟩
  apply (legal.2 p).trans
  rw [length_eq]
  exact (sub.map (fun z => l z.1)).sum_le_sum (by
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact legal.1 _)

theorem bill_length (F : Paths G) (l : Fin G.nE → ℝ) :
    (F.map fun z => z.2 * physicalLength l z.1).sum = ∑ e, l e * edgeLoad F e := by
  induction F with
  | nil => simp [edgeLoad]
  | cons z xs ih =>
    have add (e) : l e * edgeLoad (z::xs) e =
        (if z.1.uses e then l e else 0) * z.2 + l e * edgeLoad xs e := by
      by_cases h : z.1.uses e = true <;> simp [edgeLoad,h,mul_add]
    simp_rw [add]
    rw [Finset.sum_add_distrib,←Finset.sum_mul]
    simp only [List.map_cons,List.sum_cons,ih]
    rw [mul_comm]
    rfl

theorem weak_duality {μ : Terminal n m → Terminal n m → ℝ} (F : Paths G)
    {C : Fin G.nE → ℝ} (valid : Feasible C F) {l : Fin G.nE → ℝ} (legal : PriceFeasible μ G l) :
    reward μ F ≤ ∑ e, l e * C e := by
  calc
    _ ≤ (F.map fun z => z.2 * physicalLength l z.1).sum := by
      apply List.sum_le_sum
      intro z hz
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (legal.2 _) (valid.1 _ hz)
    _ = _ := bill_length F l
    _ ≤ _ := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (valid.2 e) (legal.1 e)

end
end Multiflow.MetricThreeSplit
