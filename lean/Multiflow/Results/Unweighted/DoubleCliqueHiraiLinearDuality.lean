import Multiflow.Results.Unweighted.DoubleCliqueHiraiRegions
import Multiflow.Model.Duality.DoubleCliqueRealStockMaximum
import Multiflow.Model.Duality.FiniteOptimalMultipliers

/-! Primal attainment and edge-length duality for arbitrary endpoint weights
on all simple terminal paths, including paths with interior terminals. -/
namespace Multiflow.DoubleClique.HiraiPaths

noncomputable section
open Finset Multiflow.LinearProgramming
variable {n m : ℕ} {G : Network n m}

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

def PriceFeasible (μ : Terminal n m → Terminal n m → ℕ) (G : Network n m)
    (l : Fin G.nE → ℝ) : Prop :=
  (∀ e, 0 ≤ l e) ∧ ∀ p : Path G, (μ p.src p.dst : ℝ) ≤ physicalLength l p

private theorem sum_on_used (l : Fin G.nE → ℝ) (pos : ∀ e, 0≤l e) (p : Path G)
    (e : Fin G.nE) (used : p.uses e=true) : l e ≤ physicalLength l p := by
  simpa only [used,if_true,physicalLength] using single_le_sum (s:=univ)
    (f:=fun i => if p.uses i then l i else 0) (fun i _ => by dsimp only; split <;> first | apply pos | exact le_rfl) (mem_univ e)

private theorem clipped (μ : Terminal n m → Terminal n m → ℕ) (M : ℝ) (M0 : 0 ≤ M)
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
theorem endpoint_linear_duality (μ : Terminal n m → Terminal n m → ℕ) (M : ℝ) (M0 : 0 ≤ M)
    (bound : ∀ p : Path G, (μ p.src p.dst : ℝ) ≤ M)
    (C : Fin G.nE → ℝ) (nonneg : ∀ e, 0 ≤ C e) :
    ∃ (F : Paths G) (l : Fin G.nE → ℝ), (∀ z ∈ F, 0 ≤ z.2) ∧
      (∀ e, edgeLoad F e ≤ C e) ∧ PriceFeasible μ G l ∧ (∀ e, l e ≤ M) ∧
      pathValue μ F = (∑ e, l e * C e) ∧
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
    simpa [F,b,pathValue,List.map_map,Function.comp_def,sum_map_toList,mul_comm] using sumCost
  · intro z hz pos
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
    exact (path p l).symm.trans (support (.inr p) (ne_of_gt pos)).symm
  · intro e pos
    have zero : weights (.inl e) = 0 := by
      by_cases z : weights (.inl e) = 0
      · exact z
      · exact False.elim (pos.ne' ((support (.inl e) z).trans (edge e l)).symm)
    simpa [zero] using cap e

/-- A feasible stock cannot exceed the capacity cost of any feasible price. -/
theorem endpoint_weak_duality (μ : Terminal n m → Terminal n m → ℕ)
    {c : Fin G.nE → ℕ} (F : Paths G) (valid : Valid c F)
    {l : Fin G.nE → ℝ} (prices : PriceFeasible μ G l) :
    pathValue μ F ≤ ∑ e, l e * (c e : ℝ) := by
  have bound := HiraiRegions.price_stock μ 1 l
    (fun p => by simpa only [one_mul] using prices.2 p) F valid.1
  rw [one_mul] at bound
  exact bound.trans (sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (valid.2 e) (prices.1 e)))

open private HiraiPaths.project_weights HiraiPaths.includeSame HiraiPaths.same_load
  HiraiPaths.same_value from Multiflow.Results.Unweighted.DoubleCliqueHiraiTransfer

theorem unweighted_price_bound {c : Fin G.nE → ℕ} (H : SameColourPacking.Packing G)
    (hv : SameColourPacking.Valid c H) {l : Fin G.nE → ℝ} (prices : PriceFeasible commodity G l) :
    SameColourPacking.mass H ≤ ∑ e, l e * (c e : ℝ) := by
  have valid : Valid c (HiraiPaths.includeSame H) := by
    refine ⟨?_,fun e => (HiraiPaths.same_load H e).le.trans (hv.2 e)⟩
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact hv.1 z hz
  rw [← HiraiPaths.same_value H]
  exact endpoint_weak_duality commodity _ valid prices

/-- On every original supply there is an actual real optimum of unweighted
packing and a feasible physical edge-price vector of exactly its mass. -/
theorem unweighted_real_optimum (G : Network n m) (c : Fin G.nE → ℕ) :
    ∃ (F : SameColourPacking.Packing G) (l : Fin G.nE → ℝ),
      SameColourPacking.Valid c F ∧ PriceFeasible commodity G l ∧
      SameColourPacking.mass F = (∑ e, l e * (c e : ℝ)) ∧
      ∀ H : SameColourPacking.Packing G, SameColourPacking.Valid c H →
        SameColourPacking.mass H ≤ SameColourPacking.mass F := by
  have bound (p : Path G) : (commodity p.src p.dst : ℝ) ≤ 1 := by
    unfold commodity
    split <;> norm_num
  obtain ⟨W,l,nn,cap,prices,_,eq,_,_⟩ :=
    endpoint_linear_duality commodity 1 zero_le_one bound (fun e => (c e : ℝ)) (fun _ => Nat.cast_nonneg _)
  refine ⟨project W,l,⟨HiraiPaths.project_weights W _ nn,
    fun e => (project_load W nn e).trans (cap e)⟩,prices,(project_mass W).trans eq,?_⟩
  intro H hv
  rw [project_mass,eq]
  exact unweighted_price_bound H hv prices

end
end Multiflow.DoubleClique.HiraiPaths
