import Multiflow.Model.Duality.DoubleCliqueFreeDuality
import Multiflow.Model.Duality.DoubleCliqueRealStockMaximum
import Multiflow.Results.Fractionality.DoubleCliqueScaling
import Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric

/-! To establish finite pinned duality on a topology, it is enough to
certify equality for integer inner-Eulerian capacities. The rounding
error under every pinned potential is at most two per physical edge. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open Finset
open private scale_nonneg from Multiflow.Results.Fractionality.DoubleCliqueScaling
open private d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
variable {n m : ℕ} {G : Network n m}

private theorem pinnedDuality_of_even_integer (integer : ∀ c : Fin G.nE → ℕ, (∀ v, Even (degree G c v)) →
    ∃ (F : Stock G) (p : Pinned G), Feasible G c F ∧ value F=pinnedCost c p) :
    PinnedDuality G := by
  classical
  have allNat (c : Fin G.nE → ℕ) :
      ∃ (F : Stock G) (p : Pinned G), Feasible G c F ∧ value F=pinnedCost c p := by
    obtain ⟨F,p,feas,price⟩ := integer (doubleCapacity (G:=G) c) (fun v => ⟨degree G c v,by rw [degree_doubleCapacity,two_mul]⟩)
    refine ⟨scale (1/2) F,p,feasible_half feas,?_⟩
    have doubled : pinnedCost (doubleCapacity (G:=G) c) p = 2*pinnedCost c p := by
      unfold pinnedCost dualCost doubleCapacity
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      push_cast
      ring
    rw [value_scale,price,doubled]
    ring
  intro C nonneg
  obtain ⟨M,nn,cap,maximal⟩ := real_stock_maximum (G:=G) C nonneg
  let cost (p : Pinned G) := ∑ e, lengthOf (G:=G) p.val e * C e
  letI : Fintype (Pinned G) := Fintype.ofFinite _
  obtain ⟨_,p,_,_⟩ := allNat 0
  obtain ⟨f,_,cheapest⟩ := univ.exists_min_image cost ⟨p,mem_univ _⟩
  have weak : value M ≤ cost f := realWeakDuality _ (pinned_admissible f.val f.property) M nn C cap
  refine ⟨M,f,nn,cap,weak.antisymm ?_⟩
  by_contra! gap
  have pos : 0<cost f-value M := sub_pos.mpr gap
  obtain ⟨k,big⟩ := exists_nat_gt ((2*(G.nE:ℝ))/(cost f-value M))
  let N : ℝ := (k:ℝ)+1
  have large : (2*(G.nE:ℝ))/(cost f-value M)<N := by dsimp [N]; linarith only [big]
  have large' := (div_lt_iff₀ pos).mp large
  have Npos : 0<N := by dsimp [N]; positivity
  let rounded (e : Fin G.nE) := ⌊N*C e⌋₊
  obtain ⟨H,g,hH,eq⟩ := allNat rounded
  let scaled := scale N⁻¹ H
  have feasible (e) : load scaled e≤C e := by
    rw [show load scaled e=N⁻¹*load H e from load_scale ..]
    calc
      N⁻¹*load H e ≤ N⁻¹*(rounded e : ℝ) := mul_le_mul_of_nonneg_left (hH.2 e) (inv_nonneg.mpr Npos.le)
      _ ≤ N⁻¹*(N*C e) := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg Npos.le (nonneg e))) (inv_nonneg.mpr Npos.le)
      _ = C e := by rw [←mul_assoc,inv_mul_cancel₀ Npos.ne',one_mul]
  have maxH := maximal scaled (scale_nonneg (inv_nonneg.mpr Npos.le) hH.1) feasible
  have valH : value H≤N*value M := by
    change value (scale _ H) ≤ _ at maxH
    rw [value_scale,←div_eq_inv_mul] at maxH
    simpa only [mul_comm N] using (div_le_iff₀ Npos).mp maxH
  have bound (e : Fin G.nE) : lengthOf (G:=G) g.val e≤2 := by
    have diam := d_le (g.val (G.edge e).1) (g.val (G.edge e).2)
    unfold SplitMetric.d at diam
    unfold lengthOf
    linarith only [diam]
  have error (e : Fin G.nE) :
      N*(lengthOf (G:=G) g.val e*C e) ≤ lengthOf (G:=G) g.val e*(rounded e:ℝ)+2 := by
    have floor : N*C e < (rounded e : ℝ)+1 := Nat.lt_floor_add_one _
    have row := mul_le_mul_of_nonneg_left floor.le ((pinned_admissible g.val g.property).1 e)
    linarith only [row,bound e]
  have total := sum_le_sum (s:=univ) fun e _ => error e
  rw [←mul_sum,sum_add_distrib] at total
  change N*cost g ≤ pinnedCost rounded g + _ at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have lower := mul_le_mul_of_nonneg_left (cheapest g (mem_univ _)) Npos.le
  linarith only [large',eq,total,lower,valH]

/-- Inner-Eulerian integer certificates imply the full real-capacity pinned
duality statement, including all zero or irrational capacities. -/
theorem pinnedDuality_of_euler_integer (integer : ∀ c : Fin G.nE → ℕ, InnerEuler G c →
    ∃ (F : Stock G) (p : Pinned G), Feasible G c F ∧ value F=pinnedCost c p) :
    PinnedDuality G :=
  pinnedDuality_of_even_integer fun c even => integer c (fun v _ => even v)

end
end Multiflow.DoubleClique.Island
