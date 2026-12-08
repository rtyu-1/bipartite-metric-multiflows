import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposition

/-! For a metric that is the sum of two interval distances, optimizers
of the two signed edge flows can be added and subtracted. When their
edge parities agree, their two half-combinations give integral physical
path stocks under the original shared capacities. -/
namespace Multiflow.DoubleClique.LineFlow

noncomputable section
open Finset
open private dot realStock endpointSum integer_stock toArcs uphill dot_cons arcs_feasible
  from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow

variable {n m : ℕ} {G : Network n m}

private theorem input_cost (p q : V G → ℝ)
    (metric : ∀ a b, (dist a b : ℝ) = |p (G.terminal b)-p (G.terminal a)| +
      |q (G.terminal b)-q (G.terminal a)|) (F : Stock G) :
    value F = dot (gradient G p) (toArcs p F) + dot (gradient G q) (toArcs q F) := by
  induction F with
  | nil => simp [dot,toArcs,value]
  | cons z F ih =>
    let r := z.1
    change (dist r.src r.dst : ℝ)*z.2 + value F = _
    rw [dot_cons,dot_cons,ih,metric r.src r.dst]
    have orient (l : V G → ℝ) :
        (l (G.terminal r.dst)-l (G.terminal r.src))*uphill l r =
        |l (G.terminal r.dst)-l (G.terminal r.src)| := by
      unfold uphill
      split
      · rename_i h
        simp [abs_of_nonneg (sub_nonneg.mpr h)]
      · rename_i h
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
        ring
    change _ = (p (G.terminal r.dst)-p (G.terminal r.src))*(uphill p r*z.2) + _ +
      ((q (G.terminal r.dst)-q (G.terminal r.src))*(uphill q r*z.2) + _)
    rw [← mul_assoc,orient p,← mul_assoc,orient q]
    ring

private theorem endpoint_upper (h : V G → ℝ)
    (test : ∀ a b, h (G.terminal b)-h (G.terminal a) ≤ (dist a b:ℝ))
    (F : Stock G) (nn : ∀ z ∈ F, 0≤z.2) : endpointSum h F ≤ value F := by
  induction F with
  | nil => rfl
  | cons z F ih =>
    exact add_le_add (mul_le_mul_of_nonneg_right (test z.1.src z.1.dst) (nn z List.mem_cons_self))
      (ih (fun y hy => nn y (List.mem_cons_of_mem _ hy)))

/-- The half-sum and half-difference of parity-compatible coordinate flows
produce a common feasible stock attaining at least their combined reward. -/
theorem stock_of_two_coordinates (c : E G → ℕ) (p q : V G → ℝ)
    (metric : ∀ a b, (dist a b : ℝ) = |p (G.terminal b)-p (G.terminal a)| +
      |q (G.terminal b)-q (G.terminal a)|)
    (j k : E G → ℤ)
    (fj : ArcFeasible G c (fun e => (j e:ℝ))) (fk : ArcFeasible G c (fun e => (k e:ℝ)))
    (parity : ∀ e, j e%2 = k e%2) :
    ∃ F : Stock G, Feasible G c F ∧ OnGrid 1 F ∧
      (∑ e, gradient G p e*(j e:ℝ)) + (∑ e, gradient G q e*(k e:ℝ)) ≤ value F := by
  let A (e : E G) := (j e+k e)/2
  let C (e : E G) := (j e-k e)/2
  have hA (e) : 2*(A e:ℝ)=(j e:ℝ)+k e := by
    exact_mod_cast (show 2*A e=j e+k e by dsimp [A]; have := parity e; omega)
  have hC (e) : 2*(C e:ℝ)=(j e:ℝ)-k e := by
    exact_mod_cast (show 2*C e=j e-k e by dsimp [C]; have := parity e; omega)
  have combine (l : V G → ℝ) :
      2*dot (gradient G l) (fun e => (A e:ℝ)) =
        dot (gradient G l) (fun e => (j e:ℝ)) + dot (gradient G l) (fun e => (k e:ℝ)) ∧
      2*dot (gradient G l) (fun e => (C e:ℝ)) =
        dot (gradient G l) (fun e => (j e:ℝ)) - dot (gradient G l) (fun e => (k e:ℝ)) := by
    constructor <;> unfold dot
    · rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun e _ => by rw [←mul_add,←hA]; ring)
    · rw [mul_sum,←sum_sub_distrib]
      exact sum_congr rfl (fun e _ => by rw [←mul_sub,←hC]; ring)
  have ca : Conserved G (fun e => (A e:ℝ)) := by
    intro v ordinary
    have h := (combine (fun u => if u=v then 1 else 0)).1
    rw [fj.1 v ordinary,fk.1 v ordinary] at h
    linarith
  have cc : Conserved G (fun e => (C e:ℝ)) := by
    intro v ordinary
    have h := (combine (fun u => if u=v then 1 else 0)).2
    rw [fj.1 v ordinary,fk.1 v ordinary] at h
    linarith
  obtain ⟨L,ll,lcost⟩ := integralDecomposition G A ca
  obtain ⟨M,ml,mcost⟩ := integralDecomposition G C cc
  obtain ⟨ln,lg⟩ := integer_stock L
  obtain ⟨mn,mg⟩ := integer_stock M
  have caps (e) : |(A e:ℝ)| + |(C e:ℝ)| ≤ c e := by
    have a := hA e
    have b := hC e
    obtain ⟨jlo,jhi⟩ := abs_le.mp (fj.2 e)
    obtain ⟨klo,khi⟩ := abs_le.mp (fk.2 e)
    rcases le_total 0 (A e:ℝ) with az|az <;> rcases le_total 0 (C e:ℝ) with cz|cz <;>
      simp only [abs_of_nonneg,abs_of_nonpos,az,cz] <;> linarith
  refine ⟨realStock L ++ realStock M,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (ln z) (mn z)
  · intro e
    simpa [load] using (add_le_add (ll e) (ml e)).trans (caps e)
  · intro z hz
    exact (List.mem_append.mp hz).elim (lg z) (mg z)
  · let plus : V G → ℝ := fun v => p v + q v
    let minus : V G → ℝ := fun v => p v - q v
    have dual : dot (gradient G plus) (fun e => (A e:ℝ)) + dot (gradient G minus) (fun e => (C e:ℝ)) =
        dot (gradient G p) (fun e => (j e:ℝ)) + dot (gradient G q) (fun e => (k e:ℝ)) := by
      unfold dot
      rw [←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro e _
      dsimp [gradient,plus,minus]
      have hj : (j e:ℝ)=(A e:ℝ)+(C e:ℝ) := by linarith only [hA e,hC e]
      have hk : (k e:ℝ)=(A e:ℝ)-(C e:ℝ) := by linarith only [hA e,hC e]
      rw [hj,hk]
      ring
    have hp := endpoint_upper plus (fun a b => by
      rw [metric]; dsimp [plus]
      linarith [le_abs_self (p (G.terminal b)-p (G.terminal a)),le_abs_self (q (G.terminal b)-q (G.terminal a))])
      _ ln
    have hm := endpoint_upper minus (fun a b => by
      rw [metric]; dsimp [minus]
      linarith [le_abs_self (p (G.terminal b)-p (G.terminal a)),neg_abs_le (q (G.terminal b)-q (G.terminal a))])
      _ mn
    change dot (gradient G p) (fun e => (j e:ℝ)) + dot (gradient G q) (fun e => (k e:ℝ)) ≤ _
    rw [←dual,lcost,mcost]
    simpa [value] using add_le_add hp hm

/-- Combine two parity-compatible optimal coordinate flows on the
same graph. Both path lists charge the same physical edge records. -/
theorem integral_of_two_coordinates (c : E G → ℕ) (p q : V G → ℝ)
    (metric : ∀ a b, (dist a b : ℝ) = |p (G.terminal b)-p (G.terminal a)| +
      |q (G.terminal b)-q (G.terminal a)|)
    (j k : E G → ℤ)
    (fj : ArcFeasible G c (fun e => (j e:ℝ))) (fk : ArcFeasible G c (fun e => (k e:ℝ)))
    (parity : ∀ e, j e%2 = k e%2)
    (optp : ∀ x, ArcFeasible G c x → (∑ e, gradient G p e*x e) ≤ ∑ e, gradient G p e*(j e:ℝ))
    (optq : ∀ x, ArcFeasible G c x → (∑ e, gradient G q e*x e) ≤ ∑ e, gradient G q e*(k e:ℝ)) :
    GridOpt G c 1 := by
  obtain ⟨L,feas,grid,reward⟩ := stock_of_two_coordinates c p q metric j k fj fk parity
  refine ⟨L,⟨feas,?_⟩,grid⟩
  intro F valid
  have high := add_le_add (optp _ (arcs_feasible p F valid)) (optq _ (arcs_feasible q F valid))
  change dot _ _ + dot _ _ ≤ _ at high
  rw [←input_cost p q metric] at high
  exact high.trans reward

end
end Multiflow.DoubleClique.LineFlow
