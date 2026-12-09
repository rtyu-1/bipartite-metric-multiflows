import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow
import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineRounding
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval

/-! Round the terminal imbalances of a feasible signed line flow without
decreasing its potential objective. -/
namespace Multiflow.DoubleClique.LineFlow
open Multiflow.ThreeTerminal Finset
open scoped Classical
open private dot from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow
variable {n m : ℕ} {G : Network n m}

private noncomputable def inflow (G : Network n m) (x : E G → ℝ) (v : V G) : ℝ :=
  ∑ e, ((if (G.edge e).2 = v then x e else 0) - (if (G.edge e).1 = v then x e else 0))

private theorem gradient_sum (p : V G → ℝ) (x : E G → ℝ) :
    (∑ e, gradient G p e * x e) = ∑ v, p v * inflow G x v := by
  simp only [inflow,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [gradient,mul_sub,mul_ite,Finset.sum_sub_distrib,sub_mul]

private theorem signed_cut {c : E G → ℕ} {x : E G → ℝ}
    (cap : ∀ e, |x e| ≤ c e) (X : Finset (V G)) :
    |∑ v ∈ X, inflow G x v| ≤
      (weightedBoundary (fun e => (G.edge e).2) (fun e => (G.edge e).1) c X : ℝ) := by
  unfold inflow weightedBoundary
  rw [Finset.sum_comm]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro e _
  by_cases a : (G.edge e).1 ∈ X <;> by_cases b : (G.edge e).2 ∈ X <;>
    simp [Finset.sum_sub_distrib,a,b,cap]

private def atoms {R : Type} [Add R] [Zero R] {V : Type} [DecidableEq V]
    (l h m : V) (a b d : R) (v : V) : R :=
  (if l = v then a else 0) + (if h = v then b else 0) + (if m = v then d else 0)

private theorem shore {R V : Type} [AddCommMonoid R] [DecidableEq V]
    (l h m : V) (a b d : R) (X : Finset V) :
    (∑ v ∈ X, atoms l h m a b d v) =
      (if l ∈ X then a else 0) + (if h ∈ X then b else 0) + (if m ∈ X then d else 0) := by
  simp [atoms,Finset.sum_add_distrib]

private theorem profits {V : Type} [Fintype V] [DecidableEq V]
    (l h m : V) (a b d : ℝ) (p : V → ℝ) :
    (∑ v, p v * atoms l h m a b d v) = p l*a + p h*b + p m*d := by
  simp [atoms,mul_add,mul_ite,Finset.sum_add_distrib]

private theorem ordinary_zero {x : E G → ℝ} (h : Conserved G x) {v : V G}
    (ord : ∀ t, v ≠ G.terminal t) : inflow G x v = 0 := by
  have test := gradient_sum (fun u => if u = v then (1:ℝ) else 0) x
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] using
    test.symm.trans (h v ord)

/-- On a three-terminal line every real feasible arc vector is dominated
in objective by an integral one with the same physical capacity bounds. -/
theorem one_two_arc_round (G : Network 1 2) (c : E G → ℕ) (p : V G → ℝ)
    (pl : p (G.terminal (.inr 0)) = 0) (ph : p (G.terminal (.inr 1)) = 2)
    (pm : p (G.terminal (.inl 0)) = 1) (x : E G → ℝ) (xf : ArcFeasible G c x) :
    ∃ j : E G → ℤ, ArcFeasible G c (fun e => (j e : ℝ)) ∧
      (∑ e, gradient G p e * x e) ≤ ∑ e, gradient G p e * (j e : ℝ) := by
  classical
  let l := G.terminal (.inr 0)
  let h := G.terminal (.inr 1)
  let m := G.terminal (.inl 0)
  have lh : l ≠ h := G.terminal_injective.ne (by decide)
  have lm : l ≠ m := G.terminal_injective.ne (by decide)
  have hm : h ≠ m := G.terminal_injective.ne (by decide)
  let a := inflow G x l
  let b := inflow G x h
  let d := inflow G x m
  have supp : inflow G x = atoms l h m a b d := by
    funext v
    by_cases el : l = v
    · subst v; simp [atoms,lh.symm,lm.symm,a]
    by_cases eh : h = v
    · subst v; simp [atoms,lh,hm.symm,b]
    by_cases em : m = v
    · subst v; simp [atoms,lm,hm,d]
    have ord : ∀ t, v ≠ G.terminal t := by
      rintro (i|i)
      · fin_cases i; exact Ne.symm em
      · fin_cases i
        · exact Ne.symm el
        · exact Ne.symm eh
    simp [atoms,el,eh,em,ordinary_zero xf.1 ord]
  have sumZero : a + b + d = 0 := by
    have t := gradient_sum (G := G) (fun _ => 1) x
    rw [supp,profits] at t
    simpa [gradient] using t.symm
  have mid : d = -a-b := by linarith
  let A : ℤ := ⌊a⌋
  let B : ℤ := ⌈b⌉
  let target := atoms l h m A B (-A-B)
  let right (e : E G) := (G.edge e).2
  let left (e : E G) := (G.edge e).1
  have total : ∑ v, target v = 0 := by simp [target,shore]
  have cuts (X : Finset (V G)) : |∑ v ∈ X, target v| ≤ weightedBoundary right left c X := by
    let k := weightedBoundary right left c X
    let z := ∑ v ∈ X, target v
    let y := ∑ v ∈ X, inflow G x v
    have close : |(z : ℝ)-y| < 1 := by
      dsimp only [z,target,y]
      rw [supp,mid,shore,shore]
      simpa only [decide_eq_true_eq] using
        three_shore_round a b (decide (l ∈ X)) (decide (h ∈ X)) (decide (m ∈ X))
    have bound : |y| ≤ (k : ℝ) := signed_cut xf.2 X
    obtain ⟨lo,hi⟩ := abs_lt.mp close
    obtain ⟨yl,yh⟩ := abs_le.mp bound
    have above : z < k+1 := by exact_mod_cast (show (z:ℝ) < (k:ℝ) + 1 by linarith)
    have below : -k-1 < z := by exact_mod_cast (show -(k:ℝ) - 1 < (z:ℝ) by linarith)
    change |z| ≤ k
    rw [abs_le]
    omega
  obtain ⟨j,bounded,bal⟩ := signed_of_cuts right left c target total cuts
  have net (v : V G) : inflow G (fun e => (j e:ℝ)) v = (target v : ℝ) := by
    dsimp only [inflow]
    have eq := bal v
    unfold divergence at eq
    dsimp only [right,left] at eq
    exact_mod_cast eq
  refine ⟨j,⟨?_,fun e => by
    change |(j e : ℝ)| ≤ (c e : ℝ)
    exact_mod_cast bounded e⟩,?_⟩
  · intro v ov
    change (∑ e, gradient G (fun u => if u = v then 1 else 0) e * (j e : ℝ)) = 0
    rw [gradient_sum]
    simp [ite_mul,net,target,atoms,(ov (.inl 0)).symm,(ov (.inr 0)).symm,
      (ov (.inr 1)).symm,l,h,m]
  · rw [gradient_sum,gradient_sum,supp,profits]
    simp_rw [net]
    have cast (v) : (target v : ℝ) = atoms l h m (A:ℝ) (B:ℝ) (-(A:ℝ)-(B:ℝ)) v := by
      by_cases el : l = v <;> by_cases eh : h = v <;> by_cases em : m = v <;>
        simp [target,atoms,el,eh,em]
    simp_rw [cast]
    rw [profits]
    simp only [l,h,m,pl,ph,pm,one_mul,zero_mul,zero_add,mid]
    linarith [Int.floor_le a,Int.le_ceil b]

theorem integral_line_arcs (G : Network 1 2) (c : E G → ℕ) (p : V G → ℝ)
    (pl : p (G.terminal (.inr 0)) = 0) (ph : p (G.terminal (.inr 1)) = 2)
    (pm : p (G.terminal (.inl 0)) = 1) :
    ∃ j : E G → ℤ, ArcFeasible G c (fun e => (j e : ℝ)) ∧
      ∀ x, ArcFeasible G c x →
        (∑ e, gradient G p e * x e) ≤ ∑ e, gradient G p e * (j e : ℝ) := by
  classical
  let box (e : E G) := Finset.Icc (-(c e : ℤ)) (c e : ℤ)
  let T := (e : E G) → ↥(box e)
  let realJ (j : T) (e : E G) : ℝ := ((j e).val : ℝ)
  let gain (j : T) := ∑ e, gradient G p e * realJ j e
  let candidates := Finset.univ.filter fun j : T => ArcFeasible G c (realJ j)
  let zero : T := fun e => ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have zeroOk : zero ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · intro v _
      simp [dot,realJ,zero]
    · intro e
      simp [realJ,zero]
  obtain ⟨best,bmem,maximal⟩ := candidates.exists_max_image gain ⟨zero,zeroOk⟩
  refine ⟨fun e => (best e).val,(Finset.mem_filter.mp bmem).2,?_⟩
  intro x xf
  obtain ⟨j,jf,inc⟩ := one_two_arc_round G c p pl ph pm x xf
  let z : T := fun e => ⟨j e,Finset.mem_Icc.mpr (by
    have hr : |(j e : ℝ)| ≤ (c e : ℝ) := jf.2 e
    have he : |j e| ≤ (c e : ℤ) := by exact_mod_cast hr
    exact abs_le.mp he)⟩
  exact inc.trans (maximal z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,jf⟩))

end Multiflow.DoubleClique.LineFlow
