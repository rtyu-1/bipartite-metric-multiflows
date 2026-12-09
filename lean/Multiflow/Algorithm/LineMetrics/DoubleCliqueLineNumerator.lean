import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow
import Multiflow.Model.Networks.ThreeTerminal
import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

/-! An optimal half-grid path packing for a line metric gives a signed arc
numerator. Rounding the odd arcs in opposite directions writes this numerator
as the sum of two feasible integral arc flows. -/
namespace Multiflow.DoubleClique.LineFlow

open GeneratorAssembly
open private dot direction signal uphill toArcs place place_terminal arcs_value arcs_feasible
  from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow

variable {n m : ℕ} {G : Network n m}

private def signs (G : Network n m) (e : E G) : List (E G × V G) → ℤ
  | [] => 0
  | (f,w)::xs =>
    (if e = f then if w = (G.edge f).2 then 1 else -1 else 0) + signs G e xs

private theorem signs_eq (e : E G) (xs : List (E G × V G)) :
    (signs G e xs : ℝ) = signal G xs e := by
  induction xs with
  | nil => simp [signs,signal]
  | cons z xs ih =>
    obtain ⟨f,w⟩ := z
    by_cases he : e = f <;> by_cases hw : w = (G.edge f).2 <;>
      simp_all [signs,signal,direction]

/-- Orient each route uphill and add its signed edge incidences, in half units. -/
def numerator (score : Terminal n m → ℕ) : Counts G → E G → ℤ
  | [], _ => 0
  | (r,w)::ps,e =>
    signs G e r.steps * (if score r.src ≤ score r.dst then (w:ℤ) else -(w:ℤ)) + numerator score ps e

noncomputable def linePotential (G : Network n m) (score : Terminal n m → ℕ) := place G (fun t => (score t : ℝ))

theorem numerator_half (score : Terminal n m → ℕ) (ps : Counts G) (e : E G) :
    (numerator score ps e : ℝ) = 2 * toArcs (linePotential G score) (interpret 2 ps) e := by
  induction ps with
  | nil => simp [numerator,interpret,toArcs]
  | cons z ps ih =>
    obtain ⟨r,w⟩ := z
    simp only [numerator,interpret,List.map_cons,toArcs,Int.cast_add,Int.cast_mul,signs_eq,ih,
      uphill,linePotential,place_terminal]
    by_cases h : score r.src ≤ score r.dst
    · have hr : (score r.src : ℝ) ≤ score r.dst := by exact_mod_cast h
      simp [h,hr]
      ring
    · have hr : ¬ (score r.src : ℝ) ≤ score r.dst := by exact_mod_cast h
      simp [h,hr]
      ring

def arcDivergence (G : Network n m) (j : E G → ℤ) (v : V G) :=
  Multiflow.ThreeTerminal.divergence (fun e => (G.edge e).1) (fun e => (G.edge e).2) j v

theorem conserved_int_iff (j : E G → ℤ) :
    Conserved G (fun e => (j e : ℝ)) ↔
      ∀ v, (∀ t, v ≠ G.terminal t) → arcDivergence G j v = 0 := by
  have account (v : V G) :
      dot (gradient G (fun u => if u = v then 1 else 0)) (fun e => (j e : ℝ)) =
      -(arcDivergence G j v : ℝ) := by
    simp only [dot,gradient,arcDivergence,Multiflow.ThreeTerminal.divergence,Int.cast_sum,
      Int.cast_sub,Int.cast_ite,Int.cast_zero,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hl : (G.edge e).1 = v <;> by_cases hr : (G.edge e).2 = v <;> simp [hl,hr]
  constructor
  · intro h v hv
    have eq := h v hv
    rw [account] at eq
    exact_mod_cast neg_eq_zero.mp eq
  · intro h v hv
    rw [account,h v hv]
    simp

theorem numerator_valid (score : Terminal n m → ℕ) (ps : Counts G) (c : E G → ℕ)
    (feas : Feasible G c (interpret 2 ps)) :
    (∀ v, (∀ t, v ≠ G.terminal t) → arcDivergence G (numerator score ps) v = 0) ∧
    (∀ e, |numerator score ps e| ≤ 2 * (c e : ℤ)) := by
  have h := arcs_feasible (linePotential G score) (interpret 2 ps) feas
  constructor
  · apply (conserved_int_iff _).1
    intro v hv
    have eq := h.1 v hv
    unfold dot at eq ⊢
    simp_rw [numerator_half]
    simp_rw [mul_left_comm _ (2:ℝ)]
    rw [← Finset.mul_sum, eq, mul_zero]
  · intro e
    have le := h.2 e
    have absEq := congrArg abs (numerator_half score ps e)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at absEq
    have out : |(numerator score ps e : ℝ)| ≤ 2 * (c e : ℝ) := by linarith
    exact_mod_cast out

def roundArc (x z : E G → ℤ) (e : E G) : ℤ := (x e + z e) / 2

theorem roundArc_spec {x z : E G → ℤ} {c : E G → ℕ}
    (odd : ∀ e, if x e % 2 = 0 then z e = 0 else z e = 1 ∨ z e = -1)
    (limits : ∀ e, |x e| ≤ 2 * (c e : ℤ)) (e : E G) :
    2 * roundArc x z e = x e + z e ∧ |roundArc x z e| ≤ (c e : ℤ) := by
  have hz := odd e
  have hc := abs_le.mp (limits e)
  unfold roundArc
  by_cases h : x e % 2 = 0
  · rw [if_pos h] at hz
    rw [hz,abs_le]
    omega
  · rw [if_neg h] at hz
    rw [abs_le]
    rcases hz with hz | hz <;> rw [hz] <;> omega

theorem roundArc_valid {x z : E G → ℤ} {c : E G → ℕ}
    (odd : ∀ e, if x e % 2 = 0 then z e = 0 else z e = 1 ∨ z e = -1)
    (limits : ∀ e, |x e| ≤ 2 * (c e : ℤ))
    (bx : ∀ v, (∀ t, v ≠ G.terminal t) → arcDivergence G x v = 0)
    (bz : ∀ v, (∀ t, v ≠ G.terminal t) → arcDivergence G z v = 0) :
    ArcFeasible G c (fun e => (roundArc x z e : ℝ)) := by
  have twice := fun e => (roundArc_spec odd limits e).1
  constructor
  · apply (conserved_int_iff _).2
    intro v hv
    have bal : 2 * arcDivergence G (roundArc x z) v = arcDivergence G x v + arcDivergence G z v := by
      simp only [arcDivergence,Multiflow.ThreeTerminal.divergence,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hl : (G.edge e).1 = v <;> by_cases hr : (G.edge e).2 = v <;>
        simp [hl,hr,twice]
      omega
    rw [bx v hv,bz v hv] at bal
    omega
  · intro e
    change |(roundArc x z e : ℝ)| ≤ (c e : ℝ)
    exact_mod_cast (roundArc_spec odd limits e).2

end Multiflow.DoubleClique.LineFlow
