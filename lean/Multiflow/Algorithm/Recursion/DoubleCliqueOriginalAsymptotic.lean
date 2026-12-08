import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalUnitRate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Defs

/-! Read the discrete arithmetic certificate as a real nine-halves bound.
The hidden constant is independent of the network, the two terminal arities
and the capacities. Families may vary all three. -/
namespace Multiflow.DoubleClique.ClassifiedOriginal
open Asymptotics
variable {n m : ℕ}

noncomputable def realRate (e N : ℕ) : ℝ :=
  (N:ℝ)^(9/2:ℝ) * (2+Real.logb 2 N)^e

theorem realRate_nonneg (e N : ℕ) (h : 1≤N) : 0≤realRate e N := by
  have hlog := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show (1:ℝ)≤N by exact_mod_cast h)
  unfold realRate; positivity

theorem totalBudget_real (C e : ℕ) (G : Network n m) :
    (totalBudget C e G:ℝ) ≤ (2*(totalCoefficient C e:ℝ)) *
      realRate (max 11 (7+e)) (3+G.nV+G.nE) := by
  let N := 3+G.nV+G.nE
  let k := max 11 (7+e)
  have hn : 1≤N := by dsimp only [N];omega
  have one : (1:ℝ)≤N := by exact_mod_cast hn
  have pos : (0:ℝ)<N := by linarith
  have hlog := Real.logb_nonneg (by norm_num : (1:ℝ)<2) one
  have ceil : (Nat.clog 2 N:ℝ)≤Real.logb 2 N+1 := by
    rw [←Real.natCeil_logb_natCast]
    exact (Nat.ceil_lt_add_one hlog).le
  have logs : (1+(Nat.clog 2 N:ℝ))^k≤(2+Real.logb 2 N)^k :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have s := Real.nat_sqrt_le_real_sqrt (a:=N)
  have u : 1≤Real.sqrt (N:ℝ) := by simpa using Real.sqrt_le_sqrt one
  have sq : ((N.sqrt:ℝ)+1)≤2*Real.sqrt (N:ℝ) := by linarith
  have power : (N:ℝ)^4*Real.sqrt N=(N:ℝ)^(9/2:ℝ) := by
    calc
      _ = (N:ℝ)^((4:ℕ):ℝ)*(N:ℝ)^(1/2:ℝ) := by rw [Real.rpow_natCast,Real.sqrt_eq_rpow]
      _ = _ := by rw [←Real.rpow_add pos];norm_num
  have both := mul_le_mul (mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤(N:ℝ)^4 by positivity)) logs
    (by positivity) (by positivity)
  change ((totalCoefficient C e*(N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^k):ℕ):ℝ) ≤
    (2*(totalCoefficient C e:ℝ))*realRate k N
  push_cast
  unfold realRate
  rw [←power]
  convert mul_le_mul_of_nonneg_left both (show (0:ℝ)≤totalCoefficient C e by positivity) using 1
  ring

/-- A uniform result for every indexed family of measured original inputs. -/
theorem nineHalves_isBigO {ι : Type*} (filter : Filter ι) (N ops : ι→ℕ) (A e : ℕ)
    (size : ∀i,1≤N i) (paid : ∀i,(ops i:ℝ)≤(A:ℝ)*realRate e (N i)) :
    (fun i => (ops i:ℝ)) =O[filter] (fun i => realRate e (N i)) := by
  apply Asymptotics.isBigO_of_le' filter (c:=(A:ℝ))
  intro i
  simpa only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤ops i by positivity),abs_of_nonneg (realRate_nonneg e (N i) (size i))] using paid i

/-- One uniform constant for the original solver on any family of graphs,
including families with different terminal arities and arbitrary capacities. -/
theorem generalWith_isBigO {ι : Type*} (filter : Filter ι) (n m : ι→ℕ)
    (hn : ∀ i,0<n i) (hm : ∀ i,0<m i) (solve : ∀ i,UnitMethod (n i) (m i))
    (C e : ℕ) (bound : ∀ i,UnitBound (solve i) C e)
    (G : ∀ i,Network (n i) (m i)) (c : ∀ i,Fin (G i).nE→ℕ) :
    (fun i => ((generalWith (solve i) (G i) (c i)).toCharges.ops:ℝ)) =O[filter]
      (fun i => realRate (max 11 (7+e)) (3+(G i).nV+(G i).nE)) := by
  apply nineHalves_isBigO filter _ _ (2*totalCoefficient C e) _ (fun _ => by omega)
  intro i
  have run := generalWith_total (hn i) (hm i) (solve i) (bound i) (G i) (c i)
  have cost : ((generalWith (solve i) (G i) (c i)).toCharges.ops:ℝ)≤totalBudget C e (G i) := by exact_mod_cast run
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using cost.trans (totalBudget_real C e (G i))

end Multiflow.DoubleClique.ClassifiedOriginal
