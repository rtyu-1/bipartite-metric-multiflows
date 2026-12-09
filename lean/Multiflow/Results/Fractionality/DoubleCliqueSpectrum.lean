import Multiflow.Model.TerminalMetrics.DoubleCliquePadding
import Multiflow.Results.Fractionality.DoubleCliqueScaling
import Multiflow.Results.Fractionality.DoubleCliqueSharpness

/-! Least *positive* universal path-weight denominators. The hypotheses of
the assembly theorem below are explicit so that its status can be read off
from its Lean type. -/
namespace Multiflow.DoubleClique

def denominators (n m : ℕ) : ℕ × ℕ :=
  if n + m ≤ 3 then (1, 1) else if min n m ≤ 2 then (1, 2) else (2, 4)

def ExactSpectrum (n m : ℕ) (d : ℕ × ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ EulerBound n m k} d.1 ∧
  IsLeast {k : ℕ | 0 < k ∧ GeneralBound n m k} d.2

theorem general_mono {i j n m k : ℕ} (hi : i ≤ n) (hj : j ≤ m)
    (h : GeneralBound n m k) : GeneralBound i j k := by
  have left {a b c : ℕ} (hab : a ≤ b) : GeneralBound b c k → GeneralBound a c k := by
    induction hab with
    | refl => exact id
    | step _ ih => exact fun top => ih (generalBound_of_addLeft top)
  exact generalBound_swap (left hj (generalBound_swap (left hi h)))

theorem euler_mono {i j n m k : ℕ} (hi : i ≤ n) (hj : j ≤ m)
    (h : EulerBound n m k) : EulerBound i j k := by
  have left {a b c : ℕ} (hab : a ≤ b) : EulerBound b c k → EulerBound a c k := by
    induction hab with
    | refl => exact id
    | step _ ih => exact fun top => ih (eulerBound_of_addLeft top)
  exact eulerBound_swap (left hj (eulerBound_swap (left hi h)))

/-- The same nine-edge supply tree rules out *every* incompatible grid,
including thirds, after adding isolated terminals to either part. -/
theorem large_obstructions {n m k : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (EulerBound n m k → 2 ∣ k) ∧ (GeneralBound n m k → 4 ∣ k) :=
  ⟨fun h => NineEdge.euler_lower k (euler_mono hn hm h),
   fun h => NineEdge.general_lower k (general_mono hn hm h)⟩

theorem large_exact_of_half {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (half : EulerBound n m 2) : ExactSpectrum n m (2,4) := by
  constructor
  · refine ⟨⟨by decide,half⟩,?_⟩
    intro k hk
    exact Nat.le_of_dvd hk.1 ((large_obstructions hn hm).1 hk.2)
  · refine ⟨⟨by decide,quarter_of_euler_half half⟩,?_⟩
    intro k hk
    exact Nat.le_of_dvd hk.1 ((large_obstructions hn hm).2 hk.2)

/-- Only the two small physical base cases can be needed to exclude the
integral grid throughout the middle row. -/
theorem middle_nonintegral
    (star : ¬ GeneralBound 1 3 1) (bridge : ¬ GeneralBound 2 2 1)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (size : 3 < n + m) :
    ¬ GeneralBound n m 1 := by
  intro h
  by_cases left : n = 1
  · exact star (general_mono (by omega) (by omega) h)
  by_cases right : m = 1
  · exact star (general_mono (by omega) (by omega) (generalBound_swap h))
  exact bridge (general_mono (by omega) (by omega) h)

/-- Assemble the three rows. The genuinely new large-side existence theorem
is a hypothesis here. The small upper inputs are the integral K₂,r Euler
theorem and the integral three-terminal line-metric problem. -/
theorem spectrum_of_upper_and_small_witnesses
    (two : ∀ r, 1 ≤ r → EulerBound 2 r 1) (line : GeneralBound 1 2 1)
    (large : ∀ n m, 3 ≤ n → 3 ≤ m → EulerBound n m 2)
    (star : ¬ GeneralBound 1 3 1) (bridge : ¬ GeneralBound 2 2 1)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : ExactSpectrum n m (denominators n m) := by
  unfold denominators
  split_ifs with short small
  · have top : GeneralBound n m 1 := by
      by_cases h : n = 1
      · exact general_mono (by omega) (by omega) line
      · exact generalBound_swap (general_mono (by omega) (by omega) line)
    exact ⟨⟨⟨by decide, fun G c _ => top G c⟩, fun _ hk => hk.1⟩,
      ⟨⟨by decide,top⟩, fun _ hk => hk.1⟩⟩
  · have eu := small_eulerBound_of_two two hn hm small
    refine ⟨⟨⟨by decide,eu⟩,fun _ hk => hk.1⟩,⟨⟨by decide,generalBound_of_eulerBound eu⟩,?_⟩⟩
    intro k hk
    have excluded := middle_nonintegral star bridge hn hm (by omega)
    have ne : k ≠ 1 := fun e => excluded (e ▸ hk.2)
    change 2 ≤ k
    have := hk.1
    omega
  · exact large_exact_of_half (by omega) (by omega) (large n m (by omega) (by omega))

end Multiflow.DoubleClique
