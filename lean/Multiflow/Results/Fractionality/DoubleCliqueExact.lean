import Multiflow.Center.Configuration.DoubleCliqueCenterSpectrum
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! The exact weighted metric spectrum for all nonempty terminal parts,
and its prescribed-demand double-triangle specialization. -/
namespace Multiflow.DoubleClique
open Island

/-- The least positive grid denominators of the weighted multiflow
problem on inner-Eulerian and unrestricted integer-capacity networks. -/
theorem exact_spectrum (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_pinned_duality (fun _ hk G => pinned_minmax G (by omega) (by omega)) n m hn hm

private theorem enlarge_grid {n m d k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}
    (h : d∣k) (opt : GridOpt G c d) : GridOpt G c k := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨F,maximum,grid⟩ := opt
  refine ⟨F,maximum,fun a ha => ?_⟩
  obtain ⟨z,hz⟩ := grid a ha
  exact ⟨q*z,by push_cast; rw [mul_comm (d:ℝ),mul_assoc,hz]⟩

/-- For each positive denominator, decide whether its grid works on
all networks by divisibility, in both parity regimes. -/
theorem grid_spectrum (n m : ℕ) (hn : 0<n) (hm : 0<m) (k : ℕ) (_hk : 0<k) :
    (EulerBound n m k ↔ (denominators n m).1∣k) ∧
    (GeneralBound n m k ↔ (denominators n m).2∣k) := by
  have least := exact_spectrum n m hn hm
  have forward :
      (EulerBound n m k → (denominators n m).1∣k) ∧
      (GeneralBound n m k → (denominators n m).2∣k) := by
    unfold denominators
    split_ifs with short small
    · simp
    · refine ⟨fun _ => one_dvd _,?_⟩
      intro h
      by_cases left : n=1
      · exact SmallStar.general_lower (general_mono (by omega) (by omega) h)
      by_cases right : m=1
      · exact SmallStar.general_lower (general_mono (by omega) (by omega) (generalBound_swap h))
      exact SmallBridge.general_lower (general_mono (by omega) (by omega) h)
    · exact large_obstructions (by omega) (by omega)
  exact ⟨⟨forward.1,fun h G c eu => enlarge_grid h (least.1.1.2 G c eu)⟩,
    ⟨forward.2,fun h G c => enlarge_grid h (least.2.1.2 G c)⟩⟩

/-- The six prescribed demands admit a half-grid routing under joint
Euler parity, and a quarter-grid routing for arbitrary integer data. -/
theorem fixed_triangle_bounds : DoubleTriangleExistence ∧ FixedTriangleBound 4 := by
  have entry := exact_spectrum 3 3 (by decide) (by decide)
  exact ⟨Triangle.problem51_of_exact_spectrum entry,fun _ feas => Triangle.quarter_of_spectrum entry.2.1.2 feas⟩

theorem fixed_triangle_exact_of_lower (lower : FixedTriangleLower) :
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 :=
  ⟨fixedTriangle_joint_exact lower fixed_triangle_bounds.1, fixedTriangle_exact lower fixed_triangle_bounds.2⟩

end Multiflow.DoubleClique
