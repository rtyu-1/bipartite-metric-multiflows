import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticCone

/-! Heights on the physical pivot. The inverse update grows at most one
bit per step even when all numerator entries are explicitly maintained. -/
namespace Multiflow.Algorithm.ArithmeticCone
open Matrix
variable {p : Nat}

def Height (A : Mat p) (M : ℤ) := ∀ i j,|A i j|≤M

theorem Direction.le (f : Frame p) (w : Direction f) (j : Fin p) : w.W j≤f.d := by
  by_cases h : f.d≤w.W j
  · have low := Nat.mul_le_mul_left (4*p) h
    have high := w.shrink j
    have nowhere := f.positive
    omega
  · omega

theorem Direction.nonempty (f : Frame p) (w : Direction f) : 0<p := by
  obtain ⟨j,_⟩ := w.live
  exact Nat.zero_lt_of_lt j.isLt

theorem ray_height (f : Frame p) (w : Direction f) {M : ℤ} (height : Height f.A M)
    (k : Fin p) : |newRay f w k|≤p*M := by
  have pos : (0:ℤ)<f.d := by exact_mod_cast f.positive
  have term (j : Fin p) : |f.A k j*(w.W j:ℤ)|≤(f.d:ℤ)*M := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),mul_comm]
    exact mul_le_mul (by exact_mod_cast w.le f j) (height k j) (abs_nonneg _) pos.le
  have sum := (Finset.abs_sum_le_sum_abs (fun j=>f.A k j*(w.W j:ℤ)) Finset.univ).trans
    (Finset.sum_le_sum (fun j _=>term j))
  rw [←newRay_eq,abs_mul,abs_of_pos pos] at sum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  exact le_of_mul_le_mul_left (by simpa only [mul_left_comm (f.d:ℤ) (p:ℤ)] using sum :
    (f.d:ℤ)*|newRay f w k|≤(f.d:ℤ)*(p*M)) pos

theorem ray_matrix_height (f : Frame p) (w : Direction f) (i : Fin p) (hi : 0<w.W i)
    {M : ℤ} (np : 0≤M) (height : Height f.A M) : Height (refine f w i hi).A (p*M) := by
  intro a b
  change |(replace f w i) a b|≤_
  by_cases h : b=i
  · subst b;simpa [replace] using ray_height f w height a
  · rw [replace,Matrix.updateCol_ne h]
    have pos : (1:ℤ)≤p := by exact_mod_cast w.nonempty f
    exact (height a b).trans (by simpa using mul_le_mul_of_nonneg_right pos np)

theorem inverse_height (f : Frame p) (w : Direction f) (i : Fin p) (hi : 0<w.W i)
    {M : ℤ} (np : 0≤M) (height : Height f.Z M) : Height (refine f w i hi).Z (2*M) := by
  let child := refine f w i hi
  have rows := inverse_rows f w i hi child.Z child.right
  intro r k
  change |child.Z r k|≤2*M
  by_cases eq : r=i
  · subst r;rw [rows.1];linarith [height i k]
  · have h := abs_sub (w.W i*f.Z r k) (w.W r*f.Z i k)
    have lo : (0:ℤ)<f.d := by exact_mod_cast f.positive
    rw [rows.2 r eq k,abs_mul,abs_of_pos lo] at h
    simp only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at h
    have each (a n : Fin p) : (w.W a:ℤ)*|f.Z n k| ≤ (f.d:ℤ)*M :=
      mul_le_mul (by exact_mod_cast w.le f a) (height n k) (abs_nonneg _) lo.le
    have upper := h.trans (add_le_add (each i r) (each r i))
    apply le_of_mul_le_mul_left (a:=(f.d:ℤ)) _ lo
    linarith

end Multiflow.Algorithm.ArithmeticCone
