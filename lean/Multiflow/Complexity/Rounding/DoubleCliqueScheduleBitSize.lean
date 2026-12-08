import Multiflow.Optimization.Pricing.DoubleCliqueSparseGap
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size

/-! Bit growth of the objective parameter during the two exact sparse Newton phases. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.Schedule
open Multiflow.AlgorithmArithmeticSparse
open Newton.Schedule (Phase State block block_pos rate change factor)

/-- Reducing an integral fraction never increases either stored magnitude. -/
private theorem divInt_magnitudes (z : ℤ) (d : ℕ) (hd : 0 < d) :
    (Rat.divInt z d).num.natAbs ≤ z.natAbs ∧ (Rat.divInt z d).den ≤ d := by
  constructor
  · by_cases hz : z = 0
    · simp [hz]
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ (by exact_mod_cast hd.ne')) hz
  · exact Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _))

private theorem factor_magnitudes (phase : Phase) (k : ℕ) :
    (factor phase k).num.natAbs ≤ block k + 1 ∧ (factor phase k).den ≤ block k := by
  let b := block k
  have hb : 0 < b := block_pos k
  have hq : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  cases phase with
  | grow =>
    have repr : factor .grow k = Rat.divInt ((b:ℤ)+1) b := by
      simp only [factor,change,rate,Rat.divInt_eq_div,Int.cast_add,Int.cast_natCast,Int.cast_one]
      change 1 + 1 / (b:ℚ) = ((b:ℚ)+1)/b
      field_simp
    rw [repr]
    change (Rat.divInt (((b+1:ℕ):ℤ)) b).num.natAbs ≤ b+1 ∧ _
    simpa only [Int.natAbs_natCast] using divInt_magnitudes (((b+1:ℕ):ℤ)) b hb
  | decay =>
    have repr : factor .decay k = Rat.divInt (((b-1:ℕ):ℤ)) b := by
      simp only [factor,change,rate,Rat.divInt_eq_div,Int.cast_natCast]
      change 1 + -(1 / (b:ℚ)) = ((b-1:ℕ):ℚ) / b
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      field_simp
      ring
    rw [repr]
    obtain ⟨hn,hd⟩ := divInt_magnitudes ((b-1:ℕ):ℤ) b hb
    have hn' : (Rat.divInt (((b-1:ℕ):ℤ)) b).num.natAbs ≤ b-1 := by simpa only [Int.natAbs_natCast] using hn
    exact ⟨hn'.trans (by omega : b-1 ≤ b+1),hd⟩

private theorem power_mul_magnitudes (r q : ℚ) (i : ℕ) :
    (r^i*q).num.natAbs ≤ r.num.natAbs^i*q.num.natAbs ∧
    (r^i*q).den ≤ r.den^i*q.den := by
  have repr : r^i*q = Rat.divInt (r.num^i*q.num) (r.den^i*q.den : ℕ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    calc
      r^i*q = ((r.num:ℚ)/r.den)^i*((q.num:ℚ)/q.den) := by rw [Rat.num_div_den,Rat.num_div_den]
      _ = _ := by rw [div_pow,div_mul_div_comm]
  rw [repr]
  simpa only [Int.natAbs_mul, Int.natAbs_pow] using
    divInt_magnitudes (r.num ^ i*q.num) (r.den ^ i*q.den) (Nat.mul_pos (Nat.pow_pos r.den_pos) q.den_pos)

/-- After any number of steps in either phase, the numerator and denominator
of each objective coordinate grow by at most the height of the initial
coordinate plus the bit length of the block size plus one per step.
The bound depends on the public block size and has no hypothesis on x. -/
theorem run_objective_bits {p q : ℕ} (G : Network p q) (phase : Phase)
    (s : State (dim G)) (i : ℕ) (j : Fin (dim G)) :
    let k := (rows G).length
    let a := s.2[j.val]
    let y := (run G (factor phase k) s i).value.2[j.val]
    let L := max a.num.natAbs.size a.den.size
    let B := i * (block k + 1).size + L
    y.num.natAbs.size ≤ B + 1 ∧ y.den.size ≤ B + 1 := by
  let k := (rows G).length
  let f := factor phase k
  let a := s.2[j.val]
  let L := max a.num.natAbs.size a.den.size
  let F := (block k + 1).size
  have bound : ∀ t : ℕ, t.size ≤ L → t ≤ 2^L := fun t ht =>
    (Nat.size_le.mp ht).le
  obtain ⟨fn,fd⟩ := factor_magnitudes phase k
  have hn : f.num.natAbs ≤ 2^F := fn.trans (Nat.lt_size_self _).le
  have hd : f.den ≤ 2^F := fd.trans ((Nat.le_succ _).trans (Nat.lt_size_self _).le)
  have an := bound a.num.natAbs (le_max_left _ _)
  have ad := bound a.den (le_max_right _ _)
  obtain ⟨un,ud⟩ := power_mul_magnitudes f a i
  have expand : (2^F)^i*2^L = 2^(i*F+L) := by rw [←pow_mul,Nat.mul_comm F i,pow_add]
  have un' := Nat.size_le_size (un.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hn i) an).trans_eq expand))
  have ud' := Nat.size_le_size (ud.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hd i) ad).trans_eq expand))
  simp only [Nat.size_pow] at un' ud'
  have eqn : (run G f s i).value.2[j.val] = f^i*a := by
    rw [run_objective]
    simp [Newton.scale,a]
  change ((run G f s i).value.2[j.val]).num.natAbs.size ≤ _ ∧
    ((run G f s i).value.2[j.val]).den.size ≤ _
  rw [eqn]
  exact ⟨un', ud'⟩


/-- Bit length of a rational coordinate given in reduced form. A separate
sign bit suffices for a signed numerator. -/
def coordinateBits (a : ℚ) : ℕ := max a.num.natAbs.size a.den.size

private theorem coordinateBits_mul (a b : ℚ) :
    coordinateBits (a*b) ≤ coordinateBits a + coordinateBits b := by
  have bounds (q : ℚ) :
      q.num.natAbs < 2^(coordinateBits q) ∧ q.den < 2^(coordinateBits q) := by
    exact ⟨Nat.size_le.mp (le_max_left _ _), Nat.size_le.mp (le_max_right _ _)⟩
  obtain ⟨an,ad⟩ := bounds a
  obtain ⟨bn,bd⟩ := bounds b
  obtain ⟨hn,hd⟩ := power_mul_magnitudes a b 1
  simp only [pow_one] at hn hd
  apply max_le
  · apply Nat.size_le.mpr
    rw [pow_add]
    exact lt_of_le_of_lt hn (Nat.mul_lt_mul_of_lt_of_lt an bn)
  · apply Nat.size_le.mpr
    rw [pow_add]
    exact lt_of_le_of_lt hd (Nat.mul_lt_mul_of_lt_of_lt ad bd)

/-- In the actual pricing call, both the starting scalar and the supplied
objective coordinate are accounted for separately. Every prefix up to the
final iteration is covered by the very same upper bound. -/
theorem pricePhase_prefix_objective_bits {p q : ℕ} (G : Network p q)
    (c x : Vec (dim G)) (t₀ : ℚ) (i : ℕ) (j : Fin (dim G))
    (hi : i ≤ Newton.Schedule.steps (rows G).length (4*((rows G).length+1:ℚ)/t₀)) :
    let k := (rows G).length
    let iterations := Newton.Schedule.steps k (4*((k:ℚ)+1)/t₀)
    let y := (run G (factor .grow k) (x, Newton.scale t₀ c) i).value.2[j.val]
    coordinateBits y ≤
      iterations * (block k+1).size + (coordinateBits t₀ + coordinateBits c[j.val]) + 1 := by
  let k := (rows G).length
  let y := (run G (factor .grow k) (x, Newton.scale t₀ c) i).value.2[j.val]
  obtain ⟨hn,hd⟩ := run_objective_bits G .grow (x, Newton.scale t₀ c) i j
  have h : coordinateBits y ≤ i * (block k+1).size + coordinateBits (t₀*c[j.val]) + 1 := by
    unfold coordinateBits
    apply max_le
    · simpa only [k, y, Newton.scale, Vector.getElem_ofFn] using hn
    · simpa only [k, y, Newton.scale, Vector.getElem_ofFn] using hd
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_right _ hi) (coordinateBits_mul t₀ c[j.val])) _)

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.Schedule
