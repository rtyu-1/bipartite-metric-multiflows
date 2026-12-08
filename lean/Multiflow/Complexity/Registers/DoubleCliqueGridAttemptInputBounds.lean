import Multiflow.Complexity.Registers.DoubleCliqueGridAttemptExecution
import Multiflow.Complexity.Registers.DoubleCliqueGridReadBits
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! At the first grid conversion in the rounded original solver, bound every
operand and result of the actual recorded conversion by the physical input. -/
namespace Multiflow.DoubleClique.GridAttemptExecution

open CompactTightSystem
open private parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
open private repair_shape fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {n m : ℕ} {G : Network n m}

private theorem weight_exponent (c : Fin G.nE → ℕ) (L : ℕ)
    (bits : L≤(Finset.univ.sup c).size+1) :
    CompactRecoveryBits.weightBits (rowCount G) (colCount G) L + 2 ≤
      22000*(InputPolynomial.input G c)^4 := by
  let S := InputPolynomial.input G c
  have dims := repair_shape G c 0 L (Nat.zero_le _) bits
  change 1+rowCount G+colCount G+L≤101*S^2 at dims
  have pos : 1≤S := by unfold S InputPolynomial.input; omega
  have square : 1≤S^2 := one_le_pow₀ pos
  have fourth : 1≤S^4 := one_le_pow₀ pos
  have product := Nat.mul_le_mul
    (show rowCount G+colCount G+L+2≤102*S^2 by omega)
    (show 2*colCount G+3≤203*S^2 by omega)
  rw [show 102*S^2*(203*S^2)=20706*S^4 by ring] at product
  change (rowCount G+colCount G+L+2)*(2*colCount G+3)+2≤22000*S^4
  omega

/-- The conversion is performed on the numerator table returned by the same
priced and repaired certificate used by the production solver. -/
def certificateEvents (hn : 0<n) (hm : 0<m) (t : Fin G.nE → ℕ) : List Op :=
  let cert := RoundedOriginalSolver.certificate hn hm t
  events cert.val.pathDen 2 (parsed t cert.val cert.property).value.val

theorem certificate_charge (hn : 0<n) (hm : 0<m) (t : Fin G.nE → ℕ) :
    let cert := RoundedOriginalSolver.certificate hn hm t
    let read := parsed t cert.val cert.property
    let actual := GridReweight.attempt (by decide : 0<2) t cert.val cert.property
    actual.value.map Subtype.val = replay cert.val.pathDen 2 read.value.val ∧
      actual.ops = read.ops + (certificateEvents hn hm t).length :=
  attempt_spec (by decide) t _ _

private theorem certificate_bound (hn : 0<n) (hm : 0<m) (c t : Fin G.nE → ℕ)
    (H : ℕ) (code : H+2 ≤ 22000*(InputPolynomial.input G c)^4)
    (small : let a := RoundedOriginalSolver.certificate hn hm t
      GridReadBits.Registers 2 (2^H) (by decide) t a.val a.property) :
    ∀ op ∈ certificateEvents hn hm t, ∀ z ∈ op.registers,
      z.size ≤ 22000*(InputPolynomial.input G c)^4 := by
  let cert := RoundedOriginalSolver.certificate hn hm t
  let ps := (parsed t cert.val cert.property).value.val
  have fits := events_within ps (by decide : 0<2) (Nat.pow_pos (by decide : 0<2) : 0<2^H)
    small.1 (fun z hz => (small.2.1 z hz).1)
  intro op inOps z hz
  have upper := Op.register_le (fits op inOps) z hz
  refine le_trans ?_ code
  apply Nat.size_le.mpr
  apply upper.trans_lt
  rw [pow_add]
  have pos := Nat.pow_pos (by decide : 0<2) (n:=H)
  omega

/-- Uniform for the Euler entry on the input and the general entry on its
doubled capacity table. The bound includes unsuccessful trials and both
arguments of each comparison; stopped rows generate no events. -/
theorem both_inputs (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE → ℕ)
    (mode : t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) :
    ∀ op ∈ certificateEvents hn hm t, ∀ z ∈ op.registers,
      z.size ≤ 22000*(InputPolynomial.input G c)^4 := by
  rcases mode with h | h <;> subst t
  · exact certificate_bound hn hm c c _ (weight_exponent c (Finset.univ.sup c).size (Nat.le_succ _))
      (GridReadBits.physical_registers hn hm c 2 (by decide))
  · exact certificate_bound hn hm c _ _ (weight_exponent c ((Finset.univ.sup c).size+1) le_rfl)
      (GridReadBits.general_registers hn hm c)

open Island Island.EdgePriceQuery
open private initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private finish_writer_bits from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOriginalSolver
open private int_fits from Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits

/-- The grid replay selects the actual exit from the original solver. On a
miss the returned paths come from the generator writer and its original-input
product bounds apply. On a hit the replayed rows themselves are returned. -/
theorem finish_from_events (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE → ℕ)
    (mode : t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c)
    (solve : ClassifiedOriginal.UnitMethod n m) (even : InnerEuler G t) :
    let cert := RoundedOriginalSolver.certificate hn hm t
    let ps := (parsed t cert.val cert.property).value.val
    let out := (RoundedOriginalSolver.finish solve G t even cert).val
    match replay cert.val.pathDen 2 ps with
    | some rows => out = rows
    | none =>
      let xs := RoundedOriginalSolver.writerAfterMiss solve G t even cert
      out = RawPaths.positiveCounts (xs.map fun v => (v.2.1,v.1*v.2.2)) ∧
        FinalOutputBits.ProductsFit G c xs := by
  let cert := RoundedOriginalSolver.certificate hn hm t
  let actual := GridReweight.attempt (by decide : 0<2) t cert.val cert.property
  have eqn := (certificate_charge hn hm t).1
  dsimp only at eqn ⊢
  rw [←eqn]
  cases h : actual.value with
  | some rows =>
    change (RoundedOriginalSolver.finish solve G t even cert).val = rows.val
    unfold actual at h
    simp only [RoundedOriginalSolver.finish,h]
  | none =>
    have limit (e) : t e≤2*c e := by
      rcases mode with eq | eq <;> rw [eq]
      · omega
      · rw [StrongSparseSpectrum.doubledTable_eq]; rfl
    exact finish_writer_bits solve G t c even limit cert h

/-- The dual prices passed to the fallback are read from the original priced
label. Both integer operands of the rational division, and its reduced
result, have a constant width, independent of the certificate denominator. -/
theorem fallback_price (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    let cert := RoundedOriginalSolver.certificate hn hm c
    let a := initial G cert.val
    let q := (a.lengths e:ℚ) / a.dualDen
    a.lengths e ≤ 4 ∧ a.dualDen = 2 ∧ (q:ℝ) = a.price e ∧ InputPolynomial.numdenWidth q ≤ 4 := by
  obtain ⟨z,feas,nn,eqC,eqB,h,rest⟩ := OriginalRecoveryBits.certificate_recovery hn hm c
  rw [h]
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  change edgeLength f e ≤ 4 ∧ 2 = 2 ∧ _ = _ ∧
    InputPolynomial.numdenWidth ((edgeLength f e:ℚ)/(2:ℚ)) ≤ 4
  have edge := edgeLength_le_four f e
  refine ⟨edge,rfl,rfl,?_⟩
  have x : Multiflow.AlgorithmArithmeticCG.Fits 2 (edgeLength f e:ℚ) := by
    exact_mod_cast int_fits (edgeLength f e:ℤ) 2 (by simpa using (show (edgeLength f e:ℤ)≤4 by exact_mod_cast edge))
  have two : Multiflow.AlgorithmArithmeticCG.Fits 1 (2:ℚ) := by norm_num [Multiflow.AlgorithmArithmeticCG.Fits]
  exact fits_length (x.quotient two)

end Multiflow.DoubleClique.GridAttemptExecution
