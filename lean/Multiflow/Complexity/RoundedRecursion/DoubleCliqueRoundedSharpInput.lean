import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds
import Multiflow.Complexity.Pricing.DoubleCliquePricingRunWrites
import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity

/-! Transport scalar and capacity-frame bounds through each original-edge
view of the sharp small-arity constructor. A transposition preserves physical
sizes, and adjoining the second pole adds one isolated vertex. -/
namespace Multiflow.DoubleClique.RoundedSharpInput

variable {n m a b : ℕ} {G : Network n m}

/-- The four possible original-edge views used to bring a small part to the
left before the two-pole constructor. Capacities keep their original indexing. -/
inductive View (G : Network n m) (d : Fin G.nE→ℕ) :
    {a b : ℕ} → (H : Network a b) → (Fin H.nE→ℕ) → Prop where
  | direct : View G d G d
  | left : View G d (addLeft G).network d
  | swapped : View G d (swapParts G).network d
  | swappedLeft : View G d (addLeft (swapParts G).network).network d

theorem View.doubled {t : Fin G.nE→ℕ} {H : Network a b} {d : Fin H.nE→ℕ}
    (v : View G t H d) : View G (doubleCapacity (G:=G) t) H (doubleCapacity (G:=H) d) := by
  cases v
  exacts [View.direct,View.left,View.swapped,View.swappedLeft]

theorem input_size {c t : Fin G.nE→ℕ} {H : Network a b} {d : Fin H.nE→ℕ}
    (source : View G t H d) (mode : t=c ∨ t=doubleCapacity (G:=G) c) :
    InputPolynomial.input H d≤2*InputPolynomial.input G c := by
  have extra : InputPolynomial.input H d≤InputPolynomial.input G t+1 := by
    cases source
    all_goals dsimp only [InputPolynomial.input,addLeft,swapParts,Padding.network]; omega
  have growth : InputPolynomial.input G t≤InputPolynomial.input G c+1 := by
    rcases mode with rfl | rfl
    · omega
    · have fit := InputPolynomial.doubled_bits (G:=G) c
      rw [StrongSparseSpectrum.doubledTable_eq] at fit
      unfold InputPolynomial.input
      omega
  have lower : 2≤InputPolynomial.input G c := by unfold InputPolynomial.input; omega
  omega

/-- Control of the actual rounded original-network certificate and its
pricing trace, on each input processed before two-pole normalization. -/
structure RawRegisters {H : Network a b} (ha : 0<a) (hb : 0<b) (d : Fin H.nE→ℕ) (W : ℕ) : Prop where
  stages : RoundedRunBounds.Stages ha hb H d W
  prices : ∀ t : Fin H.nE→ℕ, t=d ∨ t=StrongSparseSpectrum.doubledTable (G:=H) d →
    ∀ q∈ProjectionSearchBits.sites ha hb t, PricingRunWrites.Endpoint H (ProjectionQueryBits.queryAt t q.rays) W

theorem RawRegisters.mono {H : Network a b} {ha : 0<a} {hb : 0<b} {d : Fin H.nE→ℕ} {W U : ℕ}
    (reg : RawRegisters ha hb d W) (h : W≤U) : RawRegisters ha hb d U :=
  ⟨reg.stages.mono h, fun t ht q hit =>
    ⟨(reg.prices t ht q hit).1, fun x hx => ((reg.prices t ht q hit).2 x hx).trans h⟩⟩

theorem raw_original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (c t : Fin G.nE→ℕ),
      t=c ∨ t=doubleCapacity (G:=G) c →
      ∀ {a b : ℕ} (H : Network a b) (d : Fin H.nE→ℕ), View G t H d →
      ∀ (ha : 0<a) (hb : 0<b), RawRegisters ha hb d (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨A,i,st⟩ := RoundedRunBounds.original
  obtain ⟨B,j,read⟩ := PricingRunWrites.original
  let k := i+j
  refine ⟨(A+B)*2^k,k,?_⟩
  intro n m G c t mode a b H d source ha hb
  let L := InputPolynomial.input G c
  let q := InputPolynomial.input H d
  have fits : q≤2*L := input_size source mode
  have pos : 1≤q := by dsimp [q,InputPolynomial.input]; omega
  have widen (coef exp : ℕ) (small : coef≤A+B) (degree : exp≤k) :
      coef*q^exp ≤ ((A+B)*2^k)*L^k := by
    calc
      _ ≤ (A+B)*q^k := Nat.mul_le_mul small (Nat.pow_le_pow_right pos degree)
      _ ≤ (A+B)*(2*L)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits k)
      _ = _ := by rw [mul_pow, mul_assoc]
  have l := widen A i (Nat.le_add_right ..) (by dsimp [k]; omega)
  have r := widen B j (Nat.le_add_left ..) (by dsimp [k]; omega)
  refine ⟨(st ha hb H d).mono l,?_⟩
  intro u h z hit
  obtain ⟨count,values⟩ := (read ha hb H d).1 u h z hit
  exact ⟨count,fun x mem => (values x mem).trans r⟩

end Multiflow.DoubleClique.RoundedSharpInput
