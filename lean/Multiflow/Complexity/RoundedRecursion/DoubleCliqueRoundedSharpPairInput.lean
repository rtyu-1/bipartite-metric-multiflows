import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedSharpInput
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPoleRegisters

/-! Original-input bit widths for both the outer sharp scalar and each seed
or pairing candidate of its normalized integral two-pole generator. -/
namespace Multiflow.DoubleClique.RoundedSharpInput
open Island OptimizedPricing GeneratorChannels GeneratorRootBits
variable {r : ℕ} [NeZero r]

structure TwoPole (H : Network 2 r) (d : Fin H.nE→ℕ) (W : ℕ) : Prop where
  outer : RawRegisters (by decide : 0<2) (NeZero.pos r) d W
  queries : ∀ {l : Fin H.nE→ℝ} (g : GeneratorCore.Piece H l) (adm : Admissible H l)
    (q : SelectorPriceVisits.Query 2 r),
    q∈RoundedTwoPoleUnit.queries (FourGraph H g (unitRows g)) (FourCap H g (unitRows g))
      (piece_four_spec g adm).1 → RoundedTwoPoleUnit.Registers q.1 q.2 W

theorem TwoPole.mono {H : Network 2 r} {d : Fin H.nE→ℕ} {W U : ℕ}
    (h : TwoPole H d W) (fit : W≤U) : TwoPole H d U :=
  ⟨h.outer.mono fit,fun g adm q hit => (h.queries g adm q hit).mono fit⟩

/-- Inserting one tick at a price call whose registers exceed the bound
leaves both the unit's rows and its charged operations unchanged. -/
theorem TwoPole.quiet {G : Network 2 r} {c : Fin G.nE→ℕ} {W : ℕ}
    (h : TwoPole G c W) {l : Fin G.nE→ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    let H := FourGraph G g (unitRows g)
    let d := FourCap G g (unitRows g)
    let normal := (piece_four_spec g adm).1
    RoundedTwoPoleUnit.unit H d normal (RoundedTwoPoleUnit.widthFee W)=RoundedTwoPoleUnit.unit H d normal := by
  let H := FourGraph G g (unitRows g)
  let d := FourCap G g (unitRows g)
  let normal := (piece_four_spec g adm).1
  let mark := RoundedTwoPoleUnit.widthFee (r:=r) W
  have zero : ((RoundedTwoPoleUnit.queries H d normal).map (fun q => mark q.1 q.2)).sum=0 := by
    apply List.sum_eq_zero_iff.mpr
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact if_pos (h.queries g adm q hq)
  obtain ⟨v,w⟩ := RoundedTwoPoleUnit.unit_fee H d normal mark
  rw [zero,Nat.add_zero] at w
  exact (show ∀ {x y : AlgorithmArithmeticSparse.Work (ForkGridPhase.Answer H d 1)},
    x.value=y.value → x.ops=y.ops → x=y from fun {x y} a b => by cases x; cases y; congr) v w

/-- Choose the polynomial before transposition, dummy-pole insertion,
doubling, or formation of any generator's physical unit graph. -/
theorem twoPole_original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (c t : Fin G.nE→ℕ),
      t=c ∨ t=doubleCapacity (G:=G) c →
      ∀ {r : ℕ} [NeZero r] (H : Network 2 r) (d : Fin H.nE→ℕ), View G t H d →
        TwoPole H d (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨A,i,outer⟩ := raw_original
  obtain ⟨B,j,localBounds⟩ := RoundedTwoPoleUnit.generator_registers
  let k := i+j
  refine ⟨(A+B)*2^k,k,?_⟩
  intro n m G c t mode r inst H d source
  let L := InputPolynomial.input G c
  let D := InputPolynomial.input H d
  have fits : D≤2*L := input_size source mode
  have lpos : 1≤L := by dsimp [L,InputPolynomial.input]; omega
  have dpos : 1≤D := by dsimp [D,InputPolynomial.input]; omega
  have widen (coef exp z : ℕ) (small : coef≤A+B) (deg : exp≤k) (pos : 1≤z) (size : z≤2*L) :
      coef*z^exp≤((A+B)*2^k)*L^k := by
    calc
      _ ≤ (A+B)*z^k := Nat.mul_le_mul small (Nat.pow_le_pow_right pos deg)
      _ ≤ (A+B)*(2*L)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size k)
      _ = _ := by rw [mul_pow,mul_assoc]
  refine ⟨(outer G c t mode H d source (by decide) (NeZero.pos r)).mono
    (widen A i L (Nat.le_add_right ..) (by dsimp [k]; omega) lpos (by omega)),?_⟩
  intro l g adm q hit
  exact (localBounds H d g adm q hit).mono
    (widen B j D (Nat.le_add_left ..) (by dsimp [k]; omega) dpos fits)

end Multiflow.DoubleClique.RoundedSharpInput
