import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichDebit
import Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedEmptyRates

/-! Uniform root coefficients for both the terminal leaf and the two
rich bridge shores. Only the logarithmic factor uses the root size. -/
namespace Multiflow.DoubleClique.Island.RoundedLeafWork
open BridgeTreeCredit MixedTreeCredit CompressedEmpty

def queryCoefficient := (100000000128*2048)*1200^2*35*(1+Nat.clog 2 1200)^6

def leafCoefficient := 768001*queryCoefficient

theorem rate_mono {u s : ℕ} (fit : u≤s) : rate u≤rate s :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit 2))
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt fit) 1))
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 fit) 1) 6)

theorem search_price (s : ℕ) : ForkTagPhases.rate s≤rate s := by
  let l := 1+Nat.clog 2 s
  have h := Nat.mul_le_mul (show 1280000000≤100000000128*2048 by decide)
    (Nat.pow_le_pow_right (show 0<l by dsimp [l]; omega) (by decide : 4≤6))
  exact (Nat.mul_le_mul_left (s^2*(s.sqrt+1)) h).trans_eq (by dsimp [l,rate]; ring)

theorem query_rate {b B : ℕ} (fits : b+1≤B) :
    rate (leafScope b) ≤ queryCoefficient*(1+Nat.clog 2 B)^6*localPrice b := by
  let d := b+1
  let s := leafScope b
  have logs : 1+Nat.clog 2 s ≤ (1+Nat.clog 2 1200)*(1+Nat.clog 2 B) := scaled_log 1200 fits
  have root : s.sqrt+1≤35*(d.sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    calc s ≤ 1225*d := by dsimp [s,d,leafScope];omega
         _ < 1225*(d.sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' d) (by decide)
         _ = _ := by ring
  have p := Nat.mul_le_mul (Nat.mul_le_mul_left ((100000000128*2048)*s^2) root)
    (Nat.pow_le_pow_left logs 6)
  exact p.trans_eq (by dsimp only [s,leafScope,queryCoefficient,localPrice,d];ring)

/-- Six possible rounded gate comparisons and the original physical score and bank setup. -/
theorem bridge_local_price {n m b B : ℕ} (G : Network n m) (room : 1+G.nV+G.nE≤20*(b+1)) (top : b+1≤B) :
    (G.nV*(n+m)+48*G.nE+4)+(BridgeFastStep.assemblyPrice G+6*(rate (1+G.nV+G.nE)+1))≤
      (10*queryCoefficient*(1+Nat.clog 2 B)^6)*localPrice b := by
  let s := 1+G.nV+G.nE
  have v : G.nV≤s := by dsimp [s];omega
  have e : G.nE≤s := by dsimp [s];omega
  have tags : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have names : n+m+1≤s := by dsimp [s];omega
  have p : 0<s := by dsimp [s];omega
  have sq : s≤s^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right s p
  have vt : G.nV*(n+m)≤s^2 := by simpa [pow_two] using Nat.mul_le_mul v (tags.trans v)
  have et : G.nE*(n+m+1)≤s^2 := by simpa [pow_two] using Nat.mul_le_mul e names
  have setup : G.nV*(n+m)+48*G.nE+4+BridgeFastStep.assemblyPrice G+6≤256*s^2 := by
    unfold BridgeFastStep.assemblyPrice
    change _+ (128*s^2+_+_)+6≤_
    nlinarith only [vt,et,p,e,names,sq]
  have fixed := setup.trans (square_le_rate s)
  have fee := (rate_mono (show s≤leafScope b by dsimp only [s,leafScope];omega)).trans (query_rate top)
  change _ + (BridgeFastStep.assemblyPrice G+6*(rate s+1))≤_
  nlinarith only [fixed,fee,Nat.zero_le (rate s)]

theorem total_leaf {b B ops : ℕ} (fits : b+1≤B)
    (h : ops≤(1+640*leafScope b)*rate (leafScope b)) :
    ops≤(leafCoefficient*(1+Nat.clog 2 B)^6)*(b+1)*localPrice b := by
  have k : 1+640*leafScope b≤768001*(b+1) := by unfold leafScope;omega
  exact h.trans ((Nat.mul_le_mul k (query_rate fits)).trans_eq (by unfold leafCoefficient;ring))

end Multiflow.DoubleClique.Island.RoundedLeafWork

namespace Multiflow.DoubleClique.Island.MixedTreeCredit

def roundedRichCoefficient := RoundedRichBridge.rateConstant*(1+Nat.clog 2 564)^6

theorem roundedRichFactor_at {b B : ℕ} (size : b+1≤B) :
    roundedRichFactor b≤roundedRichCoefficient*(1+Nat.clog 2 B)^6 := by
  have s : BridgeRichCompact.squareScope b≤564*(b+1) := by unfold BridgeRichCompact.squareScope;omega
  have h := (Nat.add_le_add_left (Nat.clog_mono_right 2 s) 1).trans (scaled_log 564 size)
  unfold roundedRichFactor roundedRichCoefficient
  apply (Nat.mul_le_mul_left RoundedRichBridge.rateConstant (Nat.pow_le_pow_left h 6)).trans_eq
  rw [mul_pow, Nat.mul_assoc RoundedRichBridge.rateConstant]

end Multiflow.DoubleClique.Island.MixedTreeCredit
