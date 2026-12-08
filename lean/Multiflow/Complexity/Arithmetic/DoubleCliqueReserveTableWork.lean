import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorDenominator
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeRun
import Multiflow.Complexity.Recursion.DoubleCliquePhysicalFrameSetup
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse

/-! Reserve the whole part of every generator path using a single cached
common denominator. The measured Euclidean algorithm charges reductions
on actual integers, independent of the generator multiplicity. -/
namespace Multiflow.DoubleClique.GeneratorCore
open GeneratorAssembly CapacityRays AlgorithmArithmeticSparse RawPaths
variable {n m : ℕ} {G : Network n m}

private theorem modPair {b r : ℕ} (pos : 0<r) (small : r<b) : 2*(b%r)≤b := by
  by_cases half : 2*r≤b
  · have := Nat.mod_lt b pos;omega
  · have once : b%r=b-r := by rw [Nat.mod_eq_sub_mod small.le,Nat.mod_eq_of_lt (by omega : b-r<r)]
    rw [once];omega

private structure GCD (a b : ℕ) where
  value : ℕ
  ops : ℕ
  eq : value=Nat.gcd a b
  bound (h : ℕ) : b<2^h → ops≤6*(h+1)

private theorem mod_gcd (a b : ℕ) : Nat.gcd a b=Nat.gcd b (a%b) :=
  (Nat.gcd_comm a b).trans ((Nat.gcd_rec b a).trans (Nat.gcd_comm _ _))

private theorem extendCost (work h : ℕ) (fit : work≤6*(h+1)) : 4+work≤6*(h+1+1) := by omega

/-- Two consecutive reductions halve the second operand. Each nonterminal
call performs two remainders and two zero tests. -/
private def gcdWork (a b : ℕ) : GCD a b := by
  if stop : b=0 then
    exact ⟨a,1,by simp [stop],by intro h _;omega⟩
  else
    let r := a%b
    have small : r<b := Nat.mod_lt _ (by omega)
    if done_ : r=0 then
      exact ⟨b,3,by rw [mod_gcd];simp [←show r=a%b from rfl,done_],by intro h _;omega⟩
    else
      let z := b%r
      have shrink : 2*z≤b := modPair (by omega) small
      have drop : z<b := (Nat.mod_lt _ (by omega : 0<r)).trans small
      let tail := gcdWork r z
      refine ⟨tail.value,4+tail.ops,tail.eq.trans ((mod_gcd a b).trans (mod_gcd b r)).symm,?_⟩
      intro h fit
      cases h with
      | zero => simp only [pow_zero] at fit;omega
      | succ h =>
        rw [pow_succ] at fit
        have halved : z<2^h := by omega
        exact extendCost _ h (tail.bound h halved)
termination_by b
decreasing_by all_goals exact drop

structure DenReport (rows : List (Route G × ℚ)) where
  den : ℕ
  ops : ℕ
  exactDen : den=commonDen rows
  bound (h : ℕ) : commonDen rows≤2^h → ops≤(rows.length+1)*(16+6*h)

/-- Accumulate the lcm once and preserve the canonical value on every
list, including the empty list and repeated denominators. -/
def denReport : (rows : List (Route G × ℚ)) → DenReport rows
  | [] => ⟨1,1,rfl,by intro h _;simp only [List.length_nil,zero_add,one_mul];omega⟩
  | a::xs => by
    let rest := denReport xs
    let d := gcdWork rest.den a.2.den
    let next := a.2.den*rest.den/d.value
    refine ⟨next,rest.ops+d.ops+3,?_,?_⟩
    · simp only [next,d.eq,rest.exactDen,commonDen,Nat.lcm,Nat.gcd_comm]
    · intro h fit
      have all : 0<commonDen (a::xs) := commonDen_pos _
      have aFit : a.2.den≤commonDen (a::xs) := Nat.le_of_dvd all (Nat.dvd_lcm_left ..)
      have outFit : commonDen xs≤commonDen (a::xs) := Nat.le_of_dvd all (Nat.dvd_lcm_right ..)
      have wide : a.2.den<2^(h+1) := by rw [pow_succ];have := Nat.two_pow_pos h;omega
      have partialCost := rest.bound h (outFit.trans fit)
      have gcdCost := d.bound (h+1) wide
      simp only [List.length_cons]
      nlinarith only [gcdCost,partialCost]

structure ReserveTable (g : Piece G l) (k : ℕ) where
  den : ℕ
  rows : Counts G
  whole : Counts G
  tails : Counts G
  reserved : Counts G
  tailReward : ℕ
  ops : ℕ
  den_eq : den=g.den
  rows_eq : rows=g.paths
  whole_eq : whole=ReserveCore.whole g.den g.paths
  tails_eq : tails=ReserveCore.tails g.den g.paths
  reserved_eq : reserved=multiply k (ReserveCore.whole g.den g.paths)
  reward_eq : tailReward=rewardUnits (ReserveCore.tails g.den g.paths)

structure PathTotals (G : Network n m) where
  rows : Counts G
  whole : Counts G
  tails : Counts G
  reserved : Counts G
  reward : ℕ
  ops : ℕ

def splitPaths (den k : ℕ) : List (Route G × ℚ) → PathTotals G
  | [] => ⟨[],[],[],[],0,1⟩
  | (p,w)::xs =>
    let tail := splitPaths den k xs
    let units := w.num.natAbs*(den/w.den)
    let z := units/den
    let rem := units%den
    ⟨(p,units)::tail.rows,(p,z)::tail.whole,(p,rem)::tail.tails,(p,k*z)::tail.reserved,
      dist p.src p.dst*rem+tail.reward,12+tail.ops⟩

theorem splitPaths_spec (den k : ℕ) (xs : List (Route G × ℚ)) :
    let p := splitPaths den k xs
    let rows := xs.map fun a => (a.1,a.2.num.natAbs*(den/a.2.den))
    p.rows=rows ∧ p.whole=ReserveCore.whole den rows ∧ p.tails=ReserveCore.tails den rows ∧
      p.reserved=multiply k (ReserveCore.whole den rows) ∧ p.reward=rewardUnits (ReserveCore.tails den rows) ∧
      p.ops=12*xs.length+1 := by
  induction xs with
  | nil => simp [splitPaths,multiply,rewardUnits,ReserveCore.whole,ReserveCore.tails]
  | cons a xs ih =>
    obtain ⟨p,w⟩ := a
    obtain ⟨a,b,c,d,e,f⟩ := ih
    simp only [splitPaths,List.map_cons,a,List.length_cons,ReserveCore.whole,ReserveCore.tails,multiply,rewardUnits,
      List.sum_cons] at b c d e ⊢
    simp [b,c,d,e,f,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm]
    ring

def reserveTable (g : Piece G l) (k : ℕ) : ReserveTable g k := by
  let rs := rationalStock g.rays
  let r := denReport rs
  let out := splitPaths r.den k rs
  have spec := splitPaths_spec r.den k rs
  have a := spec.1
  have b := spec.2.1
  have c := spec.2.2.1
  have d := spec.2.2.2.1
  have e := spec.2.2.2.2.1
  have de : r.den=g.den := r.exactDen
  have eq : (rs.map fun a => (a.1,a.2.num.natAbs*(r.den/a.2.den)))=g.paths := by rw [de];rfl
  refine ⟨r.den,out.rows,out.whole,out.tails,out.reserved,out.reward,r.ops+out.ops+4*(g.rays.length+1),
    de,a.trans eq,?_,?_,?_,?_⟩
  · rw [←de,←eq];exact b
  · rw [←de,←eq];exact c
  · rw [←de,←eq];exact d
  · rw [←de,←eq];exact e

theorem reserveTable_work (g : Piece G l) (k h : ℕ) (height : g.den≤2^h) :
    (reserveTable g k).ops≤(G.nE+1)*(40+6*h) := by
  let rs := rationalStock g.rays
  let r := denReport rs
  have len := (stock_count g.rays).trans g.sparse
  change rs.length≤G.nE at len
  have denom := r.bound h height
  obtain ⟨_,_,_,_,_,eq⟩ := splitPaths_spec r.den k rs
  change r.ops+(splitPaths r.den k rs).ops+4*(g.rays.length+1)≤_
  rw [eq]
  have rays := g.sparse
  nlinarith only [denom,rays,len,Nat.mul_le_mul_right h len]

theorem weighted_reserve_work {p : ℕ} {c : Fin G.nE→ℕ} {S : Start G c l p} (w : WeightedPiece S) (k h : ℕ)
    (height : S.f.d≤2^h) : (reserveTable w.piece k).ops≤(G.nE+1)*(40+6*h) := by
  apply reserveTable_work
  rw [w.piece_eq]
  exact (Nat.le_of_dvd S.f.positive (S.generator_den_dvd w.index w.positive)).trans height

end Multiflow.DoubleClique.GeneratorCore

namespace Multiflow.DoubleClique.CapacityReduction
open GeneratorAssembly CapacityRays
open private finishStart price_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction
variable {n m : ℕ} {G : Network n m}

private theorem parsed_modulus (c : Fin G.nE→ℕ) (even : InnerEuler G c) (a : Fractional G)
    (checked : a.check c=true) (rows : Option (Counts G)) (eq : rows=RawPaths.parse G a.paths) :
    (finishStart c even a checked rows eq).value.f.d≤2^(G.nE*(1+Nat.clog 2 G.nE)) := by
  cases rows with
  | none =>
    obtain ⟨ps,yes,_⟩ := OutputCheck.check_primal_dual G c _ _ _ _ checked
    rw [←eq] at yes;contradiction
  | some ps =>
    have cert : Feasible G c (interpret a.pathDen ps) ∧ Admissible G a.price ∧
        value (interpret a.pathDen ps)=dualCost G c a.price := by
      obtain ⟨qs,hq,_,sol⟩ := OutputCheck.check_primal_dual G c _ _ _ _ checked
      rw [←eq] at hq
      obtain rfl := Option.some.inj hq
      simpa only [price_eq] using sol
    let B := (measuredBasis c a.pathDen ps a.price cert.1 cert.2.1 cert.2.2).value
    exact (measuredStart_modulus B even).trans_le (chart_modulus (parityChart G) B)

/-- The modulus controlling every retained denominator uses only input
edge count, including when the original capacities have arbitrarily
large encodings. -/
theorem frameReport_modulus (c : Fin G.nE→ℕ) (even : InnerEuler G c) (a : Fractional G)
    (checked : a.check c=true) :
    (frameReport c even a checked).value.f.d≤2^(G.nE*(1+Nat.clog 2 G.nE)) :=
  parsed_modulus c even a checked _ (RawParseWork.parse_spec G a.paths).1

end Multiflow.DoubleClique.CapacityReduction
