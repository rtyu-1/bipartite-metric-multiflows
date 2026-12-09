import Multiflow.Optimization.Pricing.DoubleCliqueSparseInitialization
import Multiflow.Algorithm.PathRecovery.DoubleCliqueSparseWitness

/-! Graph-parameter bounds for the two-phase sparse LP and its physical
minimizer readout. The logarithm of the query capacity appears additively
with the logarithm of the lifted graph size. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget

open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (steps block)
open Barrier (coolingRatio)
open Barrier.Schedule (pricePoint pricePoint_ops)
variable {n m : ℕ}

def graphSize (G : Network n m) : ℕ := (1+k n m)*(1+G.nV+G.nE)

def logFactor (D U : ℕ) : ℕ := 1 + Nat.clog 2 D + Nat.clog 2 (U+1)

def iterations (G : Network n m) (B : ℕ) : ℕ :=
  let r := (rows G).length
  steps r (coolingRatio G) + steps r (4*((r:ℚ)+1)/(1/(B:ℚ)))

private theorem size_bounds (G : Network n m) :
    1 ≤ graphSize G ∧ dim G ≤ graphSize G ∧ (rows G).length ≤ 4*graphSize G := by
  have d : dim G ≤ graphSize G := by dsimp [graphSize,dim]; nlinarith
  have e : k n m * G.nE ≤ graphSize G := by dsimp [graphSize]; nlinarith
  refine ⟨by dsimp [graphSize]; nlinarith,d,?_⟩
  rw [row_count]
  nlinarith only [d,e]

theorem terminal_count (G : Network n m) : n+m ≤ G.nV := by
  simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective

private theorem log_monomial (x D T a b c : ℕ) (h : x ≤ 2^a*D^b*T^c) :
    Nat.clog 2 x ≤ a + b*Nat.clog 2 D + c*Nat.clog 2 T := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
  have d := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) D) b
  have t := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) T) c
  calc
    x ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left (2^a) d) t
    _ = _ := by rw [pow_add,pow_add,Nat.mul_comm b _,Nat.mul_comm c _,pow_mul,pow_mul]

private theorem lifted_sqrt {r D : ℕ} (h : r ≤ 4*D) : r.sqrt+1 ≤ 2*(D.sqrt+1) := by
  apply Nat.succ_le_of_lt
  apply Nat.sqrt_lt'.2
  have hs := Nat.lt_succ_sqrt' D
  nlinarith

/-- Two logarithms suffice even when capacities are arbitrary. The first
phase cools at ratio O(D³) and the second grows at ratio O(D²(1+U)²). -/
theorem iterations_bound (G : Network n m) (U B : ℕ)
    (bound : B ≤ 256*(1 + dim G * (2*U)^2)) :
    iterations G B ≤ 6400*((graphSize G).sqrt+1)*logFactor (graphSize G) U := by
  let D := graphSize G
  let r := (rows G).length
  let T := U+1
  obtain ⟨pos,d,rs⟩ := size_bounds G
  change 1 ≤ D at pos
  change dim G ≤ D at d
  change r ≤ 4*D at rs
  have d3 : 1 ≤ D^3 := Nat.one_le_pow _ _ pos
  have term := Nat.mul_le_mul d (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 rs) 2)
  have cool : coolingRatio G ≤ 2^16*D^3*T^0 := by
    change 256*(1 + dim G * (3*r)^2) ≤ _
    norm_num
    nlinarith only [term,d3]
  have tpos : 1 ≤ T := by dsimp [T]; omega
  have bigger : U ≤ T := by dsimp [T]; omega
  have dt : 1 ≤ D*T^2 := Nat.mul_pos pos (Nat.one_le_pow _ _ tpos)
  have quad := Nat.mul_le_mul d (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 bigger) 2)
  have b : B ≤ 1280*D*T^2 := by nlinarith only [bound,quad,dt]
  have r1 : r+1 ≤ 5*D := by omega
  have grow : 4*(r+1)*B ≤ 2^16*D^2*T^2 := by
    have product := Nat.mul_le_mul (Nat.mul_le_mul_left 4 r1) b
    norm_num
    nlinarith only [product,Nat.zero_le (D^2*T^2)]
  have lc := log_monomial _ _ _ _ _ _ cool
  have lg := log_monomial _ _ _ _ _ _ grow
  have logs : Nat.clog 2 (coolingRatio G) + Nat.clog 2 (4*(r+1)*B) ≤ 32*logFactor D U := by
    dsimp only [logFactor, T] at *
    omega
  have ratio : 4*((r:ℚ)+1)/(1/(B:ℚ)) = (4*(r+1)*B : ℕ) := by
    push_cast
    simp [div_div_eq_mul_div]
  have sq := lifted_sqrt rs
  change steps r (coolingRatio G) + steps r (4*((r:ℚ)+1)/(1/(B:ℚ))) ≤ _
  rw [ratio]
  simp only [steps,block,Nat.ceil_natCast,← Nat.mul_add]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 100 sq) logs).trans_eq (by ring)

/-- The extra term permits a separately proved per-step graph compilation or
bookkeeping charge. Taking J=0 gives the bound on the physical Newton loop. -/
theorem pricePoint_with_extra (G : Network n m) (p : Vec (dim G)) (U B J extra : ℕ)
    (bound : B ≤ 256*(1 + dim G*(2*U)^2))
    (charge : extra ≤ J*(2+iterations G B)*(graphSize G)^2) :
    (pricePoint G p B).ops + extra ≤
      6500*(120+J)*(graphSize G)^2*((graphSize G).sqrt+1)*logFactor (graphSize G) U := by
  let D := graphSize G
  let I := iterations G B
  let L := logFactor D U
  obtain ⟨dpos,d,r⟩ := size_bounds G
  change 1 ≤ D at dpos
  change dim G ≤ D at d
  change (rows G).length ≤ 4*D at r
  have ds : D ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_left D dpos
  have run := pricePoint_ops G p B
  change _ ≤ 2+4*dim G+8*(rows G).length+81*D^2 + I*(2*dim G+81*D^2) at run
  have per : 2*dim G+81*D^2 ≤ 120*D^2 := by omega
  have advance := Nat.mul_le_mul_left I per
  have measured : (pricePoint G p B).ops ≤ (2+I)*(120*D^2) := by
    rw [Nat.add_mul]
    omega
  have it := iterations_bound G U B bound
  change I ≤ 6400*(D.sqrt+1)*L at it
  have lp : 1 ≤ L := by dsimp [L,logFactor]; omega
  have blockpos : 1 ≤ (D.sqrt+1)*L :=
    Nat.mul_pos (by omega) lp
  have it2 : 2+I ≤ 6500*((D.sqrt+1)*L) := by
    rw [Nat.mul_assoc] at it
    omega
  change extra ≤ J*(2+I)*D^2 at charge
  calc
    _ ≤ (2+I)*(120*D^2) + J*(2+I)*D^2 := Nat.add_le_add measured charge
    _ = (2+I)*((120+J)*D^2) := by ring
    _ ≤ 6500*((D.sqrt+1)*L)*((120+J)*D^2) := Nat.mul_le_mul_right _ it2
    _ = _ := by ring

theorem pricePoint_bound (G : Network n m) (p : Vec (dim G)) (U B : ℕ)
    (bound : B ≤ 256*(1 + dim G*(2*U)^2)) :
    (pricePoint G p B).ops ≤
      780000*(graphSize G)^2*((graphSize G).sqrt+1)*logFactor (graphSize G) U := by
  simpa using pricePoint_with_extra G p U B 0 0 bound (by simp)

/-- A sweep over the terminal names at each row has a quadratic
operation allowance even if it is repeated at every Newton step. -/
theorem row_sweep_allowance (G : Network n m) :
    16*(rows G).length*(1+n+m) ≤ 128*(graphSize G)^2 := by
  obtain ⟨pos,_,rr⟩ := size_bounds G
  have vs : G.nV ≤ graphSize G := by dsimp [graphSize]; nlinarith
  have nm := terminal_count G
  have t : 1+n+m ≤ 2*graphSize G := by omega
  have both := Nat.mul_le_mul (Nat.mul_le_mul_left 16 rr) t
  nlinarith only [both]

/-- Actual postprocessing from the returned length and potential tables,
including threshold search and writing the physical labels. -/
theorem witness_bound (G : Network n m) (p : SparseWitness.Prices G)
    (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    p.witnessOps hn hm c ≤ 80*(graphSize G)^2 := by
  let D := graphSize G
  have term := terminal_count G
  have pos : 1 ≤ D := (size_bounds G).1
  have v : G.nV ≤ D := by dsimp [D,graphSize]; nlinarith
  have e : G.nE ≤ D := by dsimp [D,graphSize]; nlinarith
  have kv : k n m * G.nV ≤ D := by dsimp [D,graphSize]; nlinarith
  have sites : n+m ≤ D := term.trans v
  have d2 : D ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_left D pos
  have a := Nat.mul_le_mul sites kv
  have b := Nat.mul_le_mul v (show n+m+10 ≤ 11*D by omega)
  have z := Nat.mul_le_mul (show 2*G.nV+1 ≤ 3*D by omega) (show 16*G.nE+1 ≤ 17*D by omega)
  have x := p.witnessOps_le hn hm c
  have eqn : 1+(n.log2+1)+(m.log2+1) = k n m := by unfold k; omega
  rw [eqn] at x
  change _ ≤ 80*D^2
  nlinarith only [a,b,z,v,d2,x]

/-- For queries of polynomial magnitude the two logarithms reduce to a
single graph-size logarithm. The constants can model any fixed polynomial. -/
theorem logFactor_polynomial {D U a b : ℕ} (cap : U+1 ≤ 2^a*D^b) :
    logFactor D U ≤ 1+a+(b+1)*Nat.clog 2 D := by
  have h := log_monomial (U+1) D 1 a b 0 (by simpa using cap)
  simp only [Nat.zero_mul, Nat.add_zero] at h
  unfold logFactor
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- An anchored probe on a unit graph has U ≤ 4|E|+1. -/
theorem logFactor_bounded_query (G : Network n m) {U : ℕ} (cap : U ≤ 4*G.nE+1) :
    logFactor (graphSize G) U ≤ 4 + 2*Nat.clog 2 (graphSize G) := by
  have e : G.nE ≤ graphSize G := by dsimp [graphSize]; nlinarith
  have positive := (size_bounds G).1
  apply logFactor_polynomial (a := 3) (b := 1)
  simp only [pow_one]
  omega

/-- The usual anchored capacities give an explicit Õ(s^(5/2)) bound on the
original physical graph, including the binary terminal-coordinate overhead. -/
theorem physical_shape (G : Network n m) {U : ℕ} (cap : U ≤ 4*G.nE+1) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    (graphSize G)^2*((graphSize G).sqrt+1)*logFactor (graphSize G) U ≤
      320*s^2*(s.sqrt+1)*L^4 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let D := graphSize G
  have pos : 1 ≤ s := by dsimp [s]; omega
  have lp : 1 ≤ L := by dsimp [L]; omega
  have term := terminal_count G
  have sum : n+m ≤ s := by dsimp [s]; omega
  have lg (u : ℕ) (le : u ≤ s) : u.log2 ≤ Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right le).trans (Nat.log_le_clog 2 s)
  have lanes : 1+k n m ≤ 4*L := by
    have l := lg n (by omega)
    have r := lg m (by omega)
    dsimp [k,L]
    omega
  have lanes' : 1+k n m ≤ 8*s := by
    have l := Nat.log2_le_self n
    have r := Nat.log2_le_self m
    dsimp [k]
    omega
  have cap₁ : D ≤ 4*L*s := Nat.mul_le_mul_right s lanes
  have cap₂ : D ≤ 2^3*s^2*1^0 :=
    (Nat.mul_le_mul_right s lanes').trans_eq (by ring)
  have dlog := log_monomial D s 1 3 2 0 cap₂
  have log := logFactor_bounded_query G cap
  change logFactor D U ≤ 4+2*Nat.clog 2 D at log
  have logs : logFactor D U ≤ 10*L := by dsimp only [L]; omega
  have dsq := Nat.pow_le_pow_left cap₁ 2
  have sr : D.sqrt+1 ≤ 2*L*(s.sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    have l2 : L ≤ L^2 := by simpa [pow_two] using Nat.mul_le_mul_left L lp
    have dcap := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 4 l2)
    have posL : 0 < 4*L^2 := by positivity
    have step := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' s) posL
    nlinarith only [cap₁,dcap,step]
  change D^2*(D.sqrt+1)*logFactor D U ≤ 320*s^2*(s.sqrt+1)*L^4
  exact (Nat.mul_le_mul (Nat.mul_le_mul dsq sr) logs).trans_eq (by ring)

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.QueryBudget
