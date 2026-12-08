import RoundedFixedTriangle
import Multiflow.Results.FixedDemands.DoubleTriangleStemWidths
import Multiflow.Complexity.Registers.DoubleCliqueRatPrimitiveBits

/-! Exact rational path weights for the one-call six-demand solver. The last
pass casts each numerator and divides by its supplied grid denominator.
The operation count includes this pass and the bounds track its rational
numerators, denominators and primitive temporaries. -/
namespace Multiflow.DoubleClique.RoundedFixedTriangle

open AlgorithmArithmeticSparse (Work)
open FixedTriangleDecision (Mode Routing)
open InputPolynomial
open ClassifiedOriginal
open private FixedTriangleDecision.grid_pos from FixedTriangleDecision

def decode (k : ℕ) {G : Instance} : NatStock G → Work (Multiflow.Stock G ℚ)
  | [] => ⟨[],0⟩
  | (p,w)::rest =>
    let tail := decode k rest
    ⟨(p,(w:ℚ)/k)::tail.value,tail.ops+3⟩

theorem decode_data (k : ℕ) {G : Instance} (xs : NatStock G) :
    (decode k xs).value=xs.map (fun row => (row.1,(row.2:ℚ)/k)) ∧ (decode k xs).ops=3*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons row xs ih =>
    rcases row with ⟨p,w⟩
    exact ⟨congrArg (List.cons (p,(w:ℚ)/k)) ih.1,by simp only [decode,ih.2,List.length_cons,Nat.mul_succ]⟩

structure RationalRouting (G : Instance) (k : ℕ) where
  paths : Multiflow.Stock G ℚ
  feasible : AlgorithmCompression.Feasible paths
  grid : ∀ row∈paths, ∃ w : ℕ, row.2=(w:ℚ)/k
  short : paths.length≤12*G.nE

def decoded {G : Instance} {k : ℕ} (hk : 0<k) (r : Routing G k) : Work (RationalRouting G k) := by
  let out := decode k r.val
  have count := r.property.1
  have cap := r.property.2.1
  have len := r.property.2.2
  have same : out.value=r.val.map (fun row => (row.1,(row.2:ℚ)/k)) := (decode_data k r.val).1
  have kpos : (0:ℚ)<k := by exact_mod_cast hk
  have weight (keep : Multiflow.Route G → Bool) :
      Multiflow.Stock.weightWhere out.value keep=((Multiflow.Stock.weightWhere r.val keep:ℕ):ℚ)/k := by
    rw [same]
    exact Multiflow.Stock.weightWhere_map r.val id (fun w : ℕ => (w:ℚ)/k) (by simp)
      (by intro a b; simp [add_div]) keep
  refine ⟨⟨out.value,⟨?_,?_,?_⟩,?_,?_⟩,out.ops⟩
  · intro row mem
    rw [same] at mem
    obtain ⟨⟨p,w⟩,_,rfl⟩ := List.mem_map.mp mem
    exact div_nonneg (Nat.cast_nonneg w) kpos.le
  · intro j
    rw [Multiflow.Stock.amount,weight]
    change (r.val.amount j:ℚ)/k=_
    rw [count,Nat.cast_mul]
    field_simp
  · intro e
    rw [Multiflow.Stock.load,weight]
    apply (div_le_iff₀ kpos).mpr
    change (r.val.load e:ℚ) ≤ (G.capacity e:ℚ) * k
    exact_mod_cast ((cap e).trans_eq (Nat.mul_comm k (G.capacity e)))
  · intro row mem
    rw [same] at mem
    obtain ⟨⟨p,w⟩,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨w,rfl⟩
  · rw [same,List.length_map]
    exact len

def rationalCoefficient := coefficient+37

structure RationalReport (G : Instance) (k : ℕ) where
  answer : Option (RationalRouting G k)
  ops : ℕ
  correct : answer.isSome=true ↔ G.FractionallyFeasible
  paid : ops≤rationalCoefficient*SharpArityWork.rate (3*G.nE+27)

def finishRational (G : Instance) (mode : Mode G) (r : Report G mode.grid) : RationalReport G mode.grid := by
  let N := 3*G.nE+27
  have base : r.ops≤coefficient*SharpArityWork.rate N := r.paid.trans (budget_rate _)
  have one : 0<SharpArityWork.rate N := (Nat.pow_pos (n:=4) (by dsimp [N]; omega)).trans_le (SharpArityWork.quartic _)
  have dim : G.nE≤SharpArityWork.rate N := by
    have h : G.nE≤N := by dsimp [N]; omega
    exact h.trans ((Nat.le_self_pow (by decide : 4≠0) N).trans (SharpArityWork.quartic N))
  cases h : r.answer with
  | none =>
    refine ⟨none,r.ops+1,?_,?_⟩
    · simpa [h] using r.correct
    · change _≤(coefficient+37)*SharpArityWork.rate N
      rw [Nat.add_mul]
      omega
  | some route =>
    let out := decoded (FixedTriangleDecision.grid_pos mode) route
    refine ⟨some out.value,r.ops+out.ops+1,?_,?_⟩
    · simpa [h] using r.correct
    · have cost : out.ops=3*route.val.length := (decode_data mode.grid route.val).2
      have short := route.property.2.2
      change _≤(coefficient+37)*SharpArityWork.rate N
      rw [Nat.add_mul]
      omega

def solveRationalWithWork (G : Instance) (mode : Mode G) : RationalReport G mode.grid :=
  finishRational G mode (solveWithWork G mode)

private theorem finishRational_some (G : Instance) (mode : Mode G) (r : Report G mode.grid)
    (p : Routing G mode.grid) (h : r.answer=some p) :
    (finishRational G mode r).answer=some (decoded (FixedTriangleDecision.grid_pos mode) p).value := by
  rcases r with ⟨answer,ops,correct,paid⟩
  change answer=some p at h
  subst answer
  rfl

theorem rational_some_of_numerators (G : Instance) (mode : Mode G) (route : Routing G mode.grid)
    (h : (solveWithWork G mode).answer=some route) :
    (solveRationalWithWork G mode).answer=some (decoded (FixedTriangleDecision.grid_pos mode) route).value :=
  finishRational_some G mode _ route h

theorem rational_iff (G : Instance) (mode : Mode G) :
    (solveRationalWithWork G mode).answer.isSome=true ↔ G.FractionallyFeasible :=
  (solveRationalWithWork G mode).correct

theorem rational_cost (G : Instance) (mode : Mode G) :
    (solveRationalWithWork G mode).ops≤rationalCoefficient*SharpArityWork.rate (3*G.nE+27) :=
  (solveRationalWithWork G mode).paid

private theorem member_amount {G : Instance} (xs : NatStock G) (x : Multiflow.Route G × ℕ)
    (mem : x∈xs) : x.2≤xs.amount x.1.commodity := by
  induction xs with
  | nil => cases mem
  | cons a rest ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · simp [NatStock.amount,Multiflow.Stock.amount,Multiflow.Stock.weightWhere]
    · have le := ih tail
      change _≤(if decide (a.1.commodity=x.1.commodity) then a.2 else 0)+NatStock.amount (G:=G) rest x.1.commodity
      omega

/-- The width of each original row's two rational inputs and the actual
primitive division, including reduction and the canonical rational output. -/
theorem decode_width {G : Instance} (mode : Mode G) (r : Routing G mode.grid)
    (row : Multiflow.Route G × ℕ) (mem : row∈r.val) :
    let W := TriangleWidths.input G+3
    let a : ℚ := row.2
    let b : ℚ := mode.grid
    numdenWidth a≤W ∧ numdenWidth b≤W ∧ numdenWidth (a/b)≤2*W ∧
      (RatPrimitiveBits.inverse b).Small W ∧ (RatPrimitiveBits.product a b.inv).Small (2*W) := by
  let W := TriangleWidths.input G+3
  have q : G.demand row.1.commodity≤TriangleWidths.maxDemand G :=
    TriangleWidths.demand_le G row.1.commodity
  have k4 : mode.grid≤4 := by cases mode <;> simp [Mode.grid]
  have raw := ((member_amount r.val row mem).trans_eq (r.property.1 _)).trans (Nat.mul_le_mul k4 q)
  have cap : TriangleWidths.maxDemand G < 2^(TriangleWidths.maxDemand G).size := Nat.size_le.mp le_rfl
  have bits : row.2.size≤(TriangleWidths.maxDemand G).size+2 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    omega
  have large : (TriangleWidths.maxDemand G).size+3≤W := by unfold W TriangleWidths.input; omega
  have a : numdenWidth (row.2:ℚ)≤W := by
    simp only [numdenWidth,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast,Nat.size_one,max_le_iff]
    omega
  have b : numdenWidth (mode.grid:ℚ)≤W := by
    simp only [numdenWidth,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast,Nat.size_one,max_le_iff]
    have hk : mode.grid.size≤3 := (Nat.size_le_size k4).trans (Nat.size_le.mpr (by decide : 4<2^3))
    omega
  obtain ⟨inverse,product⟩ := RatPrimitiveBits.division_small _ _ a b
  obtain ⟨num,den⟩ := RatPrimitiveBits.division_returns (row.2:ℚ) (mode.grid:ℚ)
  exact ⟨a,b,max_le (num ▸ product.1) (den ▸ product.2.1),inverse,product⟩

private theorem sharpRate_factor (N : ℕ) :
    SharpArityWork.rate N=FixedTriangleRate.units N*(1+Nat.clog 2 N)^2 := by
  unfold SharpArityWork.rate FixedTriangleRate.units
  rw [show 13=11+2 by decide, pow_add]
  ac_rfl

private theorem augmented (m : ℕ) :
    SharpArityWork.rate (3*m+27)≤(32^4*6*6^13)*SharpArityWork.rate (m+1) := by
  let N := 3*m+27
  let t := m+1
  have size : N≤32*t := by dsimp [N,t]; omega
  have logs : Nat.clog 2 N≤5+Nat.clog 2 t := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
    rw [pow_add]
    exact size.trans (Nat.mul_le_mul_left 32 (Nat.le_pow_clog (by decide) t))
  have extra := Nat.pow_le_pow_left (by omega : 1+Nat.clog 2 N≤6*(1+Nat.clog 2 t)) 2
  rw [sharpRate_factor,sharpRate_factor]
  exact (Nat.mul_le_mul (FixedTriangleRate.units_augmented m) extra).trans_eq
    (by dsimp [t]; ring)

private theorem sharpRate_real (N : ℕ) (pos : 1≤N) :
    (SharpArityWork.rate N:ℝ)≤2*realRate 13 N := by
  have one : (1:ℝ)≤N := by exact_mod_cast pos
  have lp := Real.logb_nonneg (by norm_num : (1:ℝ)<2) one
  have ceil : (Nat.clog 2 N:ℝ)≤Real.logb 2 N+1 := by
    rw [←Real.natCeil_logb_natCast]; exact (Nat.ceil_lt_add_one lp).le
  have ext : ((1+Nat.clog 2 N:ℕ):ℝ)^2≤(2+Real.logb 2 N)^2 := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [sharpRate_factor, Nat.cast_mul, Nat.cast_pow]
  exact (mul_le_mul (FixedTriangleRate.units_real N pos) ext (by positivity)
    (by positivity)).trans_eq (by unfold realRate; ring)

/-- The explicit rational routing, including the original-vertex recovery
and three final scalar operations per output row, obeys the edge-only rate. -/
theorem rational_isBigO {ι : Type*} (filter : Filter ι) (G : ι → Instance)
    (mode : ∀ i, Mode (G i)) :
    (fun i => ((solveRationalWithWork (G i) (mode i)).ops : ℝ))
      =O[filter] (fun i => realRate 13 ((G i).nE+1)) := by
  let C := rationalCoefficient
  let K := 32^4*6*6^13
  apply nineHalves_isBigO filter _ _ (C*K*2) 13 (fun _ => by omega)
  intro i
  let m := (G i).nE
  have bound := (rational_cost (G i) (mode i)).trans (Nat.mul_le_mul_left C (augmented m))
  have exactBound : ((solveRationalWithWork (G i) (mode i)).ops : ℝ)≤
      (C:ℝ)*(K:ℝ)*(SharpArityWork.rate (m+1):ℝ) := by
    exact_mod_cast (bound.trans_eq (Nat.mul_assoc C K _).symm)
  calc
    _ ≤ _ := exactBound.trans (mul_le_mul_of_nonneg_left (sharpRate_real (m+1) (by omega))
      (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg K)))
    _ = _ := by push_cast; ring

end Multiflow.DoubleClique.RoundedFixedTriangle
