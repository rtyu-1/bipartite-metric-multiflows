import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPricingWork
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalQueryBudget

/-! Cost of the rounded physical pricing solve on the actual queries permitted
by the rank loop. Positive powers of the logarithm of the lifted graph size
are shown explicitly. -/

namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedWork

open Multiflow.AlgorithmArithmeticSparse
open RoundedSchedule (geometryBits phaseStepBound seedBits callPositionBits)
open QueryBudget (graphSize)
open private size_bounds lifted_sqrt from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget
open private objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
open private objective_height from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate

variable {n m : ℕ}

private theorem monomial_size (x D a b : ℕ) (h : x ≤ 2^a*D^b) :
    x.size ≤ a + b*Nat.clog 2 D + 1 := by
  have d := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) D) b
  have e : 2^a * (2^Nat.clog 2 D)^b = 2^(a+b*Nat.clog 2 D) := by
    rw [pow_add, ← pow_mul, Nat.mul_comm b]
  have bnd := Nat.size_le_size ((h.trans (Nat.mul_le_mul_left _ d)).trans_eq e)
  simpa only [Nat.size_pow] using bnd

private theorem original_parameters (G : Network n m) (U : ℕ)
    (legal : U ≤ RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G)) :
    let D := graphSize G
    let T := 1+Nat.clog 2 D
    let B := BoundedQuery.ratio G U
    let R := (rows G).length
    geometryBits G ≤ 17*T ∧ seedBits G ≤ 900*D*T ∧
      B.size ≤ 42*T ∧ (2*U).size+1 ≤ 18*T ∧
      phaseStepBound G B ≤ 14000*(D.sqrt+1)*T ∧
      (Newton.Schedule.block R+1).size ≤ 11*T := by
  let D := graphSize G
  let T := 1+Nat.clog 2 D
  let R := (rows G).length
  let d := dim G
  let B := BoundedQuery.ratio G U
  obtain ⟨one, dimle, rle⟩ := size_bounds G
  change 1 ≤ D at one
  change d ≤ D at dimle
  change R ≤ 4*D at rle
  have u := OriginalQueryBudget.limit_polynomial G (OriginalQueryBudget.rowBudget_le G) legal
  change U+1 ≤ 2^9*D^5 at u
  have u' : U ≤ 512*D^5 := by omega
  have u2 := Nat.mul_le_mul_left 2 u'
  have Braw : B ≤ 2^30*D^11 := by
    change 256*(1+d*(2*U)^2) ≤ _
    have h := Nat.mul_le_mul dimle (Nat.pow_le_pow_left u2 2)
    have pos := Nat.one_le_pow 11 D one
    norm_num at *
    nlinarith only [h, pos]
  have bsize := monomial_size B D 30 11 Braw
  have uSize := monomial_size (2*U) D 10 5 (by omega)
  have R1 : R+1 ≤ 5*D := by omega
  have geomRaw : (96*(R+1)*(8*d+3*R+1)) ≤ 2^14*D^2 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 96 R1) (show 8*d+3*R+1 ≤ 21*D by omega)
    nlinarith only [h, sq_nonneg (D:ℤ)]
  have geom := monomial_size _ D 14 2 geomRaw
  have dsize := monomial_size d D 0 1 (by simpa)
  have coldRaw : coolingRatio G ≤ 2^16 * D^3 := by
    change 256*(1+d*(3*R)^2) ≤ _
    have h := Nat.mul_le_mul dimle (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 rle) 2)
    have pos := Nat.one_le_pow 3 D one
    nlinarith only [h, pos]
  have cSize := monomial_size _ D 16 3 coldRaw
  have vSize := monomial_size (4*(R+1)) D 5 1 (by simp; omega)
  have sq := lifted_sqrt rle
  have sD : D.sqrt+1 ≤ 2*D := by have := Nat.sqrt_le_self D; omega
  have blockRaw : Newton.Schedule.block R ≤ 200*(D.sqrt+1) := by
    unfold Newton.Schedule.block
    omega
  have blockSize := monomial_size (Newton.Schedule.block R+1) D 9 1 (by simp; omega)
  have d110 : d.size ≤ T := by dsimp only [T]; omega
  have T1 : 1 ≤ T := by unfold T; omega
  have seedle : seedBits G ≤ 900*D*T := by
    change (d.size+3) + (2*(3*((d.size+3)+1)+6)+8)*R+2+1 ≤ _
    have h := Nat.mul_le_mul (show 2*(3*((d.size+3)+1)+6)+8 ≤ 60*T by omega) rle
    have dt := Nat.mul_le_mul_right T one
    simp only [one_mul] at dt
    nlinarith only [h, dt, d110, T1]
  have ratios : (coolingRatio G).size + (4*(R+1)).size + B.size ≤ 70*T := by
    dsimp only [T]
    omega
  have it := Nat.mul_le_mul blockRaw ratios
  refine ⟨?_, seedle, ?_, ?_, ?_, ?_⟩
  · change (96*(R+1)*(8*d+3*R+1)).size ≤ 17*T
    dsimp only [T]
    omega
  · change B.size ≤ 42*T
    dsimp only [T]; omega
  · change (2*U).size+1 ≤ 18*T
    dsimp only [T]; omega
  · change Newton.Schedule.block R * _ ≤ _
    exact it.trans_eq (by ring)
  · change (Newton.Schedule.block R+1).size ≤ 11*T
    dsimp only [T]; omega

private theorem original_mesh_parameters (G : Network n m) (c : Fin G.nE → ℕ)
    (legal : ∀ e, c e ≤ RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G)) :
    let D := graphSize G
    let T := 1+Nat.clog 2 D
    let U := BoundedQuery.upper c
    let B := BoundedQuery.ratio G U
    let L := (2*U).size+1
    geometryBits G + callPositionBits G B L ≤ 400000*D*T^2 ∧
      phaseStepBound G B ≤ 14000*(D.sqrt+1)*T := by
  let D := graphSize G
  let T := 1+Nat.clog 2 D
  let R := (rows G).length
  let d := dim G
  let U := BoundedQuery.upper c
  let B := BoundedQuery.ratio G U
  let L := (2*U).size+1
  let K := geometryBits G + callPositionBits G B L
  obtain ⟨one, dimle, rle⟩ := size_bounds G
  change 1 ≤ D at one
  change d ≤ D at dimle
  change R ≤ 4*D at rle
  have T1 : 1 ≤ T := by dsimp [T]; omega
  obtain ⟨geom, seed, bs, ls, pb, block⟩ :=
    original_parameters G U (BoundedQuery.upper_le c _ legal)
  change geometryBits G ≤ 17*T at geom
  change seedBits G ≤ 900*D*T at seed
  change B.size ≤ 42*T at bs
  change L ≤ 18*T at ls
  change phaseStepBound G B ≤ 14000*(D.sqrt+1)*T at pb
  change (Newton.Schedule.block R+1).size ≤ 11*T at block
  have sq : D.sqrt+1 ≤ 2*D := by have := Nat.sqrt_le_self D; omega
  have phase := Nat.mul_le_mul pb block
  have dt := Nat.mul_le_mul_right T one
  have dt2 := Nat.mul_le_mul_left (D*T) T1
  simp only [one_mul, mul_one] at dt dt2
  have kbound : K ≤ 400000*D*T^2 := by
    change geometryBits G+(geometryBits G+phaseStepBound G B*(Newton.Schedule.block R+1).size+
      seedBits G+B.size+L+7) ≤ _
    have p := Nat.mul_le_mul_right (T*T) sq
    nlinarith only [geom, seed, bs, ls, phase, p, dt, dt2, T1]
  exact ⟨kbound, pb⟩

/-- For each capacity query encountered in the original-price rank loop,
the rounded bounded Newton solve uses O(D^(5/2) log³(D+2)) charged rational
operations and comparisons. D is the binary-coordinate lifted graph size. -/
theorem original_query_arithmetic (G : Network n m) (c : Fin G.nE → ℕ)
    (legal : ∀ e, c e ≤ RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G)) :
    let D := graphSize G
    let T := 1 + Nat.clog 2 D
    let U := BoundedQuery.upper c
    (pricePoint G (SparseValue.objectiveVector G c) (BoundedQuery.ratio G U)).ops ≤
      100000000000 * D^2 * (D.sqrt+1) * T^3 := by
  let D := graphSize G
  let T := 1+Nat.clog 2 D
  let R := (rows G).length
  let d := dim G
  let U := BoundedQuery.upper c
  let B := BoundedQuery.ratio G U
  let L := (2*U).size+1
  let K := geometryBits G + callPositionBits G B L
  obtain ⟨one, dimle, rle⟩ := size_bounds G
  change 1 ≤ D at one
  change d ≤ D at dimle
  change R ≤ 4*D at rle
  have T1 : 1 ≤ T := by dsimp [T]; omega
  obtain ⟨kbound, pb⟩ := original_mesh_parameters G c legal
  change K ≤ 400000*D*T^2 at kbound
  change phaseStepBound G B ≤ 14000*(D.sqrt+1)*T at pb
  have dt2p : 1 ≤ D*T^2 := Nat.mul_pos one (Nat.one_le_pow _ _ T1)
  have dig := Nat.mul_le_mul dimle (Nat.mul_le_mul_left 3
    (show K+3 ≤ 400003*D*T^2 by nlinarith only [kbound, dt2p]))
  have ds : D ≤ D^2*T^2 := by
    calc D = D*1 := by simp
         _ ≤ D*(D*T^2) := Nat.mul_le_mul_left _ dt2p
         _ = _ := by ring
  have ds2 : D^2 ≤ D^2*T^2 := by
    simpa using Nat.mul_le_mul_left (D^2) (Nat.one_le_pow 2 T T1)
  have stepB : stepBudget G K ≤ 1300000*D^2*T^2 := by
    change 2*d+81*D^2+d*(3*(K+3)) ≤ _
    nlinarith only [dimle, ds, ds2, dig]
  have fixed : 2+4*d+8*R+81*D^2+d*(3*(K+3)) ≤ 1300000*D^2*T^2 := by
    nlinarith only [one,dimle,rle,ds,ds2,dig]
  have h := pricePoint_ops G (SparseValue.objectiveVector G c) B L
    (objective_budget c U (BoundedQuery.le_upper c))
    (objective_height c)
  apply h.trans
  change 2+4*d+8*R+81*D^2+d*(3*(K+3))+phaseStepBound G B * stepBudget G K ≤
    100000000000*D^2*(D.sqrt+1)*T^3
  have total := Nat.add_le_add fixed (Nat.mul_le_mul pb stepB)
  have absorb : D^2*T^2 ≤ D^2*(D.sqrt+1)*T^3 := by
    have h := Nat.mul_le_mul (show 1 ≤ D.sqrt+1 by omega) T1
    have hh := Nat.mul_le_mul_left (D^2*T^2) h
    simp only [one_mul, mul_one] at hh
    nlinarith only [hh]
  nlinarith only [total, absorb]


/-- Each coordinate supplies its reduced numerator magnitude once. Each node
charges one such read and one addition into the suffix accumulator. -/
def scanNumerators {d : ℕ} (q : Vec d) : List (Fin d) → Work ℕ
  | [] => ⟨0,0⟩
  | i :: tail => (scanNumerators q tail).bind fun mass => ⟨q[i.val].num.natAbs + mass, 2⟩

private theorem scan_spec {d : ℕ} (q : Vec d) (xs : List (Fin d)) :
    (scanNumerators q xs).value = (xs.map (fun i => q[i.val].num.natAbs)).sum ∧
    (scanNumerators q xs).ops = 2*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    change q[i.val].num.natAbs + (scanNumerators q xs).value = _ ∧
      (scanNumerators q xs).ops + 2 = _
    simp [ih, Nat.mul_add]

/-- From the scanned mass and the cached number of rows, seven additions
or multiplications form the integer, then one binary-length read gives K. -/
def meshFromRowCount {d : ℕ} (R : ℕ) (q : Vec d) : Work ℕ :=
  (scanNumerators q (List.ofFn id)).bind fun mass =>
    let cap := 8*mass + 3*R + 1
    ⟨(96*(R+1)*cap).size, 8⟩

def meshPrecision (G : Network n m) (q : Vec (dim G)) : Work ℕ :=
  meshFromRowCount (rows G).length q

theorem meshPrecision_spec (G : Network n m) (q : Vec (dim G)) :
    (meshPrecision G q).value = precisionUpper G q ∧ (meshPrecision G q).ops = 2*dim G+8 := by
  have h := scan_spec q (List.ofFn id)
  simp only [List.map_ofFn, Fin.sum_ofFn, Function.comp_apply, id_eq, List.length_ofFn] at h
  exact ⟨by simp only [meshPrecision, meshFromRowCount, Work.bind, h.1]; rfl,
         by simp only [meshPrecision, meshFromRowCount, Work.bind, h.2]⟩

/-- The natural-number counter is independent of the rational-arithmetic
counter in the result. K is computed once and shared by all coordinates. -/
def resetWithMesh (G : Network n m) (q x : Vec (dim G)) : Work (Work (Vec (dim G))) :=
  (meshPrecision G q).bind fun K =>
    let digits := Vector.ofFn fun i : Fin (dim G) => BitRounding.Bisection.snap K x[i.val]
    ⟨⟨digits.map Work.value, ∑ i : Fin (dim G), digits[i.val].ops⟩,0⟩

theorem resetWithMesh_spec (G : Network n m) (q x : Vec (dim G)) :
    (resetWithMesh G q x).value = reset G q x ∧
      (resetWithMesh G q x).ops = 2*dim G+8 := by
  simp only [resetWithMesh, reset, Work.bind, (meshPrecision_spec G q).1,
    (meshPrecision_spec G q).2, Nat.add_zero, and_self]

/-- Registers of the scalar calculation following the scan. -/
def meshRegisters (R mass : ℕ) : List ℕ :=
  [R, mass, 1, 3, 8, 96, R+1, 96*(R+1), 8*mass, 3*R, 8*mass+3*R,
   8*mass+3*R+1, 96*(R+1)*(8*mass+3*R+1), (96*(R+1)*(8*mass+3*R+1)).size]

/-- All values read or written during one real precision calculation:
coordinate numerator magnitudes, every suffix accumulator, and every scalar
register. W counts bits of nonnegative binary integers. -/
def MeshWidth (G : Network n m) (q : Vec (dim G)) (W : ℕ) : Prop :=
  (∀ i : Fin (dim G), q[i.val].num.natAbs.size ≤ W) ∧
  (∀ before after : List (Fin (dim G)), List.ofFn id = before ++ after →
    (scanNumerators q after).value.size ≤ W) ∧
  ∀ a ∈ meshRegisters (rows G).length (numeratorMass q), a.size ≤ W

theorem meshWidth_bound (G : Network n m) (q : Vec (dim G)) (L : ℕ)
    (h : ∀ i : Fin (dim G), q[i.val].num.natAbs.size ≤ L) :
    MeshWidth G q (geometryBits G + L) := by
  let R := (rows G).length
  let mass := numeratorMass q
  let A := 96*(R+1)
  let C := 8*mass+3*R+1
  have a1 : 0 < A := by dsimp [A]; omega
  have c1 : 0 < C := by dsimp [C]; omega
  have aa := Nat.le_mul_of_pos_right A c1
  have cc := Nat.le_mul_of_pos_left C a1
  have all : (A*C).size ≤ geometryBits G+L := RoundedSchedule.precision_bound G q L h
  have scalar (a : ℕ) (ha : a ≤ A*C) := (Nat.size_le_size ha).trans all
  refine ⟨fun i => (h i).trans (Nat.le_add_left ..), ?_, ?_⟩
  · intro before after e
    have total := (scan_spec q (List.ofFn id)).1
    simp only [List.map_ofFn, Fin.sum_ofFn, Function.comp_apply, id_eq] at total
    change (scanNumerators q (List.ofFn id)).value = mass at total
    rw [e, (scan_spec q _).1, List.map_append, List.sum_append] at total
    apply scalar
    rw [(scan_spec q _).1]
    apply le_trans ?_ cc
    dsimp only [C]
    omega
  · intro x hx
    have sizeSmall : (A*C).size ≤ A*C := Nat.size_le.mpr Nat.lt_two_pow_self
    change x ∈ [R, mass, 1, 3, 8, 96, R+1, A, 8*mass, 3*R, 8*mass+3*R, C, A*C, (A*C).size] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    apply scalar
    rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;>
      first | exact le_rfl | exact aa | exact cc | exact sizeSmall
            | (apply le_trans ?_ aa; dsimp only [A]; omega)
            | (apply le_trans ?_ cc; dsimp only [C]; omega)


/-- Objectives passed to the mesh computation in chronological order: the
positive prefixes of cooling, the target switch, and the positive prefixes
of the pricing phase. The switch is also the initial objective of pricing. -/
def meshObjectives (G : Network n m) (p : Vec (dim G)) (B : ℕ) : List (Vec (dim G)) :=
  let R := (rows G).length
  let q := Newton.scale (1/(B:ℚ)) p
  let coldStart := (start G,(seed G).value)
  let hotStart := (RoundedSchedule.startTarget G p B,q)
  (List.ofFn fun i : Fin (RoundedSchedule.coolingSteps G) =>
    (RoundedSchedule.run G (Newton.Schedule.factor .decay R) coldStart (i.val+1)).2) ++
    q :: (List.ofFn fun i : Fin (RoundedSchedule.pricingSteps G B) =>
      (RoundedSchedule.run G (Newton.Schedule.factor .grow R) hotStart (i.val+1)).2)

theorem meshObjectives_width (G : Network n m) (p : Vec (dim G)) (B L : ℕ)
    (hB : Newton.Schedule.budget p ≤ B)
    (height : ∀ j : Fin (dim G), Schedule.coordinateBits p[j.val] ≤ L) :
    ∀ q ∈ meshObjectives G p B, MeshWidth G q (geometryBits G+callPositionBits G B L) := by
  have h := RoundedSchedule.pricePoint_all_objective_bits G p B L hB height
  intro q hq
  apply meshWidth_bound
  intro j
  apply (le_max_left _ _).trans
  change Schedule.coordinateBits q[j.val] ≤ callPositionBits G B L
  simp only [meshObjectives, List.mem_append, List.mem_ofFn, List.mem_cons] at hq
  rcases hq with ⟨i,rfl⟩ | hq | ⟨i,rfl⟩
  · exact h.1 (i.val+1) i.isLt j
  · subst q
    exact h.2 0 (Nat.zero_le _) j
  · exact h.2 (i.val+1) i.isLt j

/-- Sum of the separately charged integer instructions in all shared mesh
computations of this solve. The row count is supplied once as graph metadata. -/
def meshOps (G : Network n m) (p : Vec (dim G)) (B : ℕ) :=
  ((meshObjectives G p B).map fun q => (meshPrecision G q).ops).sum

theorem meshOps_eq (G : Network n m) (p : Vec (dim G)) (B : ℕ) :
    meshOps G p B = (RoundedSchedule.coolingSteps G+1+RoundedSchedule.pricingSteps G B)*(2*dim G+8) := by
  simp [meshOps, meshObjectives, (meshPrecision_spec G _).2, List.map_ofFn,
    Function.comp_def, List.sum_append, Fin.sum_ofFn, Nat.add_mul]
  ring

/-- Over one actual bounded query, all integer mesh scans take
O(D^(3/2) log D) instructions. Every integer they read or produce has
O(D log² D) bits, uniformly over every cold, switch, and hot reset. -/
theorem original_query_mesh (G : Network n m) (c : Fin G.nE → ℕ)
    (legal : ∀ e, c e ≤ RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G)) :
    let D := graphSize G
    let T := 1+Nat.clog 2 D
    let p := SparseValue.objectiveVector G c
    let B := BoundedQuery.ratio G (BoundedQuery.upper c)
    meshOps G p B ≤ 200000*D*(D.sqrt+1)*T ∧
      ∀ q ∈ meshObjectives G p B, MeshWidth G q (400000*D*T^2) := by
  let D := graphSize G
  let T := 1+Nat.clog 2 D
  let d := dim G
  let p := SparseValue.objectiveVector G c
  let U := BoundedQuery.upper c
  let B := BoundedQuery.ratio G U
  let L := (2*U).size+1
  obtain ⟨one,dimle,_⟩ := size_bounds G
  change 1 ≤ D at one
  change d ≤ D at dimle
  obtain ⟨kb,pb⟩ := original_mesh_parameters G c legal
  change geometryBits G + callPositionBits G B L ≤ 400000*D*T^2 at kb
  change phaseStepBound G B ≤ 14000*(D.sqrt+1)*T at pb
  constructor
  · change meshOps G p B ≤ 200000*D*(D.sqrt+1)*T
    rw [meshOps_eq]
    have h := (RoundedSchedule.phase_steps_bound G B).trans pb
    have hpos : 1 ≤ (D.sqrt+1)*T := Nat.mul_pos (by omega) (by dsimp [T]; omega)
    have x : RoundedSchedule.coolingSteps G+1+RoundedSchedule.pricingSteps G B ≤
        14001*(D.sqrt+1)*T := by nlinarith only [h,hpos]
    have d10 : 2*d+8 ≤ 10*D := by omega
    have op := Nat.mul_le_mul x d10
    change _*(2*d+8) ≤ _
    nlinarith only [op]
  · intro q hq
    obtain ⟨h, s, t⟩ := meshObjectives_width G p B L
      (objective_budget c U (BoundedQuery.le_upper c)) (objective_height c) q hq
    exact ⟨fun i => (h i).trans kb, fun a b e => (s a b e).trans kb, fun a e => (t a e).trans kb⟩


/-- One pass over the already constructed sparse rows obtains the shared
length. Each successor is one natural addition. -/
def countRows {α : Type*} : List α → Work ℕ
  | [] => ⟨0,0⟩
  | _ :: tail => (countRows tail).bind fun r => ⟨r+1,1⟩

theorem countRows_spec {α : Type*} (rs : List α) :
    (countRows rs).value = rs.length ∧ (countRows rs).ops = rs.length := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons row rs ih => simp [countRows, Work.bind, ih]

/-- Accounting for a whole original query, including the one-time count of
the physical rows. Every intermediate count is the length of a suffix. -/
theorem original_query_mesh_with_row_count (G : Network n m) (c : Fin G.nE → ℕ)
    (legal : ∀ e, c e ≤ RawPriceLoop.limit G.nE (OriginalQueryBudget.rowBudget G)) :
    let D := graphSize G
    let T := 1+Nat.clog 2 D
    let p := SparseValue.objectiveVector G c
    let B := BoundedQuery.ratio G (BoundedQuery.upper c)
    (countRows (rows G)).ops + meshOps G p B ≤ 200004*D*(D.sqrt+1)*T ∧
    (∀ head tail, rows G = head ++ tail → (countRows tail).value.size ≤ 5*T) ∧
    (∀ q, meshFromRowCount (countRows (rows G)).value q = meshPrecision G q) := by
  let D := graphSize G
  let T := 1+Nat.clog 2 D
  let p := SparseValue.objectiveVector G c
  let B := BoundedQuery.ratio G (BoundedQuery.upper c)
  let R := (rows G).length
  obtain ⟨_, _, rle⟩ := size_bounds G
  change R ≤ 4*D at rle
  have h1 : 1 ≤ (D.sqrt+1)*T := Nat.mul_pos (by omega) (by dsimp only [T]; omega)
  have h2 := Nat.mul_le_mul_left D h1
  simp only [Nat.mul_one] at h2
  have bound := (original_query_mesh G c legal).1
  change meshOps G p B ≤ 200000*D*(D.sqrt+1)*T at bound
  refine ⟨?_, ?_, ?_⟩
  · rw [(countRows_spec _).2]
    change R + meshOps G p B ≤ 200004*D*(D.sqrt+1)*T
    nlinarith only [bound, rle, h2]
  · intro a b e
    rw [(countRows_spec _).1]
    have rb := congrArg List.length e
    change R = (a++b).length at rb
    rw [List.length_append] at rb
    have sz := monomial_size b.length D 2 1 (by simp; omega)
    change b.length.size ≤ 5*T
    dsimp only [T]
    omega
  · intro q
    rw [(countRows_spec _).1]
    rfl

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier.RoundedWork
