import Multiflow.Optimization.Pricing.DoubleCliqueSparseGap
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSwitch
import Batteries.Tactic.OpenPrivate

/-! The sparse LP's all-fours point is an exact center for a computed
auxiliary objective. Cooling this objective allows a one-step transfer to
a small multiple of the physical objective. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier

open Multiflow.AlgorithmArithmeticSparse
open Newton.Schedule (squared squared_nonneg squared_sub budget budget_pos small_scaled)
open private Multiflow.AlgorithmArithmeticSparse.Newton.sum_abs_bound from Multiflow.Optimization.Pricing.AlgorithmArithmeticAuxiliary
open private Multiflow.AlgorithmArithmeticSparse.lower_charge from Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticSparseEnergy
open private Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.cauchy Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.pairing_sub from Multiflow.Optimization.Pricing.AlgorithmArithmeticSwitch
variable {n m : ℕ}

/-- Exact auxiliary objective from the physical rows at the starting point. -/
def seed (G : Network n m) : Work (Vec (dim G)) :=
  (prepare (start G) (rows G)).bind fun rs => Newton.rhs rs (Vector.replicate _ 0)

private theorem seed_coord (G : Network n m) (i : Fin (dim G)) :
    (seed G).value[i.val] = (((rows G).map (weighted (start G))).map
      (fun r => coefficient r.terms i / r.slack)).sum := by
  simp [seed,Work.bind,(prepare_spec (start G) _).1,Newton.rhs_value]

theorem seed_energy (G : Network n m) :
    energy G (start G) (direction G (start G) (seed G).value).value = 0 := by
  let y := (direction G (start G) (seed G).value).value
  let rs := (rows G).map (weighted (start G))
  have zero (i : Fin (dim G)) : (product rs y).value[i.val] = 0 := by
    calc
      _ = Newton.operator rs (AlgorithmArithmeticCG.coordinates y) i :=
        congrFun (Newton.realizes _ _) i
      _ = 0 := by
        change Newton.operator rs (AlgorithmArithmeticCG.coordinates
          (direction G (start G) (seed G).value).value) i = _
        rw [direction_correct G (start_interior G),seed_coord]; ring
  rw [energy_eq]
  change pairing y (product rs y).value = 0
  simp only [pairing,zero,mul_zero,Finset.sum_const_zero]

theorem seed_ops (G : Network n m) :
    (seed G).ops ≤ dim G + 8*(rows G).length := by
  have w := widths G
  simp only [seed,Work.bind,(prepare_spec (start G) _).1,(prepare_spec (start G) _).2,
    Newton.rhs_ops,entries,List.map_map,Function.comp_def,weighted,List.length_map]
  omega

/-- An integer bound for the initial objective. Its bit length is logarithmic
in the size of the boxed LP. -/
def coolingRatio (G : Network n m) := 256 * (1 + dim G * (3*(rows G).length)^2)

theorem seed_bound (G : Network n m) : budget (seed G).value ≤ coolingRatio G := by
  let rs := (rows G).map (weighted (start G))
  have en : entries rs ≤ 3*(rows G).length := by
    simpa only [rs,entries,List.map_map,Function.comp_def,weighted] using widths G
  let B : ℚ := (3*(rows G).length : ℕ)
  have coord (i : Fin (dim G)) : |(seed G).value[i.val]| ≤ B := by
    rw [seed_coord]
    apply (Multiflow.AlgorithmArithmeticSparse.Newton.sum_abs_bound rs i ?_).trans (by dsimp only [B]; exact_mod_cast en)
    intro r hr
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp hr
    exact start_slack G c h
  have bound (i : Fin (dim G)) : (seed G).value[i.val]*(seed G).value[i.val] ≤ B^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (coord i) 2
    rwa [sq_abs,pow_two ((seed G).value[i.val])] at h
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  change 256*(1+pairing (seed G).value (seed G).value) ≤ _
  unfold pairing coolingRatio
  push_cast
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  dsimp only [B] at total
  push_cast at total
  linarith

/-- The lower bound alone for each coordinate of the (0,8) box controls
Euclidean norm by the sparse Hessian norm. -/
theorem box_coercive (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (p : Vec (dim G)) : squared p / 64 ≤ energy G x p := by
  rw [energy_eq,pairing_product]
  let f := fun c : Constraint (dim G) => contribution p p (weighted x c)
  have nonneg (c : Constraint (dim G)) : 0 ≤ f c :=
    div_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have limits (j : Fin (dim G)) : 0 < x[j.val] ∧ x[j.val] < 8 := by
    have mem (r : Constraint (dim G)) (hr : r ∈ [lower j,upper j]) : r ∈ rows G :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,hr⟩)
    have l := inter _ (mem _ List.mem_cons_self)
    have u := inter _ (mem (upper j) (by simp))
    rw [lower_slack] at l; rw [upper_slack] at u
    exact ⟨l,by linarith⟩
  have boxes (xs : List (Fin (dim G))) :
      (xs.map (fun i => p[i.val]*p[i.val]/64)).sum ≤ ((xs.flatMap (fun i => [lower i,upper i])).map f).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have lower := Multiflow.AlgorithmArithmeticSparse.lower_charge (x:=x) p a (limits a).1 (limits a).2
      change _ ≤ f _ at lower
      have upper := nonneg (upper a)
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
      linarith
  have b := boxes (List.finRange (dim G))
  change _ ≤ (((rows G).map (weighted x)).map (contribution p p)).sum
  rw [List.map_map]
  change _ ≤ ((rows G).map f).sum
  rw [rows,List.map_append,List.sum_append]
  apply le_trans _ (le_add_of_nonneg_left (List.sum_nonneg fun a ha => by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha; exact nonneg r))
  convert b using 1
  unfold squared pairing
  simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [←List.toFinset_finRange (dim G),List.sum_toFinset _ (List.nodup_finRange _)]

theorem change_bound (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q p : Vec (dim G)) :
    energy G x (direction G x p).value ≤
      2*energy G x (direction G x q).value+128*squared (Newton.difference q p) := by
  let y := (direction G x q).value
  let z := (direction G x p).value
  let a := relative G x z
  let b := relative G x y
  let A := energy G x z
  let B := energy G x y
  let D := squared (Newton.difference q p)
  let h := ∑ j : RowIndex G,a j*b j
  let u := pairing z (Newton.difference q p)
  have old := tested G inter q z
  have newton := tested G inter p z
  have eqn : A=h+u := by
    change h=_ at old
    change (∑ j : RowIndex G,a j*a j)=_ at newton
    have au : u=pairing z q-pairing z p := Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.pairing_sub ..
    change (∑ j : RowIndex G,(a j)^2)=h+u
    simp only [sq]
    linarith
  have oh : h^2≤A*B := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hn : 0≤A := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have nn : 0≤D := squared_nonneg _
  have norm : squared z≤64*A := by
    have hz := box_coercive G inter z
    change squared z/64≤A at hz
    linarith
  have u2 : u^2≤64*A*D := (Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.cauchy z (Newton.difference q p)).trans (mul_le_mul_of_nonneg_right norm nn)
  have total : A^2≤A*(2*B+128*D) := by
    calc
      A^2 = (h+u)^2 := congrArg (·^2) eqn
      _ ≤ 2*h^2+2*u^2 := by nlinarith [sq_nonneg (h-u)]
      _ ≤ _ := by nlinarith [oh,u2]
  by_cases zero : A=0
  · change A ≤ 2*B+128*D
    rw [zero]
    have bn : 0≤B := Finset.sum_nonneg fun _ _=>sq_nonneg _
    linarith
  · rw [pow_two] at total
    exact le_of_mul_le_mul_left total (lt_of_le_of_ne hn (Ne.symm zero))


/-- One Newton update after changing to the true objective. -/
def recenter (G : Network n m) (x q : Vec (dim G)) : Work (Vec (dim G)) :=
  let y := direction G x q
  ⟨Newton.shift x y.value,y.ops+dim G⟩

theorem recenter_scaled (G : Network n m) {x q p : Vec (dim G)}
    (inter : interior G x) (old : energy G x (direction G x q).value ≤ 1/64)
    (qsmall : squared q ≤ 1/65536) (psmall : squared p ≤ 1/65536) :
    let w := (recenter G x p).value
    interior G w ∧ energy G w (direction G w p).value ≤ 1/64 := by
  have close : squared (Newton.difference q p) ≤ 1/16384 := by
    linarith only [squared_sub q p,qsmall,psmall]
  have update := change_bound G inter q p
  have temp : energy G x (direction G x p).value ≤ 1/8 := by linarith only [old,close,update]
  have fixed := full_step_contraction G inter p (lt_of_le_of_lt temp (by norm_num))
  have nn : 0 ≤ energy G x (direction G x p).value := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have cross := mul_nonneg (sub_nonneg.mpr temp)
    (show 0 ≤ 1/8 + energy G x (direction G x p).value by linarith)
  exact ⟨fixed.1,fixed.2.trans (by nlinarith only [cross])⟩

namespace Schedule

open Newton.Schedule (State steps factor factor_pos target_decay)

def cold (G : Network n m) : Work (State (dim G)) :=
  (seed G).bind fun a =>
    run G (factor .decay (rows G).length) (start G,a) (steps (rows G).length (coolingRatio G))

private theorem cold_spec (G : Network n m) :
    Centered G (cold G).value ∧ squared (cold G).value.2 ≤ 1/65536 := by
  let a := (seed G).value
  let r := (rows G).length
  let s : State (dim G) := (start G,a)
  let R : ℚ := coolingRatio G
  have b : budget a ≤ R := seed_bound G
  have pos : 0 < R := (budget_pos a).trans_le b
  have centered : Centered G s := ⟨start_interior G, (seed_energy G).le.trans (by norm_num)⟩
  refine ⟨run_centered G .decay s centered _,?_⟩
  change squared (run G (factor .decay r) s (steps r R)).value.2 ≤ _
  rw [run_objective]
  apply small_scaled _ (pow_nonneg (factor_pos .decay r).le _)
  exact (target_decay r R pos).trans (one_div_le_one_div_of_le (budget_pos _) b)

/-- The ratio B bounds 256(1+||p||²). Scale by its reciprocal and take
one centering step on the true objective. -/
def startTarget (G : Network n m) (p : Vec (dim G)) (B : ℕ) : Work (Vec (dim G)) :=
  (cold G).bind fun s =>
    let w := recenter G s.1 (Newton.scale (1/(B:ℚ)) p)
    ⟨w.value,1+dim G+w.ops⟩

theorem initialize_centered (G : Network n m) (p : Vec (dim G)) (B : ℕ)
    (bound : budget p ≤ B) :
    Centered G ((startTarget G p B).value,Newton.scale (1/(B:ℚ)) p) := by
  have h := cold_spec G
  have pos : 0 < (B:ℚ) := (budget_pos p).trans_le bound
  apply recenter_scaled G h.1.1 h.1.2 h.2
  exact small_scaled _ (one_div_pos.mpr pos).le
    (one_div_le_one_div_of_le (budget_pos p) bound)

/-- A complete local LP invocation with a graph-sized bound B for the
objective vector. The charge includes both scalings of the target vector. -/
def pricePoint (G : Network n m) (p : Vec (dim G)) (B : ℕ) : Work (Vec (dim G)) :=
  (startTarget G p B).bind fun x =>
    let out := pricePhase G p x (1/(B:ℚ))
    ⟨out.value.1,1+dim G+out.ops⟩

theorem pricePoint_gap (G : Network n m) (p : Vec (dim G)) (B : ℕ)
    (bound : budget p ≤ B) :
    let x := (pricePoint G p B).value
    interior G x ∧ ∀ w, (∀ r ∈ rows G, 0 ≤ slack r w) →
      pairing x p - pairing w p < 1/2 :=
  run_price G p _ _ (one_div_pos.mpr ((budget_pos p).trans_le bound))
    (initialize_centered G p B bound)

theorem pricePoint_ops (G : Network n m) (p : Vec (dim G)) (B : ℕ) :
    let d := dim G
    let r := (rows G).length
    let C := 81*((1+k n m)*(1+G.nV+G.nE))^2
    let i := steps r (coolingRatio G)
    let j := steps r (4*((r:ℚ)+1)/(1/(B:ℚ)))
    (pricePoint G p B).ops ≤ 2+4*d+8*r+C+(i+j)*(2*d+C) := by
  let d := dim G
  let r := (rows G).length
  let C := 81*((1+k n m)*(1+G.nV+G.nE))^2
  let i := steps r (coolingRatio G)
  let j := steps r (4*((r:ℚ)+1)/(1/(B:ℚ)))
  let a := seed G
  let c := run G (factor .decay r) (start G,a.value) i
  let q := Newton.scale (1/(B:ℚ)) p
  let w := direction G c.value.1 q
  let x := Newton.shift c.value.1 w.value
  let f := pricePhase G p x (1/(B:ℚ))
  have aops : a.ops ≤ d+8*r := seed_ops G
  have cops : c.ops ≤ i*(2*d+C) := run_ops G _ _ _
  have wops : w.ops ≤ C := direction_quadratic G _ _
  have fops : f.ops ≤ j*(2*d+C) := pricePhase_ops G _ _ _
  change (a.ops+c.ops+(1+d+(w.ops+d))+(1+d+f.ops)) ≤ 2+4*d+8*r+C+(i+j)*(2*d+C)
  rw [Nat.add_mul]
  omega

/-- For physical capacities bounded by U, the same polynomial ratio can
be supplied before the solver runs. Zero entries are permitted. -/
theorem budget_of_abs {d U : ℕ} (p : Vec d) (bound : ∀ i : Fin d, |p[i.val]| ≤ (U:ℚ)) :
    budget p ≤ (256*(1+d*U^2) : ℕ) := by
  have one (i : Fin d) : p[i.val]*p[i.val] ≤ (U:ℚ)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
    rwa [sq_abs,pow_two (p[i.val])] at h
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change 256*(1+pairing p p) ≤ _
  unfold pairing
  push_cast
  linarith

end Schedule

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier
