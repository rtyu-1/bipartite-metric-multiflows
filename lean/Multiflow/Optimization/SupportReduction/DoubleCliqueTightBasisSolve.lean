import Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityRayStock

/-! Recover an exact rational multiflow on a supplied physical support.
The Gram–Schmidt frame used for original pricing already retains the
coefficients of every physical path and slack column. Reuse them, check the
residual and the coefficient signs, and discard the slack columns on output.
On independent supports this test succeeds exactly for targets in the cone. -/
namespace Multiflow.DoubleClique.TightBasisSolve

open CapacityRays RawPriceProgress RawPriceProjection
open private frame Decomp applyFrame frame_work apply_work expand rows rows_expand dot dot_expand
  dot_decomp zero_norm from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
variable {n m : ℕ} {G : Network n m}

/-- The columns use the actual physical edge IDs. A slack column is twice a
coordinate unit vector, in the same convention as the original-price loop. -/
def combination (rs : List (Ray G)) (a : Fin rs.length → ℚ) (e : Fin G.nE) : ℚ :=
  ∑ i, a i * column (rs.get i) e

structure Solution (rs : List (Ray G)) (c : Fin G.nE → ℕ) where
  coeff : Vector ℚ rs.length
  nonnegative : ∀ i : Fin rs.length, 0 ≤ coeff[i]
  represents : ∀ e, combination rs (fun i => coeff[i]) e = c e

/-- A successful check exposes its exact path and slack multiplicities. -/
def Solution.pool {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c) : Pool G :=
  rows rs (fun i => s.coeff[i])

theorem Solution.pool_spec {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c) :
    s.pool.map Prod.fst = rs ∧ (∀ z ∈ s.pool, 0 ≤ z.2) ∧ ∀ e, represented s.pool e = c e := by
  refine ⟨?_,?_,fun e => (rows_expand ..).trans (s.represents e)⟩
  · simp [Solution.pool,rows,List.map_ofFn,Function.comp_def,List.ofFn_get]
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact s.nonnegative i

/-- Dropping the slack rows produces a rational optimal path table whenever
the given support consists of tight columns at an admissible physical length. -/
theorem Solution.physical {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c)
    (l : Fin G.nE → ℝ) (adm : Admissible G l) (tight : ∀ r ∈ rs, r.Tight l) :
    (rationalStock s.pool).length ≤ rs.length ∧
    Optimal G c (stock s.pool) ∧ value (stock s.pool) = dualCost G c l := by
  obtain ⟨same,nn,rep⟩ := s.pool_spec
  have size : s.pool.length = rs.length := by simpa using congrArg List.length same
  exact ⟨(stock_count _).trans_eq size,
    stock_optimal c s.pool l nn rep adm (fun z hz _ => tight _ (same ▸ List.mem_map_of_mem hz))⟩

/-- Stop testing at the first failing coordinate; count each test performed. -/
private def scan (test : α → Bool) : List α → Bool × ℕ
  | [] => (true,0)
  | i::is => if test i then
      let tail := scan test is
      (tail.1,tail.2+1)
    else (false,1)

private theorem scan_spec (test : α → Bool) (is : List α) :
    ((scan test is).1 = true ↔ ∀ i ∈ is, test i = true) ∧ (scan test is).2 ≤ is.length := by
  induction is with
  | nil => simp [scan]
  | cons i is ih =>
    cases h : test i <;> simp [scan,h,ih.1,ih.2]

private theorem all_fin (test : Fin d → Bool) :
    (scan test (List.finRange d)).1 = true ↔ ∀ i, test i = true := by
  simp [(scan_spec test (List.finRange d)).1,List.mem_finRange]

private def checked (rs : List (Ray G)) (c : Fin G.nE → ℕ)
    (d : Decomp rs (fun e => (c e : ℚ))) : Option (Solution rs c) × ℕ :=
  let residual (e : Fin G.nE) := decide ((Decomp.residual d)[e] = 0)
  let signs (i : Fin rs.length) := decide (0 ≤ (Decomp.coeff d)[i])
  let r := scan residual (List.finRange G.nE)
  if hr : r.1 = true then
    let a := scan signs (List.finRange rs.length)
    if ha : a.1 = true then
      (some ⟨Decomp.coeff d,fun i => of_decide_eq_true ((all_fin signs).mp ha i),
        fun e => by
          have z : (Decomp.residual d)[e] = 0 := of_decide_eq_true ((all_fin residual).mp hr e)
          simpa only [z,zero_add,combination,expand] using (Decomp.split d e).symm⟩,r.2+a.2)
    else (none,r.2+a.2)
  else (none,r.2)

private theorem checked_work (rs : List (Ray G)) (c : Fin G.nE → ℕ)
    (d : Decomp rs (fun e => (c e : ℚ))) : (checked rs c d).2 ≤ G.nE+rs.length := by
  have h {k : ℕ} (f : Fin k → Bool) : (scan f (List.finRange k)).2 ≤ k := by
    simpa using (scan_spec f (List.finRange k)).2
  unfold checked
  dsimp only
  split
  · split <;> exact Nat.add_le_add (h _) (h _)
  · exact (h _).trans (Nat.le_add_right _ _)

/-- The algorithm uses only the physical support and target capacities.
Its counter includes reading the original columns, building and applying
the projection frame, and testing the residual and the coefficient signs. -/
def recover (rs : List (Ray G)) (c : Fin G.nE → ℕ) : Option (Solution rs c) × ℕ :=
  let f := frame rs
  let data := applyFrame f.1 (fun e => (c e : ℚ))
  let answer := checked rs c data.1
  (answer.1, f.2+data.2+answer.2)

theorem recover_work (rs : List (Ray G)) (c : Fin G.nE → ℕ) (size : rs.length ≤ G.nE) :
    (recover rs c).2 ≤ 24*(G.nE+1)^3 := by
  let f := frame rs
  let data := applyFrame f.1 (fun e => (c e : ℚ))
  have a := (frame_work rs size).trans (Nat.mul_le_mul_right _ size)
  have b := (apply_work f.1 (fun e => (c e : ℚ)) size).trans (Nat.mul_le_mul_right _ size)
  have d := checked_work rs c data.1
  change f.2 + data.2 + (checked rs c data.1).2 ≤ _
  change f.2 ≤ _ at a
  change data.2 ≤ _ at b
  nlinarith only [a,b,d,size,Nat.zero_le G.nE,Nat.zero_le (G.nE^2),Nat.zero_le (G.nE^3)]

private theorem represented_residual (rs : List (Ray G)) (c : Fin G.nE → ℕ)
    (d : Decomp rs (fun e => (c e : ℚ))) (a : Fin rs.length → ℚ)
    (rep : ∀ e, combination rs a e = c e) : ∀ e : Fin G.nE, (Decomp.residual d)[e] = 0 := by
  let w := fun e : Fin G.nE => (Decomp.residual d)[e]
  have ortho (v : Fin rs.length → ℚ) : dot w (expand rs v) = 0 := dot_expand rs w v (Decomp.orth d)
  have target : (fun e => (c e : ℚ)) = expand rs a := funext (fun e => (rep e).symm)
  have same := dot_decomp w (fun e => (c e : ℚ)) w (expand rs (fun i => (Decomp.coeff d)[i]))
    (Decomp.split d) (ortho _)
  have rhs : dot w (fun e => (c e : ℚ)) = 0 := by rw [target]; exact ortho a
  exact zero_norm w (same.symm.trans rhs)

private theorem unique_coeff (rs : List (Ray G))
    (indep : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)))
    (a b : Fin rs.length → ℚ) (same : ∀ e, combination rs a e = combination rs b e) : a = b := by
  have z : (∑ i, (a i-b i) • column (rs.get i)) = (0 : Fin G.nE → ℚ) := by
    funext e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply]
    exact sub_eq_zero.mpr (same e)
  exact funext fun i => sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp indep) _ z i)

/-- Independent columns spanning the target with nonnegative coefficients
are enough for success. The coefficients are only a witness in this proof. -/
theorem recover_complete (rs : List (Ray G)) (c : Fin G.nE → ℕ)
    (indep : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)))
    (a : Fin rs.length → ℚ) (nn : ∀ i, 0 ≤ a i) (rep : ∀ e, combination rs a e = c e) :
    ∃ s, (recover rs c).1 = some s ∧ ∀ i : Fin rs.length, s.coeff[i] = a i := by
  let d := (applyFrame (frame rs).1 (fun e => (c e : ℚ))).1
  have zero := represented_residual rs c d a rep
  have eq := unique_coeff rs indep (fun i => (Decomp.coeff d)[i]) a (fun e => by
    have h := Decomp.split d e
    rw [zero,zero_add] at h
    exact h.symm.trans (rep e).symm)
  have r := (all_fin (fun e : Fin G.nE => decide ((Decomp.residual d)[e] = 0))).2 (by simp [zero])
  have s := (all_fin (fun i : Fin rs.length => decide (0 ≤ (Decomp.coeff d)[i]))).2 (fun i => by
    exact decide_eq_true (show 0 ≤ (Decomp.coeff d)[i] from (congrFun eq i).symm ▸ nn i))
  change ∃ sol, (checked rs c d).1 = some sol ∧ ∀ i : Fin rs.length, sol.coeff[i] = a i
  simp only [checked,r,s,dif_pos,Option.some.injEq]
  exact ⟨_,rfl,congrFun eq⟩

/-- On independent columns the computed test decides nonnegative cone
membership, including the empty support. -/
theorem recover_some_iff (rs : List (Ray G)) (c : Fin G.nE → ℕ)
    (indep : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i))) :
    (∃ sol, (recover rs c).1 = some sol) ↔
      ∃ a : Fin rs.length → ℚ, (∀ i, 0 ≤ a i) ∧ ∀ e, combination rs a e = c e := by
  constructor
  · rintro ⟨sol,_⟩
    exact ⟨fun i => sol.coeff[i],sol.nonnegative,sol.represents⟩
  · rintro ⟨a,nn,rep⟩
    obtain ⟨sol,success,_⟩ := recover_complete rs c indep a nn rep
    exact ⟨sol,success⟩

/-- A physical tight basis containing the target determines the returned
optimal path table, and the solve takes cubic arithmetic work on this input. -/
theorem recover_optimal (rs : List (Ray G)) (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ)
    (adm : Admissible G l) (tight : ∀ r ∈ rs, r.Tight l)
    (indep : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)))
    (inside : ∃ a : Fin rs.length → ℚ, (∀ i, 0 ≤ a i) ∧ ∀ e, combination rs a e = c e) :
    (recover rs c).2 ≤ 24*(G.nE+1)^3 ∧ ∃ sol, (recover rs c).1 = some sol ∧
      (rationalStock sol.pool).length ≤ G.nE ∧ Optimal G c (stock sol.pool) ∧
      value (stock sol.pool) = dualCost G c l := by
  have size : rs.length ≤ G.nE := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using indep.fintype_card_le_finrank
  obtain ⟨sol,success⟩ := (recover_some_iff rs c indep).2 inside
  obtain ⟨sparse,best,obj⟩ := sol.physical l adm tight
  exact ⟨recover_work rs c size,sol,success,sparse.trans size,best,obj⟩

end Multiflow.DoubleClique.TightBasisSolve
