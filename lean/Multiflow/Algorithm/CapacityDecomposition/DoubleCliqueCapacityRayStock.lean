import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityRays

/-! A positive combination of tight path and slack rays carries a physical
optimal stock with the same dual prices. Keep rational weights in the
algorithm and cast to reals only for the optimality specification. -/
namespace Multiflow.DoubleClique.CapacityRays
variable {n m : ℕ} {G : Network n m}

def Ray.reward : Ray G → ℕ
  | .path p => dist p.src p.dst
  | .slack _ => 0

def rationalStock : Pool G → List (Route G × ℚ)
  | [] => []
  | (.path p,a)::rs => (p,a)::rationalStock rs
  | (.slack _,_)::rs => rationalStock rs

noncomputable def stock (rs : Pool G) : Stock G :=
  (rationalStock rs).map (fun z => (z.1,(z.2:ℝ)))

theorem stock_count (rs : Pool G) : (rationalStock rs).length ≤ rs.length := by
  induction rs with
  | nil => simp [rationalStock]
  | cons row rs ih => obtain ⟨r,a⟩ := row; cases r <;> simp [rationalStock] <;> omega

theorem stock_nonnegative (rs : Pool G) (nn : ∀ z ∈ rs, 0 ≤ z.2) :
    ∀ z ∈ stock rs, 0 ≤ z.2 := by
  induction rs with
  | nil => simp [stock,rationalStock]
  | cons row rs ih =>
    have hh := nn row List.mem_cons_self
    have tail := ih (fun z hz => nn z (List.mem_cons_of_mem _ hz))
    obtain ⟨r,a⟩ := row
    cases r with
    | slack _ => exact tail
    | path p =>
      intro z mem
      rcases List.mem_cons.mp mem with rfl | rest
      · change (0:ℝ) ≤ (a:ℝ); exact_mod_cast hh
      · exact tail z rest

theorem stock_load_le (rs : Pool G) (nn : ∀ z ∈ rs, 0 ≤ z.2) (e : Fin G.nE) :
    load (stock rs) e ≤ (represented rs e : ℝ) := by
  induction rs with
  | nil => simp [stock,rationalStock,represented,load]
  | cons row rs ih =>
    have tail := ih (fun z hz => nn z (List.mem_cons_of_mem _ hz))
    have hh := nn row List.mem_cons_self
    obtain ⟨r,a⟩ := row
    cases r with
    | path p =>
      by_cases use : p.uses e = true <;>
        simpa [stock,rationalStock,represented,load,Ray.column,use] using
          (add_le_add_left tail (if p.uses e then (a:ℝ) else 0))
    | slack j =>
      have nnreal : (0:ℝ) ≤ a := by exact_mod_cast hh
      by_cases eq : j = e <;>
        simp [stock,rationalStock,represented,load,Ray.column,eq] at tail ⊢ <;> linarith

private theorem ray_value {l : Fin G.nE → ℝ} (r : Ray G) (a : ℚ) (nn : 0 ≤ a)
    (tight : 0 < a → r.Tight l) :
    (∑ e, l e * ((a:ℝ) * (r.column e : ℝ))) = (a:ℝ) * r.reward := by
  by_cases pos : 0 < a
  · cases r with
    | path p =>
      have eq : pathLength l p = (dist p.src p.dst : ℝ) := tight pos
      change _ = (a:ℝ) * (dist p.src p.dst : ℕ)
      rw [←eq, pathLength, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases used : p.uses e = true <;> simp [Ray.column,used,mul_comm]
    | slack j => simp [Ray.column,Ray.reward,ite_mul,mul_ite, ←mul_assoc, show l j = 0 from tight pos]
  · have eq := le_antisymm (le_of_not_gt pos) nn
    simp [eq]

private theorem stock_value (rs : Pool G) (nn : ∀ z ∈ rs, 0 ≤ z.2) (l : Fin G.nE → ℝ)
    (ht : ∀ z ∈ rs, 0 < z.2 → z.1.Tight l) :
    value (stock rs) = ∑ e, l e * (represented rs e : ℝ) := by
  induction rs with
  | nil => simp [stock,rationalStock,represented,value]
  | cons z rs ih =>
    have tail := ih (fun r hr => nn r (List.mem_cons_of_mem _ hr)) (fun r hr => ht r (List.mem_cons_of_mem _ hr))
    have val := ray_value z.1 z.2 (nn z List.mem_cons_self) (ht z List.mem_cons_self)
    rw [show (fun e => l e * (represented (z::rs) e:ℝ)) =
      (fun e => l e * ((z.2:ℝ) * (z.1.column e:ℝ)) + l e*(represented rs e:ℝ)) by
        funext e; simp [represented,mul_add], Finset.sum_add_distrib,val,←tail]
    obtain ⟨r,a⟩ := z
    cases r <;> simp [stock,rationalStock,value,Ray.reward,mul_comm]

theorem stock_optimal (c : Fin G.nE → ℕ) (rs : Pool G) (l : Fin G.nE → ℝ)
    (nn : ∀ z ∈ rs, 0 ≤ z.2) (equals : ∀ e, represented rs e = c e)
    (adm : Admissible G l) (tight : ∀ z ∈ rs, 0 < z.2 → z.1.Tight l) :
    Optimal G c (stock rs) ∧ value (stock rs) = dualCost G c l := by
  have eq : value (stock rs) = dualCost G c l := by simp [stock_value rs nn l tight,equals,dualCost]
  refine ⟨optimal_of_dual adm ⟨stock_nonnegative rs nn, fun e => ?_⟩ eq,eq⟩
  simpa [equals] using stock_load_le rs nn e

end Multiflow.DoubleClique.CapacityRays
