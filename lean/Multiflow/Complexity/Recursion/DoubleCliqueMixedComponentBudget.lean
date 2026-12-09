import Multiflow.Complexity.Recursion.DoubleCliqueMixedTreeCredit

/-! Combine the actual connected calls. Every positive component except
possibly one has at most half the parent's score. Its smaller query price
pays the fixed cost of visiting it at the parent's dimension. -/
namespace Multiflow.DoubleClique.Island.MixedComponentBudget
open BridgeTreeCredit
variable {α : Type}

private theorem half_price {s b : ℕ} (pos : 0<s) (half : 2*s≤b) : 2*localPrice s≤localPrice b := by
  have sq : 2*(s+1)^2≤(b+1)^2 := by
    have h := Nat.pow_le_pow_left (show 2*s+1≤b+1 by omega) 2
    have h2 : 1≤s*s := Nat.mul_pos pos pos
    nlinarith only [h,h2]
  have roots := Nat.add_le_add_right (Nat.sqrt_le_sqrt (show s+1≤b+1 by omega)) 1
  unfold localPrice
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul sq roots

private theorem monotone {s b : ℕ} (le : s≤b) : localPrice s≤localPrice b := by
  have grow : s+1≤b+1 := by omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_left grow 2) (Nat.add_le_add_right (Nat.sqrt_le_sqrt grow) 1)

private theorem member_le (size : α→ℕ) {xs : List α} {x : α} (mem : x∈xs) :
    size x≤(xs.map size).sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨x,mem,rfl⟩)

private def exception (size : α→ℕ) (b : ℕ) (x : α) := decide (size x=0 ∨ b<2*size x)

private theorem few (size : α→ℕ) (xs : List α) (b : ℕ) (budget : (xs.map size).sum≤b)
    (pos : ∀x∈xs,0<size x) : (xs.filter (exception size b)).length≤1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change size x+(xs.map size).sum≤b at budget
    by_cases big : b<2*size x
    · have clear : xs.filter (exception size b)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have le := member_le size hy
        have p := pos y (List.mem_cons_of_mem _ hy)
        have small : 2*size y≤b := by omega
        simp [exception,Nat.ne_of_gt p,Nat.not_lt.mpr small]
      have hit : exception size b x=true := by simp [exception,big]
      simp [List.filter_cons,hit,clear]
    · have no : exception size b x=false := by have p := pos x (List.mem_cons_self ..);simp [exception,big,Nat.ne_of_gt p]
      simpa [List.filter_cons,no] using ih (by omega) (fun y hy => pos y (List.mem_cons_of_mem _ hy))

private theorem each (size work : α→ℕ) (frozen : α→Bool) (b K A : ℕ)
    (coef : 4*A≤K) (x : α) (s : size x≤b)
    (bounds : if frozen x then work x≤A*(size x+1)*localPrice b else
      work x≤K*size x*localPrice (size x)+A*localPrice b) :
    work x+A*(1+(if frozen x then size x else 0))*localPrice b ≤
      K*size x*localPrice b+(if exception size b x then 2*A*localPrice b else 0) := by
  let p := localPrice b
  let t := size x
  let w := work x
  change (if frozen x then w≤A*(t+1)*p else w≤K*t*localPrice t+A*p) at bounds
  change w+A*(1+(if frozen x then t else 0))*p≤K*t*p+(if exception size b x then 2*A*p else 0)
  by_cases active : frozen x=true
  · simp only [active,if_true] at bounds ⊢
    by_cases zero : t=0
    · have exc : exception size b x=true := by change decide (t=0 ∨ b<2*t)=true;simp [zero]
      simp only [zero,exc,if_true,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.mul_one] at bounds ⊢
      rw [show 2*A*p=A*p+A*p by ring]
      omega
    · have more : A≤A*t := Nat.le_mul_of_pos_right _ (by omega)
      have mult := Nat.mul_le_mul_right t coef
      have twice : A*(t+1)+A*(1+t)≤K*t := by
        simpa only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] using
          (show A*t+A+(A+A*t)≤K*t by rw [Nat.mul_assoc] at mult;omega)
      have h := Nat.mul_le_mul_right p twice
      rw [Nat.add_mul] at h
      exact (Nat.add_le_add_right bounds _).trans (h.trans (Nat.le_add_right _ _))
  · simp only [active,Bool.false_eq_true,if_false,Nat.add_zero,Nat.mul_one] at bounds ⊢
    change work x≤K*t*localPrice t+A*p at bounds
    change work x+A*p≤K*t*p+(if exception size b x then 2*A*p else 0)
    by_cases exc : exception size b x=true
    · rw [if_pos exc]
      have dom := Nat.mul_le_mul_left (K*t) (monotone s)
      change K*t*localPrice t≤K*t*p at dom
      rw [show 2*A*p=A*p+A*p by ring]
      omega
    · rw [if_neg exc,Nat.add_zero]
      have no : ¬(t=0 ∨ b<2*t) := by simpa only [exception,decide_eq_true_eq] using exc
      have clean : 0<t ∧ 2*t≤b := by omega
      have h := Nat.mul_le_mul_left (K*t) (half_price clean.1 clean.2)
      have double : 2*(K*t*localPrice t)≤K*t*p := calc
        _ = (K*t)*(2*localPrice t) := by ring
        _ ≤ _ := h
      have units := coef.trans (Nat.le_mul_of_pos_right K clean.1)
      have extra : 4*(A*p)≤K*t*p := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right p units
      omega

private theorem sum_rows (size work : α→ℕ) (frozen bad : α→Bool) (p K A : ℕ) (ys : List α)
    (row : ∀x∈ys,work x+A*(1+(if frozen x then size x else 0))*p≤
      K*size x*p+(if bad x then 2*A*p else 0)) :
    (ys.map work).sum+A*(ys.length+((ys.filter frozen).map size).sum)*p ≤
      K*(ys.map size).sum*p+(ys.filter bad).length*(2*A*p) := by
  induction ys with
  | nil => simp
  | cons x ys ih =>
    have tail := ih (fun y hy => row y (List.mem_cons_of_mem _ hy))
    have hd := row x (List.mem_cons_self ..)
    cases ok : frozen x <;> cases bc : bad x <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,ok,bc,Bool.false_eq_true,if_false,if_true,
        List.length_cons,Nat.add_zero,Nat.mul_one] at hd ⊢ <;>
      ring_nf at hd tail ⊢ <;> omega

/-- The caller provides the actual terminal scores, work and cut length.
A bridge-containing component keeps its own score times its own query
price, while a frozen component can be billed at the parent's price. -/
theorem gather (size work : α→ℕ) (frozen : α→Bool) (xs : List α) (b K A : ℕ)
    (coef : 4*A≤K) (fits : (xs.map size).sum≤b)
    (parts : xs.length≤1 ∨ ∀x∈xs,0<size x)
    (paid : ∀x∈xs,if frozen x then work x≤A*(size x+1)*localPrice b else
      work x≤K*size x*localPrice (size x)+A*localPrice b) :
    (xs.map work).sum + A*(xs.length+((xs.filter frozen).map size).sum)*localPrice b ≤
      K*(xs.map size).sum*localPrice b+2*A*localPrice b := by
  let p := localPrice b
  let bad := exception size b
  have count : (xs.filter bad).length≤1 := by
    rcases parts with h|h
    · exact (List.length_filter_le ..).trans h
    · exact few size xs b fits h
  have bound := sum_rows size work frozen bad p K A xs
    (fun x mem => each size work frozen b K A coef x ((member_le size mem).trans fits) (paid x mem))
  have extra := Nat.mul_le_mul_right (2*A*p) count
  exact bound.trans (Nat.add_le_add_left (by simpa only [Nat.one_mul] using extra) _)

end Multiflow.DoubleClique.Island.MixedComponentBudget
