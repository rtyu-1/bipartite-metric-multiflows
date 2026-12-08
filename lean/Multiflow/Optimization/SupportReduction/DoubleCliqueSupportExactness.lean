import Multiflow.Optimization.Rounding.DoubleCliqueGridPricing
import Multiflow.Optimization.SupportReduction.DoubleCliqueSupportDenominator

/-! Precision amplification for recovering exact physical flows from one
grid-pricing table. All capacities and path multiplicities stay compressed. -/
namespace Multiflow.DoubleClique.SupportExactness

open Finset CapacityRays Island Island.EdgePriceQuery RawPriceProgress
open private reward_pool from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceProgress
variable {n m : ℕ} {G : Network n m}

def scaled (L : ℕ) (c : Fin G.nE → ℕ) : Fin G.nE → ℕ :=
  let t := Vector.ofFn (fun e => L*c e)
  fun e => t[e]

@[simp] theorem scaled_apply (L : ℕ) (c : Fin G.nE → ℕ) (e) : scaled (G:=G) L c e = L*c e :=
  Vector.getElem_ofFn e.isLt

theorem bill_scaled (L : ℕ) (c : Fin G.nE → ℕ) (f : Pinned G) :
    bill (scaled (G:=G) L c) f = L*bill c f := by
  simp [bill,Finset.mul_sum,mul_assoc]

/-- Divide all physical path and slack coefficients by the amplification factor. -/
def divide (L : ℕ) (rs : Pool G) : Pool G := rs.map fun z => (z.1,z.2/L)

private theorem represented_divide (L : ℕ) (rs : Pool G) (e : Fin G.nE) :
    represented (divide L rs) e = represented rs e / L := by
  induction rs with
  | nil => simp [divide,represented]
  | cons z rs ih =>
    change z.2 / L * _ + represented (divide L rs) e = (_ + represented rs e) / L
    rw [ih,add_div]
    ring

private theorem reward_divide (L : ℕ) (rs : Pool G) :
    reward (divide L rs) = reward rs / L := by
  induction rs with
  | nil => simp [divide,reward]
  | cons z rs ih =>
    change z.2 / L * _ + reward (divide L rs) = (_ + reward rs) / L
    rw [ih,add_div]
    ring

/-- Only the supplied grid paths and the physical edge slack variables occur. -/
def candidates (hn : 0<n) (hm : 0<m) (L : ℕ) (c : Fin G.nE → ℕ) : Pool G :=
  let caps := Vector.ofFn (fun e => L*c e)
  let b (e : Fin G.nE) := caps[e]
  let a := OptimizedPricing.GridPricing.reply hn hm b
  divide L (pool b a.den a.paths)

theorem candidates_spec (hn : 0<n) (hm : 0<m) (L : ℕ) (hL : 0<L) (c : Fin G.nE → ℕ) :
    let f := (OptimizedPricing.GridPricing.reply hn hm (scaled (G:=G) L c)).label
    let rs := candidates hn hm L c
    f ∈ minimizers G c ∧ (∀ z ∈ rs, 0 ≤ z.2) ∧ (∀ e, represented rs e = c e) ∧
      ((bill c f : ℚ) - reward rs) * L < 1 := by
  let b := scaled (G:=G) L c
  let a := OptimizedPricing.GridPricing.reply hn hm b
  let ps := pool b a.den a.paths
  change a.label ∈ minimizers G c ∧ (∀ z ∈ divide L ps, 0 ≤ z.2) ∧
    (∀ e, represented (divide L ps) e = c e) ∧ _
  have pos : (0:ℚ)<L := by exact_mod_cast hL
  refine ⟨(minimum_iff ..).2 (fun g => ?_),?_,?_,?_⟩
  · have h := (minimum_iff b a.label).mp a.minimizes g
    simpa only [b,bill_scaled,Nat.mul_le_mul_left_iff hL] using h
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact div_nonneg (pool_nonnegative b a.den a.paths a.valid w hw) pos.le
  · intro e
    rw [represented_divide,represented_pool]
    simp [b,mul_comm (L:ℚ),mul_div_cancel_right₀ _ pos.ne']
  · change ((bill c a.label : ℚ) - reward (divide L ps)) * L < 1
    rw [reward_divide,sub_mul,div_mul_cancel₀ _ pos.ne']
    have gap := a.gap
    rw [show bill b a.label = L * bill c a.label from bill_scaled .., Nat.cast_mul,
      ←reward_pool] at gap
    dsimp only [ps]
    linarith

/-- An integral scaled gap which lies strictly below one vanishes. The
denominator bound belongs to the recovered basic stock, independently of
the denominator used by grid pricing. -/
theorem exact_of_small_gap (dual : ℕ) (near gain : ℚ) (L D : ℕ)
    (Dpos : 0 < D) (Dle : D ≤ L) (upper : gain ≤ dual) (improve : near ≤ gain)
    (precise : ((dual:ℚ)-near)*L < 1) (integral : ∃ z : ℤ, gain * D = z) :
    gain = dual := by
  obtain ⟨z,hz⟩ := integral
  have pos : (0:ℚ)<D := by exact_mod_cast Dpos
  have dd : (D:ℚ) ≤ L := by exact_mod_cast Dle
  have nn := sub_nonneg.mpr upper
  have small : ((dual:ℚ)-gain)*D < 1 := calc
    _ ≤ ((dual:ℚ)-gain)*L := mul_le_mul_of_nonneg_left dd nn
    _ ≤ ((dual:ℚ)-near)*L := mul_le_mul_of_nonneg_right (sub_le_sub_left improve _) (by positivity)
    _ < _ := precise
  have nonneg := mul_nonneg nn pos.le
  rw [sub_mul,hz] at small nonneg
  have lo : (0:ℤ) ≤ (dual:ℤ)*D-z := by exact_mod_cast nonneg
  have hi : (dual:ℤ)*D-z < 1 := by exact_mod_cast small
  have eq : (dual:ℤ)*D-z = 0 := by omega
  have c : (dual:ℚ)*D-z = 0 := by exact_mod_cast eq
  apply (mul_left_inj' pos.ne').mp
  linarith

private theorem stock_reward (rs : Pool G) :
    (reward rs : ℝ) = 2*value (stock rs) := by
  induction rs with
  | nil => simp [reward,stock,rationalStock,value]
  | cons z rs ih =>
    obtain ⟨r,a⟩ := z
    cases r with
    | path p =>
      change ((a * (2*(dist p.src p.dst:ℚ)) + reward rs : ℚ):ℝ) =
        2*((dist p.src p.dst:ℝ)*(a:ℝ)+value (stock rs))
      rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,ih]
      ring
    | slack e =>
      change ((a * (2*0) + reward rs : ℚ):ℝ) = 2*value (stock rs)
      simpa using ih

private theorem row_bound (r : Ray G) (e : Fin G.nE) : r.column e ≤ 2 := by
  cases r <;> simp [Ray.column] <;> split <;> omega

private theorem gain_integral (rs : Pool G) (c : Fin G.nE → ℕ)
    (ind : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i).1))
    (rep : ∀ e, represented rs e = c e) :
    ∃ D : ℕ, 0 < D ∧ D ≤ precision G.nE ∧ ∃ z : ℤ, reward rs * D = z := by
  let A : Matrix (Fin G.nE) (Fin rs.length) ℤ := fun e i => ((rs.get i).1.column e : ℤ)
  let x (i : Fin rs.length) := (rs.get i).2
  have mat (e i) : (A.map (Int.castRingHom ℚ)) e i = column (rs.get i).1 e := by
    simp [A,column]
  have lin : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col := by
    simpa only [Matrix.col,mat] using ind
  have sol : (A.map (Int.castRingHom ℚ)).mulVec x = (Int.castRingHom ℚ) ∘ (fun e => (c e : ℤ)) := by
    funext e
    have h := rep e
    unfold represented at h
    rw [←List.ofFn_getElem_eq_map,Fin.sum_ofFn] at h
    simpa [Matrix.mulVec,dotProduct,A,x,column,mul_comm,List.get_eq_getElem] using h
  obtain ⟨D,pos,bound,num⟩ := basic_denominator A (fun e => (c e : ℤ)) x (fun e i => by
    simpa [A,abs_of_nonneg] using (show ((rs.get i).1.column e : ℤ) ≤ 2 by exact_mod_cast row_bound _ _)) lin sol
  choose t ht using num
  refine ⟨D,pos,bound,∑ i, t i * (2*((rs.get i).1.reward:ℤ)),?_⟩
  unfold reward
  rw [←List.ofFn_getElem_eq_map,Fin.sum_ofFn,Finset.sum_mul]
  push_cast
  refine sum_congr rfl (fun i _ => ?_)
  change x i * (2*_) * D = _
  rw [mul_right_comm,ht]
  rfl
  
/-- Any independent, feasible output of a reward-nondecreasing support
reduction of the amplified grid table is an exact optimal rational stock. -/
theorem exact_basic (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (rs : Pool G)
    (ind : LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i).1))
    (nn : ∀ z ∈ rs, 0 ≤ z.2) (rep : ∀ e, represented rs e = c e)
    (improve : reward (candidates hn hm (precision G.nE) c) ≤ reward rs) :
    let f := (OptimizedPricing.GridPricing.reply hn hm (scaled (G:=G) (precision G.nE) c)).label
    rs.length ≤ G.nE ∧ Optimal G c (stock rs) ∧
      value (stock rs) = dualCost G c (lengthOf (G:=G) f.val) := by
  let f := (OptimizedPricing.GridPricing.reply hn hm (scaled (G:=G) (precision G.nE) c)).label
  have cert := candidates_spec hn hm (precision G.nE) (precision_pos _) c
  have feas : Feasible G c (stock rs) := ⟨stock_nonnegative rs nn,fun e => by
    simpa [rep] using stock_load_le rs nn e⟩
  have adm := pinned_admissible f.val f.property
  have dual := weakDuality adm feas
  have price := bill_cast c f
  have val := stock_reward rs
  have upper : reward rs ≤ (bill c f : ℚ) := by
    exact_mod_cast (show (reward rs : ℝ) ≤ (bill c f : ℝ) by
      change value (stock rs) ≤ pinnedCost c f at dual
      linarith)
  obtain ⟨D,pos,small,integral⟩ := gain_integral rs c ind rep
  have eq := exact_of_small_gap (bill c f) _ _ _ D pos small upper improve cert.2.2.2 integral
  have same : value (stock rs) = dualCost G c (lengthOf (G:=G) f.val) := by
    have real : (reward rs : ℝ) = (bill c f : ℝ) := by exact_mod_cast eq
    change value (stock rs) = pinnedCost c f
    linarith
  exact ⟨by simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    using ind.fintype_card_le_finrank,optimal_of_dual adm feas same,same⟩

/-- Once the returned stock attains its label's bill, every positive row
lies on the face of every original minimizing label. Zero rows are allowed. -/
theorem positive_tight_of_exact (c : Fin G.nE → ℕ) (rs : Pool G) (f : Pinned G)
    (nn : ∀ z ∈ rs, 0 ≤ z.2)
    (rep : ∀ e, represented rs e = c e)
    (val : value (stock rs) = dualCost G c (lengthOf (G:=G) f.val)) :
    ∀ g ∈ minimizers G c, ∀ z ∈ rs, 0 < z.2 → z.1.Tight (lengthOf (G:=G) g.val) := by
  have eq : reward rs = (bill c f : ℚ) := by
    have v := stock_reward rs
    have dual := bill_cast c f
    change value (stock rs) = pinnedCost c f at val
    exact_mod_cast (show (reward rs : ℝ) = (bill c f : ℝ) by linarith)
  have gap (g) (hg : g ∈ minimizers G c) : (bill c g : ℚ) - reward rs ≤ 0 := by
    rw [eq]
    exact sub_nonpos.mpr (by exact_mod_cast (minimum_iff _ _).mp hg f)
  exact fun g hg _ hz pos => heavy_tight c c rs 0 nn rep gap hz pos g hg

end Multiflow.DoubleClique.SupportExactness
