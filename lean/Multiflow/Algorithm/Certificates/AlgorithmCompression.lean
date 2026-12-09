import Multiflow.Algorithm.Certificates.AlgorithmCompressionParity
import Multiflow.Model.Networks.Residual

/-! Reserving integer path multiplicities starts from a rational path
decomposition on the original graph. Every output still uses the original edge
identities. Reserved integer multiplicities are stored in binary-sized natural
numbers, one per input record. -/

namespace Multiflow.AlgorithmCompression
variable {G : Instance}

/-- Rational feasibility for a given list of weighted paths on the input. -/
structure Feasible (F : Stock G ℚ) : Prop where
  nonnegative : ∀ x ∈ F, 0 ≤ x.2
  amount : ∀ k, Stock.amount F k = (G.demand k : ℚ)
  load : ∀ e, Stock.load F e ≤ (G.capacity e : ℚ)

def reserved (F : Stock G ℚ) : NatStock G :=
  F.map fun pw => (pw.1, ⌊pw.2⌋₊)

def remainders (F : Stock G ℚ) : Stock G ℚ :=
  F.map fun pw => (pw.1, pw.2 - (⌊pw.2⌋₊ : ℚ))

def quota (F : Stock G ℚ) (k : Commodity) : Nat :=
  G.demand k - (reserved F).amount k

def remainingCapacity (F : Stock G ℚ) (e : Fin G.nE) : Nat :=
  G.capacity e - (reserved F).load e

/-- Round a residual load up to the least nonnegative integer with the
prescribed parity. The parity correction adds at most one. -/
def roundCapacity (u : ℚ) (previous : Nat) : Nat :=
  let t := ⌈u⌉₊
  if t % 2 = previous % 2 then t else t + 1

theorem round_spec (u : ℚ) (n : Nat) :
    u ≤ (roundCapacity u n : ℚ) ∧ roundCapacity u n % 2 = n % 2 ∧
    roundCapacity u n ≤ ⌈u⌉₊ + 1 ∧
    ∀ k : Nat, u ≤ (k : ℚ) → k % 2 = n % 2 → roundCapacity u n ≤ k := by
  have h := Nat.le_ceil u
  by_cases eqn : ⌈u⌉₊ % 2 = n % 2 <;> simp only [roundCapacity,eqn,if_true,if_false]
  · exact ⟨h,trivial,by omega, fun k hk _ => Nat.ceil_le.mpr hk⟩
  · refine ⟨?_,by omega,le_rfl,?_⟩
    · push_cast
      linarith
    · intro k hk parity
      have := Nat.ceil_le.mpr hk
      omega

def capacity (F : Stock G ℚ) (e : Fin G.nE) : Nat :=
  roundCapacity (Stock.load (remainders F) e) (remainingCapacity F e)

def graph (F : Stock G ℚ) : Instance :=
  G.withData (capacity F) (quota F)

def residualStock (F : Stock G ℚ) : Stock (graph F) ℚ :=
  (remainders F).map fun pw => (pw.1.withData (capacity F) (quota F), pw.2)

/-- Restore the original half-unit list without expanding integer reservations
into unit copies. -/
def restore (F : Stock G ℚ) (T : NatStock (graph F)) : NatStock G :=
  T.map (fun pw => (pw.1.forgetData, pw.2)) ++ Residual.doubleWeights (reserved F)

@[simp] theorem reserved_length (F : Stock G ℚ) : (reserved F).length = F.length := by
  simp [reserved]

@[simp] theorem residual_length (F : Stock G ℚ) : (residualStock F).length = F.length := by
  simp [residualStock,remainders]

@[simp] theorem restore_length (F : Stock G ℚ) (T : NatStock (graph F)) :
    (restore F T).length = T.length + F.length := by
  simp [restore,Residual.doubleWeights]

private theorem fraction_bounds {w : ℚ} (hw : 0 ≤ w) :
    0 ≤ w - (⌊w⌋₊ : ℚ) ∧ w - (⌊w⌋₊ : ℚ) < 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hw), by linarith [Nat.lt_floor_add_one w]⟩

private theorem weighted_split (F : Stock G ℚ) (keep : Route G → Bool)
    (hn : ∀ x ∈ F, 0 ≤ x.2) :
    Stock.weightWhere F keep = ((Stock.weightWhere (reserved F) keep : Nat) : ℚ) +
      Stock.weightWhere (remainders F) keep ∧ 0 ≤ Stock.weightWhere (remainders F) keep ∧
      Stock.weightWhere (remainders F) keep ≤ (F.length : ℚ) := by
  induction F with
  | nil => simp [reserved,remainders,Stock.weightWhere]
  | cons pw rest ih =>
    obtain ⟨p,w⟩ := pw
    obtain ⟨eqn,lo,hi⟩ := ih (fun z hz => hn z (List.mem_cons_of_mem _ hz))
    have ⟨nonneg,lt⟩ := fraction_bounds (w := w) (hn (p,w) (by simp))
    simp only [reserved,remainders,List.map_cons,Stock.weightWhere,List.length_cons,
      Nat.cast_add,Nat.cast_one] at *
    by_cases yes : keep p = true <;> simp [yes] <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem residual_load_bound (F : Stock G ℚ) (hf : Feasible F) (e : Fin G.nE) :
    Stock.load (remainders F) e ≤ (F.length:ℚ) :=
  (weighted_split F (fun p=>p.uses e) hf.nonnegative).2.2

theorem reserved_amount (F : Stock G ℚ) (hf : Feasible F) (k : Commodity) :
    (reserved F).amount k ≤ G.demand k := by
  obtain ⟨eqn,lo,_⟩ := weighted_split F (fun p => decide (p.commodity = k)) hf.nonnegative
  change Stock.amount F k = ((reserved F).amount k : ℚ) + Stock.amount (remainders F) k at eqn
  change 0 ≤ Stock.amount (remainders F) k at lo
  exact_mod_cast (show ((reserved F).amount k : ℚ) ≤ (G.demand k : ℚ) by
    linarith [hf.amount k])

theorem reserved_load (F : Stock G ℚ) (hf : Feasible F) (e : Fin G.nE) :
    (reserved F).load e ≤ G.capacity e := by
  obtain ⟨eqn,lo,_⟩ := weighted_split F (fun p => p.uses e) hf.nonnegative
  change Stock.load F e = ((reserved F).load e : ℚ) + Stock.load (remainders F) e at eqn
  change 0 ≤ Stock.load (remainders F) e at lo
  exact_mod_cast (show ((reserved F).load e : ℚ) ≤ (G.capacity e : ℚ) by
    linarith [hf.load e])

theorem remainder_amount (F : Stock G ℚ) (hf : Feasible F) (k : Commodity) :
    Stock.amount (remainders F) k = (quota F k : ℚ) := by
  obtain ⟨eqn,_,_⟩ := weighted_split F (fun p => decide (p.commodity = k)) hf.nonnegative
  change Stock.amount F k = ((reserved F).amount k : ℚ) + Stock.amount (remainders F) k at eqn
  rw [quota,Nat.cast_sub (reserved_amount F hf k)]
  linarith [hf.amount k]

theorem capacity_spec (F : Stock G ℚ) (hf : Feasible F) (e : Fin G.nE) :
    Stock.load (remainders F) e ≤ (capacity F e : ℚ) ∧
    capacity F e % 2 = remainingCapacity F e % 2 ∧
    capacity F e ≤ remainingCapacity F e ∧ capacity F e ≤ F.length + 1 ∧
    ∀ k : Nat, Stock.load (remainders F) e ≤ (k : ℚ) →
      k % 2 = remainingCapacity F e % 2 → capacity F e ≤ k := by
  obtain ⟨eqn,_,small⟩ := weighted_split F (fun p => p.uses e) hf.nonnegative
  change Stock.load F e = ((reserved F).load e : ℚ) + Stock.load (remainders F) e at eqn
  have ub : Stock.load (remainders F) e ≤ (remainingCapacity F e : ℚ) := by
    rw [remainingCapacity,Nat.cast_sub (reserved_load F hf e)]
    linarith [hf.load e]
  have hceil : ⌈Stock.load (remainders F) e⌉₊ ≤ F.length := Nat.ceil_le.mpr small
  obtain ⟨lo,parity,round,minimal⟩ := round_spec (Stock.load (remainders F) e) (remainingCapacity F e)
  exact ⟨lo,parity,minimal _ ub rfl,le_trans round (Nat.add_le_add_right hceil 1),minimal⟩

theorem euler_iff (F : Stock G ℚ) (hf : Feasible F) :
    (graph F).JointEuler ↔ G.JointEuler := by
  let H := G.withData (remainingCapacity F) (quota F)
  have hsub : H.JointEuler ↔ G.JointEuler :=
    subtract_stock_euler (reserved F) (fun e => Nat.sub_add_cancel (reserved_load F hf e))
      (fun k => Nat.sub_add_cancel (reserved_amount F hf k))
  have hround : (H.withData (capacity (G := G) F) (quota (G := G) F)).JointEuler ↔ H.JointEuler :=
    Instance.jointEuler_withData_iff (fun e => (capacity_spec F hf e).2.1) (fun _ => rfl)
  exact hround.trans hsub

theorem residual_feasible (F : Stock G ℚ) (hf : Feasible F) :
    Feasible (residualStock F) := by
  constructor
  · intro pw h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hr
    exact (fraction_bounds (hf.nonnegative orig ho)).1
  · intro k
    exact (Stock.weightWhere_map (remainders F) (fun p => p.withData (capacity F) (quota F))
      id rfl (fun _ _ => rfl) (fun p => decide (p.commodity = k))).trans (remainder_amount F hf k)
  · intro e
    have h := Stock.weightWhere_map (remainders F) (fun p => p.withData (capacity F) (quota F))
      id rfl (fun _ _ => rfl) (fun p => p.uses e)
    exact le_trans h.le (capacity_spec F hf e).1

theorem Feasible.real {F : Stock G ℚ} (hf : Feasible F) : G.FractionallyFeasible := by
  let T : RealStock G := F.map fun pw => (pw.1,(pw.2 : ℝ))
  have same (keep : Route G → Bool) : Stock.weightWhere T keep = ((Stock.weightWhere F keep : ℚ) : ℝ) :=
    Stock.weightWhere_map F id (fun w : ℚ => (w : ℝ)) (by simp) (by simp) _
  refine ⟨T,?_,?_,?_⟩
  · intro pw h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    change (0 : ℝ) ≤ (r.2 : ℝ)
    exact_mod_cast hf.nonnegative r hr
  · intro k
    calc T.amount k = ((Stock.amount F k : ℚ) : ℝ) := same _
         _ = _ := by exact_mod_cast hf.amount k
  · intro e
    calc T.load e = ((Stock.load F e : ℚ) : ℝ) := same _
         _ ≤ _ := by exact_mod_cast hf.load e

theorem restore_correct (F : Stock G ℚ) (hf : Feasible F) (T : NatStock (graph F))
    (hq : ∀ k, T.amount k = 2 * (graph F).demand k)
    (hc : ∀ e, T.load e ≤ 2 * (graph F).capacity e) :
    (∀ k, (restore F T).amount k = 2 * G.demand k) ∧
    (∀ e, (restore F T).load e ≤ 2 * G.capacity e) := by
  let back : NatStock G := T.map fun pw => (pw.1.forgetData, pw.2)
  constructor
  · intro k
    change (back ++ Residual.doubleWeights (reserved F)).amount k = _
    have hb : back.amount k = T.amount k :=
      Stock.weightWhere_map T Route.forgetData id rfl (fun _ _ => rfl) _
    rw [NatStock.amount_append,hb,hq,show (Residual.doubleWeights (reserved F)).amount k =
      2 * (reserved F).amount k from Residual.sum_doubleWeights _ _]
    change 2 * (G.demand k - (reserved F).amount k) + _ = _
    have := reserved_amount F hf k
    omega
  · intro e
    change (back ++ Residual.doubleWeights (reserved F)).load e ≤ _
    have hb : back.load e = T.load e :=
      Stock.weightWhere_map T Route.forgetData id rfl (fun _ _ => rfl) _
    rw [NatStock.load_append,hb,show (Residual.doubleWeights (reserved F)).load e =
      2 * (reserved F).load e from Residual.sum_doubleWeights _ _]
    have hi : T.load e ≤ 2 * capacity F e := hc e
    have cap : capacity F e ≤ G.capacity e - (reserved F).load e := (capacity_spec F hf e).2.2.1
    have := reserved_load F hf e
    omega

theorem restore_feasible (F : Stock G ℚ) (hf : Feasible F) :
    (graph F).HalfIntegrallyFeasible → G.HalfIntegrallyFeasible := by
  rintro ⟨T,hq,hc⟩
  exact ⟨restore F T, restore_correct F hf T hq hc⟩

end Multiflow.AlgorithmCompression
