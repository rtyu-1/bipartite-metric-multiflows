import Multiflow.Model.Networks.DoubleCliqueModel
import Multiflow.Optimization.Pricing.DoubleCliqueSimpleQueryCount
import Mathlib.Data.List.Nodup
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Physical sizes of the parity-rounded residual input. Each positive tail
fits below one unit. Its ceiling on an edge is bounded by the number of
tails using that physical edge. Thus the crossing-gadget degree bound can
be obtained directly from the simplicity of 'Route', even in a multigraph. -/
namespace Multiflow.DoubleClique.SimpleQueryCount

variable {n m : ℕ} {G : Network n m}

private def tick (u v : Fin G.nV) : ℕ := if u=v then 1 else 0
private def ends (v : Fin G.nV) (e : Fin G.nE) : ℕ :=
  tick (G.edge e).1 v + tick (G.edge e).2 v

private theorem degree_eq (c : Fin G.nE → ℕ) (v : Fin G.nV) :
    degree G c v = ∑ e, ends v e * c e := by
  unfold degree
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (G.edge e).1=v <;> by_cases k : (G.edge e).2=v <;>
    simp [ends, tick, h, k, Nat.add_mul, two_mul]

private theorem count_edges (es : List (Fin G.nE)) (v : Fin G.nV) :
    (∑ e, ends v e * es.count e) = (es.map (ends v)).sum := by
  induction es with
  | nil => simp
  | cons j js ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, Nat.mul_add, Finset.sum_add_distrib]
    rw [ih]
    simp [mul_ite, beq_iff_eq, add_comm]

private theorem walk_ends {u z : Fin G.nV} (ss : List (Fin G.nE × Fin G.nV))
    (walk : G.WalksTo u ss z) (v : Fin G.nV) :
    ((ss.map Prod.fst).map (ends v)).sum + tick u v + tick z v =
      2*(u :: ss.map Prod.snd).count v := by
  induction ss generalizing u with
  | nil =>
    change u=z at walk
    subst z
    by_cases h : u=v <;> simp [tick,List.count_cons,beq_iff_eq,two_mul,h]
  | cons p ss ih =>
    rcases p with ⟨e,w⟩
    obtain ⟨j,rest⟩ := walk
    have h := ih rest
    have he : ends v e = tick u v + tick w v := by
      rcases j with j|j <;> simp [ends,j,add_comm]
    simp only [List.map_cons, List.sum_cons, he, List.count_cons, beq_iff_eq] at h ⊢
    unfold tick at *
    split_ifs at * <;> omega

private theorem route_ports (p : Route G) (v : Fin G.nV) :
    degree G (fun e => if p.uses e then 1 else 0) v ≤ 2 := by
  rw [degree_eq]
  let es := p.steps.map Prod.fst
  have use (e : Fin G.nE) : (if p.uses e then 1 else 0) ≤ es.count e := by
    by_cases h : p.uses e = true
    · have hmem : e ∈ es := List.contains_iff_mem.mp h
      simpa [h] using List.count_pos_iff.mpr hmem
    · simp [h]
  calc
    _ ≤ ∑ e, ends v e * es.count e :=
      Finset.sum_le_sum (fun e _ => Nat.mul_le_mul_left _ (use e))
    _ = _ := count_edges es v
    _ ≤ 2 := by
      have walk := walk_ends p.steps p.walksTo v
      have once := List.nodup_iff_count_le_one.mp p.simple v
      dsimp [es]
      omega

/-- Number of tail routes using a physical edge. -/
def tailCount (F : Stock G) (e : Fin G.nE) : Nat :=
  (F.map fun a => if a.1.uses e then 1 else 0).sum

private theorem tailCount_le (F : Stock G) (e : Fin G.nE) : tailCount F e ≤ F.length := by
  induction F with
  | nil => simp [tailCount]
  | cons a F ih =>
    by_cases h : a.1.uses e = true <;> simp [tailCount,h] at * <;> omega

private theorem load_le_count (F : Stock G) (small : ∀ a ∈ F, a.2 ≤ 1) (e : Fin G.nE) :
    load F e ≤ (tailCount F e : ℝ) := by
  induction F with
  | nil => simp [load,tailCount]
  | cons a F ih =>
    have rest := ih (fun z hz => small z (.tail _ hz))
    have head := small a List.mem_cons_self
    by_cases h : a.1.uses e = true <;> simp [load,tailCount,h] at * <;> linarith

private theorem count_degree (F : Stock G) (v : Fin G.nV) :
    degree G (tailCount F) v ≤ 2*F.length := by
  induction F with
  | nil => simp [degree,tailCount]
  | cons a F ih =>
    have head := route_ports a.1 v
    rw [degree_eq] at head ih ⊢
    simp only [tailCount, List.map_cons, List.sum_cons, Nat.mul_add, Finset.sum_add_distrib] at *
    simp only [List.length_cons]
    omega

/-- Bits specify the parities of the generator's residual supply. The
only remainder computed here is on the bounded ceiling of the tail load. -/
noncomputable def roundedCapacity (F : Stock G) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) : Nat :=
  let k := ⌈load F e⌉₊
  if k%2 = (parity e).val then k else k+1

theorem roundedCapacity_mod (F : Stock G) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    roundedCapacity F parity e % 2 = (parity e).val := by
  have b := (parity e).isLt
  unfold roundedCapacity
  dsimp only
  split <;> omega

theorem roundedCapacity_spec (F : Stock G) (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    load F e ≤ (roundedCapacity F parity e : ℝ) ∧
    ∀ k : Nat, load F e ≤ (k : ℝ) → k%2 = (parity e).val → roundedCapacity F parity e ≤ k := by
  have ceilBound := Nat.le_ceil (load F e)
  unfold roundedCapacity
  dsimp only
  constructor
  · split <;> push_cast <;> linarith
  · intro k hk hp
    have c := Nat.ceil_le.mpr hk
    split <;> omega

/-- Actual parity tags may be passed in from generator decomposition. -/
def HasCapacityParity (c : Fin G.nE → Nat) (p : Fin G.nE → Fin 2) : Prop :=
  ∀ e, c e % 2 = (p e).val

theorem rounded_optimal {F : Stock G} {c : Fin G.nE → Nat} {p : Fin G.nE → Fin 2}
    (opt : Optimal G c F) (parity : HasCapacityParity c p) :
    Optimal G (roundedCapacity F p) F := by
  have sub (e : Fin G.nE) : roundedCapacity F p e ≤ c e :=
    (roundedCapacity_spec F p e).2 (c e) (opt.1.2 e) (parity e)
  refine ⟨⟨opt.1.1, fun e => (roundedCapacity_spec F p e).1⟩, ?_⟩
  intro H feasible
  exact opt.2 H ⟨feasible.1, fun e => (feasible.2 e).trans (by exact_mod_cast sub e)⟩

theorem rounded_innerEuler (F : Stock G) {c : Fin G.nE → Nat} {p : Fin G.nE → Fin 2}
    (euler : InnerEuler G c) (parity : HasCapacityParity c p) :
    InnerEuler G (roundedCapacity F p) := by
  intro v ordinary
  have partialSums (s : Finset (Fin G.nE)) :
      (∑ e ∈ s, ends v e * roundedCapacity F p e)%2 =
      (∑ e ∈ s, ends v e * c e)%2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s fresh ih =>
      rw [Finset.sum_insert fresh,Finset.sum_insert fresh,Nat.add_mod,ih,Nat.add_mod (ends v e*c e)]
      rw [Nat.mul_mod,Nat.mul_mod (ends v e) (c e),roundedCapacity_mod,parity]
  have same := partialSums Finset.univ
  rw [← degree_eq, ← degree_eq] at same
  exact Nat.even_iff.mpr (same.trans (Nat.even_iff.mp (euler v ordinary)))

private theorem rounded_le_count (F : Stock G) (small : ∀ a ∈ F, a.2 ≤ 1)
    (parity : Fin G.nE → Fin 2) (e : Fin G.nE) :
    roundedCapacity F parity e ≤ tailCount F e + 1 := by
  have h := Nat.ceil_le.mpr (load_le_count F small e)
  unfold roundedCapacity
  dsimp only
  split <;> omega

theorem rounded_edge_le (F : Stock G) (small : ∀ a ∈ F, a.2 ≤ 1) (card : F.length ≤ G.nE)
    (parity : Fin G.nE → Fin 2) (e : Fin G.nE) : roundedCapacity F parity e ≤ G.nE+1 := by
  have h := rounded_le_count F small parity e
  have k := tailCount_le F e
  omega

theorem rounded_degree_le (F : Stock G) (small : ∀ a ∈ F, a.2 ≤ 1) (card : F.length ≤ G.nE)
    (parity : Fin G.nE → Fin 2) (v : Fin G.nV) : degree G (roundedCapacity F parity) v ≤ 4*G.nE := by
  have base := count_degree F v
  rw [degree_eq] at base ⊢
  have maxEnds (e : Fin G.nE) : ends v e ≤ 2 := by
    unfold ends tick
    split_ifs <;> decide
  have single : (∑ e : Fin G.nE, ends v e) ≤ 2*G.nE := by
    calc
      _ ≤ ∑ _e : Fin G.nE, 2 := Finset.sum_le_sum (fun e _ => maxEnds e)
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ ∑ e, ends v e * (tailCount F e + 1) :=
      Finset.sum_le_sum (fun e _ => Nat.mul_le_mul_left _ (rounded_le_count F small parity e))
    _ ≤ 4*G.nE := by simp only [Nat.mul_add, Nat.mul_one, Finset.sum_add_distrib]; omega

private theorem handshaking (c : Fin G.nE → ℕ) :
    (∑ v, degree G c v) = 2 * ∑ e, c e := by
  unfold degree
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [Finset.sum_add_distrib,two_mul]

theorem rounded_total_ports (F : Stock G) (small : ∀ a ∈ F, a.2 ≤ 1) (card : F.length ≤ G.nE)
    (parity : Fin G.nE → Fin 2) :
    (∑ v, degree G (roundedCapacity F parity) v) ≤ 2*G.nE*(G.nE+1) := by
  rw [handshaking, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _e : Fin G.nE, (G.nE+1) := Finset.sum_le_sum (fun e _ => rounded_edge_le F small card parity e)
    _ = _ := by simp

/-- Feed the degree list of the physical residual graph directly into the
query budget. The remaining size input is just the number of graph and
four-port gadget entries used by the implementation. -/
noncomputable def sizedTailRun (r : Run) (F : Stock G)
    (small : ∀ a ∈ F, a.2 ≤ 1) (card : F.length ≤ G.nE)
    (parity : Fin G.nE → Fin 2) (C : Nat)
    (gadget : r.window+1 ≤ C*(1+2*G.nV+G.nE*(G.nE+1) +
      2*((List.ofFn (degree G (roundedCapacity F parity))).map (fun d => d*d)).sum)) :
    SizedGenerator G.nV G.nE C where
  toRun := r
  degrees := List.ofFn (degree G (roundedCapacity F parity))
  localDegree := by
    intro d hd
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hd
    exact rounded_degree_le F small card parity v
  ports := by
    rw [List.sum_ofFn]
    exact rounded_total_ports F small card parity
  gadget := gadget

end Multiflow.DoubleClique.SimpleQueryCount
