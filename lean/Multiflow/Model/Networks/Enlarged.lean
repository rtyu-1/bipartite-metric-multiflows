import Multiflow.Model.Networks.Model
import Multiflow.Model.Networks.ChangeData
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange

/-! Half-integer quotas with integer terminal degrees. Supply capacities stay
at the original scale throughout. -/
namespace Multiflow
namespace Enlarged

/-- In these definitions `G.demand k` stores twice the desired quota. -/
def IntegralDegrees (G : Instance) : Prop := ∀ v, G.demandDegree v % 2 = 0

def JointEuler (G : Instance) : Prop :=
  ∀ v, (G.supplyDegree v + G.demandDegree v / 2) % 2 = 0

def FractionallyFeasible (G : Instance) : Prop :=
  ∃ F : RealStock G, (∀ x ∈ F, 0 ≤ x.2) ∧
    (∀ k, 2 * F.amount k = (G.demand k : ℝ)) ∧ ∀ e, F.load e ≤ (G.capacity e : ℝ)

def HalfIntegrallyFeasible (G : Instance) : Prop :=
  ∃ F : NatStock G, (∀ k, F.amount k = G.demand k) ∧ ∀ e, F.load e ≤ 2 * G.capacity e

def Existence : Prop :=
  ∀ G : Instance, IntegralDegrees G → JointEuler G → FractionallyFeasible G →
    HalfIntegrallyFeasible G

def sixSum (d : Commodity → Nat) : Nat := (Commodity.all.map d).sum

private theorem sum_finRange {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ j, f j := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

private theorem row_sum {n : Nat} (v : Fin n) (d : Nat) :
    (∑ w : Fin n, if v = w then d else 0) = d := by
  rw [Finset.sum_eq_single v]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp

/-- The supply handshake identity counts both ends of every physical edge. -/
theorem supply_handshake (G : Instance) :
    (∑ v, G.supplyDegree v) = 2 * ∑ e, G.capacity e := by
  simp only [Instance.supplyDegree, sum_finRange]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, row_sum, two_mul]

private theorem list_sum_interchange {ι α : Type} [Fintype ι] (ks : List α) (f : α → ι → Nat) :
    (∑ v : ι, (ks.map fun k => f k v).sum) = (ks.map fun k => ∑ v : ι, f k v).sum := by
  induction ks <;> simp [Finset.sum_add_distrib, *]

theorem demand_handshake (G : Instance) :
    (∑ v, G.demandDegree v) = 2 * sixSum G.demand := by
  unfold Instance.demandDegree sixSum
  rw [list_sum_interchange]
  simp only [Finset.sum_add_distrib, row_sum]
  induction Commodity.all <;> simp [*, two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Even supply parity leaves an even total sum of the six quota numerators. -/
theorem total_even {G : Instance} (hi : IntegralDegrees G) (he : JointEuler G) :
    sixSum G.demand % 2 = 0 := by
  have mul_sum (f : Fin G.nV → Nat) : 2 * ∑ v, f v = ∑ v, 2 * f v := by
    simp [two_mul, Finset.sum_add_distrib]
  have halves : (∑ v, G.demandDegree v / 2) = sixSum G.demand := by
    have h : 2 * (∑ v, G.demandDegree v / 2) = 2 * sixSum G.demand := by
      rw [mul_sum, ← demand_handshake]
      apply Finset.sum_congr rfl
      intro v _
      have hv := hi v
      omega
    omega
  have full : (∑ v, (G.supplyDegree v + G.demandDegree v / 2)) =
      2 * ∑ v, (G.supplyDegree v + G.demandDegree v / 2) / 2 := by
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hv := he v
    omega
  rw [Finset.sum_add_distrib, supply_handshake, halves] at full
  omega

private theorem degree0 (G : Instance) (s : Bool) :
    G.demandDegree (G.terminal s 0) = G.demand ⟨s,.p01⟩ + G.demand ⟨s,.p02⟩ := by
  have eqt {b c : Bool} {i j : Fin 3} : G.terminal b i = G.terminal c j ↔ b=c ∧ i=j :=
    ⟨G.terminal_injective, fun ⟨hb,hi⟩ => by cases hb; cases hi; rfl⟩
  cases s <;> simp [Instance.demandDegree, Commodity.all, Instance.source, Instance.target,
    Pair.left, Pair.right, eqt]

private theorem degree1 (G : Instance) (s : Bool) :
    G.demandDegree (G.terminal s 1) = G.demand ⟨s,.p01⟩ + G.demand ⟨s,.p12⟩ := by
  have eqt {b c : Bool} {i j : Fin 3} : G.terminal b i = G.terminal c j ↔ b=c ∧ i=j :=
    ⟨G.terminal_injective, fun ⟨hb,hi⟩ => by cases hb; cases hi; rfl⟩
  cases s <;> simp [Instance.demandDegree, Commodity.all, Instance.source, Instance.target,
    Pair.left, Pair.right, eqt]

/-- All three pair numerators in a triangle have the same parity. -/
theorem triangle_parity {G : Instance} (hi : IntegralDegrees G) (s : Bool) (p : Pair) :
    G.demand ⟨s,p⟩ % 2 = G.demand ⟨s,.p01⟩ % 2 := by
  have h₀ := hi (G.terminal s 0)
  have h₁ := hi (G.terminal s 1)
  rw [degree0] at h₀
  rw [degree1] at h₁
  cases p <;> omega

/-- The two triples also have the same parity type. -/
theorem synchronized {G : Instance} (hi : IntegralDegrees G) (he : JointEuler G)
    (k l : Commodity) : G.demand k % 2 = G.demand l % 2 := by
  have h := total_even hi he
  simp only [sixSum, Commodity.all, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at h
  have h02 := triangle_parity hi false .p02
  have h12 := triangle_parity hi false .p12
  have h02' := triangle_parity hi true .p02
  have h12' := triangle_parity hi true .p12
  obtain ⟨s,p⟩ := k
  obtain ⟨t,q⟩ := l
  rw [triangle_parity hi s p, triangle_parity hi t q]
  cases s <;> cases t <;> omega

theorem zero_forces_integral {G : Instance} (hi : IntegralDegrees G) (he : JointEuler G)
    {k : Commodity} (hk : G.demand k = 0) (l : Commodity) : G.demand l % 2 = 0 := by
  rw [synchronized hi he l k, hk]

/-- Embed original integer quotas in the enlarged notation by doubling the stored
numerators only. Supply capacities and path-weight units stay fixed. -/
def embed (G : Instance) : Instance := G.withData G.capacity (fun k => 2 * G.demand k)

theorem demandDegree_embed (G : Instance) (v : Fin G.nV) :
    (embed G).demandDegree v = 2 * G.demandDegree v := by
  unfold Instance.demandDegree
  change (Commodity.all.map fun k => (if G.source k = v then 2 * G.demand k else 0) +
    (if G.target k = v then 2 * G.demand k else 0)).sum = _
  induction Commodity.all with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h₁ : G.source k = v <;> by_cases h₂ : G.target k = v <;>
      simp [h₁,h₂] <;> omega

theorem integralDegrees_embed (G : Instance) : IntegralDegrees (embed G) := by
  intro v
  rw [demandDegree_embed]
  omega

theorem jointEuler_embed_iff (G : Instance) : JointEuler (embed G) ↔ G.JointEuler := by
  have h (v : Fin G.nV) : (embed G).supplyDegree v = G.supplyDegree v := rfl
  simp only [JointEuler, Instance.JointEuler, h, demandDegree_embed, Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rfl

private def toEmbed {G : Instance} {W : Type} (F : Stock G W) : Stock (embed G) W :=
  F.map fun x => (x.1.withData G.capacity (fun k => 2 * G.demand k), x.2)

private def ofEmbed {G : Instance} {W : Type} (F : Stock (embed G) W) : Stock G W :=
  F.map fun x => (x.1.forgetData, x.2)

private theorem to_amount {G : Instance} {W : Type} [Zero W] [Add W] (F : Stock G W) (k : Commodity) :
    Stock.amount (toEmbed F) k = Stock.amount F k :=
  Stock.weightWhere_map F (fun p => p.withData G.capacity (fun k => 2 * G.demand k)) id rfl (fun _ _ => rfl) (fun p => decide (p.commodity = k))

private theorem to_load {G : Instance} {W : Type} [Zero W] [Add W] (F : Stock G W) (e : Fin G.nE) :
    Stock.load (toEmbed F) e = Stock.load F e :=
  Stock.weightWhere_map F (fun p => p.withData G.capacity (fun k => 2 * G.demand k)) id rfl (fun _ _ => rfl) (fun p => p.uses e)

private theorem of_amount {G : Instance} {W : Type} [Zero W] [Add W]
    (F : Stock (embed G) W) (k : Commodity) : Stock.amount (ofEmbed F) k = Stock.amount F k :=
  Stock.weightWhere_map F _ id rfl (fun _ _ => rfl) (fun p => decide (p.commodity = k))

private theorem of_load {G : Instance} {W : Type} [Zero W] [Add W]
    (F : Stock (embed G) W) (e : Fin G.nE) : Stock.load (ofEmbed F) e = Stock.load F e :=
  Stock.weightWhere_map F _ id rfl (fun _ _ => rfl) (fun p => p.uses e)

theorem fractional_embed_iff (G : Instance) : FractionallyFeasible (embed G) ↔ G.FractionallyFeasible := by
  constructor
  · rintro ⟨F,hn,hq,hc⟩
    refine ⟨ofEmbed F, ?_, ?_, fun e => (of_load F e).le.trans (hc e)⟩
    · intro x hx
      obtain ⟨y, hy,rfl⟩ := List.mem_map.mp hx
      exact hn y hy
    · intro k
      have h := hq k
      change 2 * Stock.amount F k = ((2 * G.demand k : Nat) : ℝ) at h
      simpa [RealStock.amount, of_amount] using h
  · rintro ⟨F,hn,hq,hc⟩
    refine ⟨toEmbed F, ?_, ?_, fun e => (to_load F e).le.trans (hc e)⟩
    · intro x hx
      obtain ⟨y, hy,rfl⟩ := List.mem_map.mp hx
      exact hn y hy
    · intro k
      change 2 * Stock.amount (toEmbed F) k = ((2 * G.demand k : Nat) : ℝ)
      simp [to_amount, (hq k : Stock.amount F k = _)]

theorem halfIntegral_embed_iff (G : Instance) :
    HalfIntegrallyFeasible (embed G) ↔ G.HalfIntegrallyFeasible := by
  constructor
  · rintro ⟨F,hq,hc⟩
    exact ⟨ofEmbed F, fun k => (of_amount F k).trans (hq k), fun e => (of_load F e).le.trans (hc e)⟩
  · rintro ⟨F,hq,hc⟩
    exact ⟨toEmbed F, fun k => (to_amount F k).trans (hq k), fun e => (to_load F e).le.trans (hc e)⟩

theorem original_of_enlarged (h : Existence) : DoubleTriangleExistence :=
  fun G he hf => (halfIntegral_embed_iff G).mp
    (h (embed G) (integralDegrees_embed G) ((jointEuler_embed_iff G).mpr he)
      ((fractional_embed_iff G).mpr hf))

def halve (G : Instance) := G.withData G.capacity (fun k => G.demand k / 2)

theorem embed_halve {G : Instance} (h : ∀ k, G.demand k % 2 = 0) :
    embed (halve G) = G := by
  have hd : (fun k => 2 * (G.demand k / 2)) = G.demand := by
    funext k
    have := h k
    omega
  change {G with demand := fun k => 2 * (G.demand k / 2)} = G
  rw [hd]

/-- Given the original theorem, the all-even enlarged instances already follow. -/
theorem half_of_even_of_original (h : DoubleTriangleExistence) {G : Instance}
    (ha : ∀ k, G.demand k % 2 = 0) (he : JointEuler G) (hf : FractionallyFeasible G) :
    HalfIntegrallyFeasible G := by
  rw [← embed_halve ha] at he hf ⊢
  exact (halfIntegral_embed_iff _).mpr (h _ ((jointEuler_embed_iff _).mp he)
    ((fractional_embed_iff _).mp hf))

/-- The extra case needed by the enlarged induction is exactly the synchronized
odd case. This reduction uses the original half-grid unit in both directions. -/
theorem existence_iff : Existence ↔ DoubleTriangleExistence ∧
    ∀ G : Instance, (∀ k, G.demand k % 2 = 1) → IntegralDegrees G → JointEuler G →
      FractionallyFeasible G → HalfIntegrallyFeasible G := by
  constructor
  · exact fun h => ⟨original_of_enlarged h, fun G _ => h G⟩
  · rintro ⟨h,ho⟩ G hi he hf
    by_cases h0 : G.demand ⟨false,.p01⟩ % 2 = 0
    · exact half_of_even_of_original h (fun k => (synchronized hi he k _).trans h0) he hf
    · apply ho G _ hi he hf
      intro k
      have hp := synchronized hi he k ⟨false,.p01⟩
      omega

end Enlarged
end Multiflow
