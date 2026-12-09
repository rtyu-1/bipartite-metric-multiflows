import Multiflow.Model.Networks.Minimum
import Multiflow.Existence.Reassembly.CrossingBanks
import Multiflow.Existence.Splitting.SaturatedTerminals
import Mathlib.Algebra.BigOperators.Fin

/-! Replace a full ordinary edge by four distinct physical terminal tags.
The old edge keeps its identity with capacity zero, so parallel arms and
alternate routes keep their original IDs. Shares are original integer units;
quotas store the numerators of half units. -/
namespace Multiflow.FullEdgeTags
open Gamma Minimum Finset
variable {G : Instance}

/-- The selected terminal pair is oriented along the distinguished edge,
independently in each color. Zero-mass colors may use an arbitrary pair. -/
structure Bank where
  pair : Pair
  flip : Bool
  mass : Nat

def Bank.leftEnd (B : Bank) := if B.flip then B.pair.right else B.pair.left
def Bank.rightEnd (B : Bank) := if B.flip then B.pair.left else B.pair.right

def tagEnd (G : Instance) (e : Fin G.nE) (B : Bool → Bank) (i : Fin 4) :
    Fin G.nV × Fin G.nV :=
  let g := if i = 0 ∨ i = 2 then (G.edge e).1 else (G.edge e).2
  let s := decide (2 ≤ i.val)
  (g, G.terminal s (if i = 0 ∨ i = 2 then (B s).rightEnd else (B s).leftEnd))

def tagged (G : Instance) (e : Fin G.nE) (B : Bool → Bank) : Instance :=
  { G with
    nE := G.nE + 4
    edge := Fin.addCases G.edge (tagEnd G e B)
    capacity := Fin.addCases (fun j => if j = e then 0 else G.capacity j)
      (fun i => (B (decide (2 ≤ i.val))).mass)
    demand := fun k => G.demand k + if k.pair = (B k.side).pair then 2*(B k.side).mass else 0 }

private theorem filterSum {W : Type} [AddCommMonoid W] (e : Fin G.nE) (f : Fin G.nE → W) :
    (∑ j, if j = e then 0 else f j) + f e = ∑ j, f j := by
  calc
    _ = (∑ j, if j = e then 0 else f j) + ∑ j, if j = e then f e else 0 := by simp
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro j _
      by_cases h : j = e <;> simp [h]

private theorem atTag (G : Instance) (B : Bank) (s : Bool) (v : Fin G.nV) :
    SaturatedTerminals.hit v (G.terminal s B.leftEnd) + SaturatedTerminals.hit v (G.terminal s B.rightEnd)
    = SaturatedTerminals.endpoints G v ⟨s,B.pair⟩ := by
  cases B with | mk p flip m =>
    cases flip <;> simp [Bank.leftEnd,Bank.rightEnd,SaturatedTerminals.endpoints,
      Instance.source,Instance.target,add_comm]

/-- Charge attached to true terminals by the two banks; ordinary gates
have charge zero. This charge is in original units. -/
def armIncrement (G : Instance) (B : Bool → Bank) (v : Fin G.nV) :=
  (B false).mass * SaturatedTerminals.endpoints G v ⟨false,(B false).pair⟩ +
  (B true).mass * SaturatedTerminals.endpoints G v ⟨true,(B true).pair⟩

theorem supplyDegree_tagged (e : Fin G.nE) (B : Bool → Bank)
    (full : (B false).mass + (B true).mass = G.capacity e) (v : Fin G.nV) :
    (tagged G e B).supplyDegree v = G.supplyDegree v + armIncrement G B v := by
  rw [← SaturatedTerminals.supply_charge, ← SaturatedTerminals.supply_charge]
  change (∑ i : Fin (G.nE + 4), (tagged G e B).capacity i * SaturatedTerminals.incidences (tagged G e B) v i) = _
  rw [Fin.sum_univ_add (a := G.nE) (b := 4) (fun j => (tagged G e B).capacity j * SaturatedTerminals.incidences (tagged G e B) v j)]
  let cost j := G.capacity j * SaturatedTerminals.incidences G v j
  have old : (∑ j, (tagged G e B).capacity (Fin.castAdd 4 j) *
      SaturatedTerminals.incidences (tagged G e B) v (Fin.castAdd 4 j)) =
      ∑ j, if j = e then 0 else cost j := by
    apply sum_congr rfl; intro j _
    by_cases h : j=e <;> simp [cost,tagged,SaturatedTerminals.incidences, h,Fin.addCases_left]
  rw [old, Fin.sum_univ_four]
  have off := filterSum (G := G) e cost
  unfold armIncrement
  rw [← atTag, ← atTag]
  change _ = (∑ j, cost j) + _
  rw [← off]
  have i3 : decide (2 ≤ (3 : Fin 4).val) = true := by decide
  simp [i3,tagged,tagEnd,SaturatedTerminals.incidences,Fin.addCases_right,cost,← full]
  ring

theorem demandDegree_tagged (e : Fin G.nE) (B : Bool → Bank) (v : Fin G.nV) :
    (tagged G e B).demandDegree v = G.demandDegree v + 2*armIncrement G B v := by
  rw [← SaturatedTerminals.demand_charge, ← SaturatedTerminals.demand_charge]
  let addD k := (if k.pair = (B k.side).pair then 2*(B k.side).mass else 0) *
    SaturatedTerminals.endpoints G v k
  have split : (Commodity.all.map (fun k => (tagged G e B).demand k *
      SaturatedTerminals.endpoints (tagged G e B) v k)).sum =
      (Commodity.all.map (fun k => G.demand k * SaturatedTerminals.endpoints G v k)).sum +
      (Commodity.all.map addD).sum := by
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    change (G.demand k + _) * SaturatedTerminals.endpoints G v k = _
    exact Nat.add_mul _ _ _
  rw [split]
  congr 1
  cases ha : (B false).pair <;> cases hb : (B true).pair <;>
    simp [addD,armIncrement,Commodity.all,ha,hb] <;> ring

private theorem ordinary_ne_trueSite {v : Fin G.nV} (hh : ordinary G v) (s : Bool) (i : Fin 3) :
    G.terminal s i ≠ v := by
  intro h
  have yes : (List.finRange 3).any (fun i => G.terminal false i == v || G.terminal true i == v) := by
    exact List.any_eq_true.mpr ⟨i,List.mem_finRange _,by cases s <;> simp [h]⟩
  simp [ordinary,yes] at hh

theorem increment_ordinary (B : Bool → Bank) (v : Fin G.nV) (ord : ordinary G v) :
    armIncrement G B v = 0 := by
  simp [armIncrement,SaturatedTerminals.endpoints,SaturatedTerminals.hit,
    Instance.source,Instance.target,ordinary_ne_trueSite ord]

theorem tagged_induction_data (e : Fin G.nE) (B : Bool → Bank)
    (full : (B false).mass + (B true).mass = G.capacity e)
    (di : Enlarged.IntegralDegrees G) (eu : Enlarged.JointEuler G) (norm : Normalized G) :
    let H := tagged G e B
    Enlarged.IntegralDegrees H ∧ Enlarged.JointEuler H ∧ Normalized H := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    rw [demandDegree_tagged]
    have := di v
    omega
  · intro v
    rw [demandDegree_tagged, supplyDegree_tagged _ _ full]
    have := eu v
    omega
  · intro s i
    rw [demandDegree_tagged, supplyDegree_tagged _ _ full]
    change G.supplyDegree (G.terminal s i) + _ = (G.demandDegree (G.terminal s i) + _)/2
    rw [norm.1 s i]
    omega
  · intro v ho
    rw [supplyDegree_tagged _ _ full,increment_ordinary (G := G) B v ho,Nat.add_zero]
    exact norm.2 v ho


private theorem notOrd_terminal (G : Instance) (s : Bool) (i : Fin 3) :
    ordinary G (G.terminal s i) = false := by
  cases h : ordinary G (G.terminal s i) with
  | false => rfl
  | true => exact False.elim (ordinary_ne_trueSite h s i rfl)

/-- Strict loss of exactly the designated positive ordinary capacity.
Every other original edge keeps its ID and contributes as before. -/
theorem ordinaryCapacity_drop (e : Fin G.nE) (B : Bool → Bank)
    (ho : ordinary G (G.edge e).1) (ht : ordinary G (G.edge e).2) :
    UnitSplit.ordinaryCapacity (tagged G e B) (ordinary (tagged G e B)) + G.capacity e =
    UnitSplit.ordinaryCapacity G (ordinary G) := by
  let old j := if ordinary G (G.edge j).1 && ordinary G (G.edge j).2 then G.capacity j else 0
  let new (j : Fin (G.nE+4)) := if ordinary G ((tagged G e B).edge j).1 &&
      ordinary G ((tagged G e B).edge j).2 then (tagged G e B).capacity j else 0
  change ((List.finRange (G.nE+4)).map new).sum + G.capacity e = ((List.finRange G.nE).map old).sum
  rw [Stems.sum_finRange_split]
  have all4 : List.finRange 4 = [0,1,2,3] := by decide
  have h0 (i : Fin 4) : new (Fin.natAdd G.nE i) = 0 := by
    simp [new,tagged,tagEnd,Fin.addCases_right,notOrd_terminal]
  have oldEq (j : Fin G.nE) : new (Fin.castAdd 4 j) = if j = e then 0 else old j := by
    by_cases eq : j=e <;> simp [new,old,tagged,Fin.addCases_left,eq]
  simp only [all4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, Nat.zero_add,
    Nat.add_zero,oldEq]
  have hfin (f : Fin G.nE → ℕ) : ((List.finRange G.nE).map f).sum = ∑ i, f i := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rw [hfin,hfin]
  simpa [old,ho,ht] using filterSum (G := G) e old

theorem key_lt (e : Fin G.nE) (B : Bool → Bank) (pos : 0 < G.capacity e)
    (ho : ordinary G (G.edge e).1) (ht : ordinary G (G.edge e).2) :
    Minimum.key (tagged G e B) < Minimum.key G := by
  apply Prod.Lex.left
  have h := ordinaryCapacity_drop e B ho ht
  omega

theorem price_delta_of_crossings (e : Fin G.nE) (B : Bool → Bank) (f : Fin G.nV → Label)
    (pins : NaturalPins G f)
    (full : (B false).mass + (B true).mass = G.capacity e)
    (reps : ∀ s, 0 < (B s).mass →
      Crosses s (f (G.edge e).1) (f (G.edge e).2) (B s).leftEnd (B s).rightEnd) :
    mapCost (tagged G e B) f = mapCost G f + 4*(G.capacity e : ℝ) := by
  let p := f (G.edge e).1
  let q := f (G.edge e).2
  let price j := (G.capacity j : ℝ) * edgePrice f j
  have bank (s : Bool) :
      ((B s).mass : ℝ) * dist p (naturalLabel s (B s).rightEnd) +
      ((B s).mass : ℝ) * dist q (naturalLabel s (B s).leftEnd) =
      ((B s).mass : ℝ) * dist p q + 4 * (B s).mass := by
    by_cases hz : (B s).mass = 0
    · simp [hz]
    · have cr := reps s (Nat.pos_of_ne_zero hz)
      have hc : dist p (naturalLabel s (B s).rightEnd) + dist q (naturalLabel s (B s).leftEnd) = 4 + dist p q := by
        by_cases eq : p = q
        · have he := cr.2
          change dist (naturalLabel s (B s).leftEnd) p + dist p q + dist q (naturalLabel s (B s).rightEnd) = 4 at he
          rw [eq,(dist_eq_zero q q).mpr rfl] at he ⊢
          rw [dist_symm q (naturalLabel s (B s).leftEnd)]
          omega
        · exact (crossing_banks p q s _ _ eq cr).2.2.1
      have eq : (dist p (naturalLabel s (B s).rightEnd) : ℝ) +
          dist q (naturalLabel s (B s).leftEnd) = 4 + dist p q := by exact_mod_cast hc
      rw [← mul_add, eq]
      ring
  have offset := filterSum (G := G) e price
  change (∑ j : Fin (G.nE+4), ((tagged G e B).capacity j : ℝ) * edgePrice (G := tagged G e B) f j) =
    (∑ j, price j) + _
  rw [Fin.sum_univ_add, Fin.sum_univ_four]
  have old (j : Fin G.nE) : ((tagged G e B).capacity (Fin.castAdd 4 j) : ℝ) *
      edgePrice (G := tagged G e B) f (Fin.castAdd 4 j) =
      if j = e then 0 else price j := by
    by_cases h : j=e <;> simp [tagged,edgePrice,Fin.addCases_left,h,price]
  rw [← offset]
  simp only [old]
  have get (i : Fin 4) : ((tagged G e B).capacity (Fin.natAdd G.nE i) : ℝ) *
      edgePrice (G := tagged G e B) f (Fin.natAdd G.nE i) =
      ((B (decide (2 ≤ i.val))).mass : ℝ) *
        dist (if i=0 ∨ i=2 then p else q)
          (naturalLabel (decide (2 ≤ i.val)) (if i=0 ∨ i=2 then
            (B (decide (2 ≤ i.val))).rightEnd else (B (decide (2 ≤ i.val))).leftEnd)) := by
    have pin : ∀ s i, f (G.terminal s i) = naturalLabel s i := pins
    by_cases h : i=0 ∨ i=2 <;> simp [tagged,edgePrice,tagEnd,Fin.addCases_right,h,p,q,pin]
  have i3 : decide (2 ≤ (3 : Fin 4).val) = true := by decide
  rw [get 0,get 1,get 2,get 3]
  simp [i3,price,edgePrice,← full,p,q]
  have ha := bank false
  have hb := bank true
  dsimp [p,q] at ha hb
  linarith

theorem price_delta (e : Fin G.nE) (B : Bool → Bank) (f : Fin G.nV → Label)
    (pins : NaturalPins G f) (_diff : f (G.edge e).1 ≠ f (G.edge e).2)
    (full : (B false).mass + (B true).mass = G.capacity e)
    (reps : ∀ s, 0 < (B s).mass →
      Crosses s (f (G.edge e).1) (f (G.edge e).2) (B s).leftEnd (B s).rightEnd) :
    mapCost (tagged G e B) f = mapCost G f + 4*(G.capacity e : ℝ) :=
  price_delta_of_crossings e B f pins full reps

/-- The ordinary target cost uses integer quotas; half of that value is
the enlarged objective for the numerators stored in `G`. -/
theorem target_delta (e : Fin G.nE) (B : Bool → Bank)
    (full : (B false).mass + (B true).mass = G.capacity e) :
    targetCost (tagged G e B) = targetCost G + 8*(G.capacity e : ℝ) := by
  unfold targetCost
  rw [← full]
  cases h : (B false).pair <;> cases j : (B true).pair <;>
    simp [tagged, Commodity.all, h, j] <;> ring

theorem tagged_tight (e : Fin G.nE) (B : Bool → Bank) (f : Fin G.nV → Label)
    (pins : NaturalPins G f) (diff : f (G.edge e).1 ≠ f (G.edge e).2)
    (full : (B false).mass + (B true).mass = G.capacity e)
    (reps : ∀ s, 0 < (B s).mass →
      Crosses s (f (G.edge e).1) (f (G.edge e).2) (B s).leftEnd (B s).rightEnd)
    (tight : 2 * mapCost G f = targetCost G) :
    2 * mapCost (tagged G e B) f = targetCost (tagged G e B) := by
  rw [price_delta _ _ _ pins diff full reps, target_delta _ _ full,← tight]
  ring

/-- At half-odd quotas tightness still forces geodesicity for every
positive actual path. Cast doubled edge capacity and multiply stock
weights by two solely for applying the integer-quota tightness identity. -/
theorem enlarged_geodesic (f : Fin G.nV → Label) (pins : NaturalPins G f)
    (F : RealStock G) (hn : ∀ z ∈ F, 0 ≤ z.2) (hq : ∀ k, 2*F.amount k = (G.demand k : ℝ))
    (hc : ∀ e, F.load e ≤ (G.capacity e : ℝ)) (tight : 2 * mapCost G f = targetCost G)
    (z : Route G × ℝ) (mem : z ∈ F) (pos : 0 < z.2) : routeLength f z.1 = 4 := by
  let c e := 2*G.capacity e
  let H := G.withData c G.demand
  let T : RealStock H := F.map (fun a => (a.1.withData c G.demand, 2*a.2))
  have trans (test : Route H → Bool) :
      Stock.weightWhere T test = 2 * Stock.weightWhere F (fun p => test (p.withData c G.demand)) :=
    Stock.weightWhere_map F (fun p => p.withData c G.demand) (fun x : ℝ => 2*x) (mul_zero _) (mul_add _) test
  have HT : mapCost H f = targetCost H := by
    change (∑ e : Fin G.nE, ((2*G.capacity e : Nat):ℝ)*edgePrice f e) = targetCost G
    rw [← tight]
    unfold mapCost
    rw [Finset.mul_sum]
    push_cast
    simp [mul_assoc]
  apply (tight_stock f (G := H) pins T (fun z hz => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact mul_nonneg (by norm_num) (hn a ha))
    (fun k => (trans _).trans (hq k)) (fun e => by
      change Stock.weightWhere T _ ≤ ((2*G.capacity e : Nat):ℝ)
      rw [trans]
      change 2*F.load e ≤ _
      push_cast
      exact mul_le_mul_of_nonneg_left (hc e) (by norm_num)) HT).2
    (z.1.withData c G.demand,2*z.2) (List.mem_map.mpr ⟨z,mem,rfl⟩) (mul_pos (by norm_num) pos)

end Multiflow.FullEdgeTags
