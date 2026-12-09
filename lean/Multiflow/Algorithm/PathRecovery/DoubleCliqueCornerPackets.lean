import Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridCopies
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueMatchedOptimum
import Multiflow.Algorithm.PathRecovery.DoubleCliqueTagRecovery
import Multiflow.Existence.Reassembly.DoubleCliqueRecoveredReward

/-! Reconcile the two saturated tag arms of a corner surgery at the level
of actual path copies. Each restored pair incurs one old sleeve traversal
and loses at most two units of terminal reward. -/
namespace Multiflow.DoubleClique.CornerPackets

open Sewing
variable {n m : ℕ} {G H : Network n m}

def hit (p : Route H) (f : Fin H.nE) : ℕ := if p.uses f then 1 else 0

def score (p : Route H) := dist p.src p.dst

def bill (R : List (Route G)) (e : Fin G.nE) : ℕ :=
  ((R.flatMap Route.steps).map Prod.fst).count e

theorem count_route (p : Route H) (f : Fin H.nE) :
    (p.steps.map Prod.fst).count f = hit p f := by
  by_cases h : p.uses f = true
  · rw [hit, if_pos h]
    exact List.nodup_iff_count_eq_one.mp (edges_nodup _ p.walksTo p.simple) f
      (List.contains_iff_mem.mp h)
  · rw [hit, if_neg h]
    exact List.count_eq_zero.mpr fun hs => h (List.contains_iff_mem.mpr hs)

private theorem append_bill (L R : List (Route G)) (e : Fin G.nE) :
    bill (L++R) e = bill L e + bill R e := by
  simp [bill, List.count_append]

/-- The local restoration only supplies a physical walk. This step handles
loop erasure and transit terminals in every recovered copy. -/
theorem packet_of_walk {s t : Terminal n m} (w : Walk G (G.terminal s) (G.terminal t))
    (budget : Fin G.nE → ℕ) (cap : ∀ f, w.price (fun e => if e = f then 1 else 0) ≤ budget f) :
    ∃ R : List (Route G), (∀ f, bill R f ≤ budget f) ∧ dist s t ≤ (R.map score).sum := by
  obtain ⟨R,sub,gain⟩ := routes_of_walk s t w.steps w.validSteps
  refine ⟨R,fun f => ?_,gain⟩
  exact ((sub.map Prod.fst).count_le f).trans ((price_indicator w f) ▸ cap f)

private theorem hit_sum (R : List (Route H)) (f : Fin H.nE) :
    (R.map (hit · f)).sum = (R.filter (fun p => p.uses f)).length := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    by_cases h : p.uses f = true <;> simp [hit, h, ← ih, Nat.add_comm]

private theorem partition_sum (P : List (Route H)) (x y : Fin H.nE)
    (exclusive : ∀ p ∈ P, p.uses x = true → p.uses y = false) (f : Route H → ℕ) :
    (P.map f).sum =
      ((P.filter (fun p => !p.uses x && !p.uses y)).map f).sum +
      ((P.filter (fun p => p.uses x)).map f).sum +
      ((P.filter (fun p => p.uses y)).map f).sum := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have h := ih (fun q hq => exclusive q (.tail _ hq))
    have ex := exclusive p List.mem_cons_self
    cases hx : p.uses x <;> cases hy : p.uses y <;> simp_all [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem singles (L : List (Route H)) (old : Fin G.nE → Fin H.nE)
    (lift : ∀ p ∈ L, ∃ R : List (Route G), (∀ f, bill R f ≤ hit p (old f)) ∧
      score p ≤ (R.map score).sum) :
    ∃ R : List (Route G), (∀ f, bill R f ≤ (L.map (fun p => hit p (old f))).sum) ∧
      (L.map score).sum ≤ (R.map score).sum := by
  induction L with
  | nil => exact ⟨[],fun _ => le_rfl,le_rfl⟩
  | cons p L ih =>
    obtain ⟨a,budget,gain⟩ := lift p List.mem_cons_self
    obtain ⟨rest,br,gr⟩ := ih fun q hq => lift q (.tail _ hq)
    refine ⟨a++rest,fun f => ?_,?_⟩
    · rw [append_bill]
      exact Nat.add_le_add (budget f) (br f)
    · simpa using Nat.add_le_add gain gr

/-- Pair the two equal-length lists in order. The two source indices may
represent coincident physical paths; each copy is used exactly once. -/
private theorem pairs (L R : List (Route H)) (old : Fin G.nE → Fin H.nE) (e : Fin G.nE)
    (same : L.length = R.length)
    (lift : ∀ p ∈ L, ∀ q ∈ R, ∃ S : List (Route G),
      (∀ f, bill S f ≤ hit p (old f) + hit q (old f) + (if f=e then 1 else 0)) ∧
      score p + score q ≤ (S.map score).sum + 2) :
    ∃ S : List (Route G), (∀ f, bill S f ≤ (L.map (hit · (old f))).sum +
        (R.map (hit · (old f))).sum + (if f=e then L.length else 0)) ∧
      (L.map score).sum + (R.map score).sum ≤ (S.map score).sum + 2*L.length := by
  induction L generalizing R with
  | nil =>
    have hr : R = [] := List.length_eq_zero_iff.mp same.symm
    subst R
    exact ⟨[],by simp [bill],by simp⟩
  | cons p L ih =>
    cases R with
    | nil => simp at same
    | cons q R =>
      obtain ⟨T,bt,gt⟩ := lift p List.mem_cons_self q List.mem_cons_self
      obtain ⟨V,bv,gv⟩ := ih R (by simpa using same)
        (fun u hu v hv => lift u (.tail _ hu) v (.tail _ hv))
      refine ⟨T++V,fun f => ?_,?_⟩
      · rw [append_bill]
        have h := Nat.add_le_add (bt f) (bv f)
        by_cases he : f=e <;> simp [he] at h ⊢ <;> omega
      · simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.length_cons]
        omega

/-- Restore all copies at once. The two tag counts coincide, and the restored
sleeve is charged exactly once per pair. No condition on terminal transit is
needed in the local restoration packets. -/
theorem reconcile (P : List (Route H)) (old : Fin G.nE → Fin H.nE)
    (e : Fin G.nE) (x y : Fin H.nE) (k : ℕ)
    (exclusive : ∀ p ∈ P, p.uses x = true → p.uses y = false)
    (leftCount : (P.filter (fun p => p.uses x)).length = k)
    (rightCount : (P.filter (fun p => p.uses y)).length = k)
    (plain : ∀ p ∈ P, p.uses x = false → p.uses y = false →
      ∃ S : List (Route G), (∀ f, bill S f ≤ hit p (old f)) ∧ score p ≤ (S.map score).sum)
    (pair : ∀ p ∈ P, p.uses x = true → ∀ q ∈ P, q.uses y = true →
      ∃ S : List (Route G), (∀ f, bill S f ≤ hit p (old f) + hit q (old f) +
        (if f=e then 1 else 0)) ∧ score p + score q ≤ (S.map score).sum + 2) :
    ∃ S : List (Route G), (∀ f, bill S f ≤ (P.filter (fun p => p.uses (old f))).length +
      (if f=e then k else 0)) ∧ (P.map score).sum ≤ (S.map score).sum + 2*k := by
  let none := P.filter (fun p => !p.uses x && !p.uses y)
  let left := P.filter (fun p => p.uses x)
  let right := P.filter (fun p => p.uses y)
  obtain ⟨U,bu,gu⟩ := singles none old (by
    intro p hp
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at ht
    exact plain p hm ht.1 ht.2)
  obtain ⟨V,bv,gv⟩ := pairs left right old e (leftCount.trans rightCount.symm) (by
    intro p hp q hq
    obtain ⟨mp,hp⟩ := List.mem_filter.mp hp
    obtain ⟨mq,hq⟩ := List.mem_filter.mp hq
    exact pair p mp hp q mq hq)
  have len : left.length = k := leftCount
  have part (f : Route H → ℕ) : (P.map f).sum =
      (none.map f).sum + (left.map f).sum + (right.map f).sum := partition_sum P x y exclusive f
  refine ⟨U++V,fun f => ?_,?_⟩
  · rw [append_bill,← hit_sum,part]
    have b := bv f
    rw [len] at b
    have a := bu f
    omega
  · rw [part, List.map_append, List.sum_append]
    rw [len] at gv
    omega

def supported (F : Stock H) (p : Route H) : Prop :=
  ∃ w : ℝ, (p,w) ∈ F ∧ 0 < w

section Tagged
variable {k : ℕ} (hk : 0 < k)
    (c : Fin G.nE → ℕ) (e : Fin G.nE) (old : Fin G.nE → Fin H.nE) (x y : Fin H.nE)
    (F : Stock H) (grid : OnGrid k F) (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (left : load F x = 1) (right : load F y = 1)
    (cap : ∀ f, load F (old f) + (if f=e then 1 else 0) ≤ c f)
    (valueGap : dualCost G c l + 2 ≤ value F)
    (exclusive : ∀ p, supported F p → p.uses x = true → p.uses y = false)
    (plain : ∀ p, supported F p → p.uses x = false → p.uses y = false →
      ∃ S : List (Route G), (∀ f, bill S f ≤ hit p (old f)) ∧ score p ≤ (S.map score).sum)
    (pair : ∀ p, supported F p → p.uses x = true → ∀ q, supported F q → q.uses y = true →
      ∃ S : List (Route G), (∀ f, bill S f ≤ hit p (old f) + hit q (old f) +
        (if f=e then 1 else 0)) ∧ score p + score q ≤ (S.map score).sum + 2)

include hk grid adm left right cap valueGap exclusive plain pair

/-- A saturated child grid stock at the tagged corner yields an original
grid optimum. The child has two additional units of dual reward, and its
two active unit-capacity tags are each used exactly k times. The callbacks
recover physical packets for one ordinary path or one pair of active paths. -/
theorem tightGrid_of_tagged :
    ∃ F : Stock G, Optimal G c F ∧ OnGrid k F ∧ value F = dualCost G c l := by
  obtain ⟨P,supp,edgeCounts,price⟩ := grid_edge_copies hk F grid
  have counts (t : Fin H.nE) (full : load F t = 1) :
      (P.filter (fun p => p.uses t)).length = k := by
    have h := edgeCounts t
    rw [full,mul_one] at h
    exact_mod_cast h
  obtain ⟨R,budget,reward⟩ := reconcile P old e x y k
    (fun p hp => exclusive p (supp p hp)) (counts x left) (counts y right)
    (fun p hp => plain p (supp p hp)) (fun p hp hx q hq => pair p (supp p hp) hx q (supp q hq))
  refine ⟨unitStock k R, unitPacket_tight hk c R l adm ?_ ?_⟩
  · intro f
    apply (budget f).trans
    have h := mul_le_mul_of_nonneg_left (cap f) (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    rw [mul_add, ← edgeCounts] at h
    by_cases eq : f=e <;> simp [eq] at h ⊢ <;> exact_mod_cast h
  · have rr : (((P.map score).sum : ℕ) : ℝ) ≤ (((R.map score).sum : ℕ) : ℝ) + 2*(k : ℝ) :=
      (by exact_mod_cast reward)
    have gap := mul_le_mul_of_nonneg_left valueGap (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    change (((P.map score).sum : ℕ) : ℝ) = (k : ℝ) * value F at price
    rw [← price, mul_add] at gap
    change (k : ℝ) * dualCost G c l ≤ (((R.map score).sum : ℕ) : ℝ)
    linarith

/-- The reconciled packets supply a grid optimum. -/
theorem gridOpt_of_tagged : GridOpt G c k := by
  obtain ⟨F,opt,grid,_⟩ := tightGrid_of_tagged hk c e old x y F grid l adm
    left right cap valueGap exclusive plain pair
  exact ⟨F,opt,grid⟩

end Tagged

section Physical

open Island

private theorem indicator_hit {e : Fin G.nE} {red : Bool → Fin n} {blue : Bool → Fin m}
    (p : Route (tagNetwork e red blue)) (f : Fin G.nE) :
    originalTagPrice G (fun j => if j=f then 1 else 0) p.steps = hit p (f.castAdd 4) := by
  rw [originalTagPrice_indicator]
  exact count_route p (f.castAdd 4)

/-- The remaining endpoint condition for corner reversal concerns just two
positive tagged paths. The opposite true terminals must retain enough
metric reward when their tagged ends are replaced by the old sleeve. -/
def CornerReward (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool)
    (F : Stock (tagNetwork e red blue)) : Prop :=
  ∀ (p : Bool → Route (tagNetwork e red blue)), (∀ b, supported F (p b)) →
    (∀ b, (p b).uses ((tagIndex b (!r)).natAdd G.nE) = true) →
    ∀ other : Bool → Terminal n m,
      (∀ b, TagEnds (p b) (tagRoot red blue b (!r)) (other b)) →
      score (p false) + score (p true) ≤ dist (other false) (other true) + 2

section Corner
variable {k : ℕ} (hk : 0 < k) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (unit : c e = 1) (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool)
    (F : Stock (tagNetwork e red blue)) (valid : Feasible _ (cornerCapacity c e r) F)
    (grid : OnGrid k F) (cornerPin : Pinned (tagNetwork e red blue))
    (eq : value F = pinnedCost (cornerCapacity c e r) cornerPin)
    (expensive : 2 < lengthOf (G := tagNetwork e red blue) cornerPin.val ((leftActive r).natAdd G.nE) +
      lengthOf (G := tagNetwork e red blue) cornerPin.val ((rightActive r).natAdd G.nE))
    (left : load F ((leftActive r).natAdd G.nE) = 1)
    (right : load F ((rightActive r).natAdd G.nE) = 1)
    (l : Fin G.nE → ℝ) (adm : Admissible G l) (gap : dualCost G c l + 2 ≤ value F)
    (opposite : CornerReward e red blue r F)

include hk unit valid grid eq expensive left right adm gap opposite

/-- A saturated, tight grid stock in the actual four-tag corner graph can
be repaired on the original graph. Local route projection, the unique
active-tag property, capacity accounting, and path normalization are internal.
Only the opposite-end reward requirement depends on the gate geometry. -/
theorem tightGrid_of_corner :
    ∃ F : Stock G, Optimal G c F ∧ OnGrid k F ∧ value F = dualCost G c l := by
  have unique {p : Route (tagNetwork e red blue)} (sp : supported F p)
      {a b : Fin 4} (ha : p.uses (a.natAdd G.nE)) (hb : p.uses (b.natAdd G.nE)) : a = b := by
    obtain ⟨w,hm,hp⟩ := sp
    exact corner_tag_unique c e red blue r cornerPin valid eq expensive hm hp ha hb
  apply tightGrid_of_tagged hk c e (fun f => f.castAdd 4) _ _ F grid l adm left right _ gap
  · intro p hp hx
    cases hy : p.uses ((rightActive r).natAdd G.nE) with
    | false => rfl
    | true =>
      have no := unique hp hx hy
      have neq : leftActive r ≠ rightActive r := by cases r <;> decide
      exact (neq no).elim
  · intro p hp hx hy
    have none (j : Fin 4) : j.natAdd G.nE ∉ p.steps.map Prod.fst := by
      intro mem
      have used : p.uses (j.natAdd G.nE) := List.contains_iff_mem.mpr mem
      obtain ⟨w,hm,pos⟩ := hp
      have h := positive_used_capacity valid hm pos used
      simp only [cornerCapacity,Fin.addCases_right] at h
      have active : j = leftActive r ∨ j = rightActive r := by
        cases r <;> fin_cases j <;> simp_all [leftActive,rightActive]
      rcases active with rfl|rfl <;> simp_all
    obtain ⟨w,cost⟩ := recover_untagged_route p none
    apply packet_of_walk w
    intro f
    exact ((cost _).trans (indicator_hit p f)).le
  · intro p hp hx q hq hy
    let part := fun b : Bool => if b then q else p
    have supp (b) : supported F (part b) := by cases b <;> assumption
    have ix : tagIndex false (!r) = leftActive r := by cases r <;> rfl
    have iy : tagIndex true (!r) = rightActive r := by cases r <;> rfl
    have used (b) : (part b).uses ((tagIndex b (!r)).natAdd G.nE) = true := by
      cases b
      · simpa [part,ix] using hx
      · simpa [part,iy] using hy
    obtain ⟨other,ends,w,prices⟩ := recover_corner_pair e red blue (!r) part used
      (fun b _ h => unique (supp b) h (used b))
    obtain ⟨S,bs,rs⟩ := packet_of_walk w
      (fun f => hit p (f.castAdd 4) + hit q (f.castAdd 4) + if f=e then 1 else 0) (by
        intro f
        rw [prices,indicator_hit (part false) f,indicator_hit (part true) f]
        change hit p (f.castAdd 4) + (if e=f then 1 else 0) + hit q (f.castAdd 4) ≤ _
        by_cases h : e=f
        · simp [h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        · simp [h,Ne.symm h])
    exact ⟨S,bs,(opposite part supp used other ends).trans (Nat.add_le_add_right rs 2)⟩
  · intro f
    have b := valid.2 (f.castAdd 4)
    simp only [cornerCapacity,Fin.addCases_left] at b
    by_cases h : f=e <;> simp_all

/-- The physical corner repair supplies a grid optimum. -/
theorem gridOpt_of_corner : GridOpt G c k := by
  obtain ⟨F,opt,grid,_⟩ := tightGrid_of_corner hk c e unit red blue r F valid grid cornerPin eq
    expensive left right l adm gap opposite
  exact ⟨F,opt,grid⟩

end Corner

private theorem length_le_two {H : Network n m} (f : Fin H.nV → Site n m) (e : Fin H.nE) :
    lengthOf (G := H) f e ≤ 2 := by
  have diameter (u v : Site n m) : siteDist u v ≤ 4 := by
    cases u <;> cases v <;> simp [siteDist,leftPrice,rightPrice] <;> split <;> decide
  have h : (siteDist (f (H.edge e).1) (f (H.edge e).2) : ℝ) ≤ 4 := by exact_mod_cast diameter _ _
  unfold lengthOf
  linarith

section Allowed
variable {k : ℕ} (hk : 0 < k) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (unit : c e = 1) (f : Pinned G)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (allowed : TagColorAllowed (!r) (f.val (G.edge e).1) (f.val (G.edge e).2))
    (expensive : 2 < lengthOf (G := tagNetwork e red blue) f.val ((leftActive r).natAdd G.nE) +
      lengthOf (G := tagNetwork e red blue) f.val ((rightActive r).natAdd G.nE))
    (S : Stock (tagNetwork e red blue)) (childFeas : Feasible _ (cornerCapacity c e r) S)
    (grid : OnGrid k S) (gain : value S = pinnedCost c f + 2)
    (childEq : value S = pinnedCost (cornerCapacity c e r) (tagPin e red blue f))

include hk unit banks allowed expensive childFeas grid gain childEq

/-- At an allowed pure color, the recovered grid optimum attains the original pin cost. -/
theorem tightGrid_of_allowed_corner_stock :
    ∃ F : Stock G, Optimal G c F ∧ OnGrid k F ∧ value F = pinnedCost c f := by
  let H := tagNetwork e red blue
  let d := cornerCapacity c e r
  let a := (leftActive r).natAdd G.nE
  let b := (rightActive r).natAdd G.nE
  let len := lengthOf (G := H) f.val
  have tagAd : Admissible H len := pinned_admissible _ (tagPin e red blue f).property
  have price : 2 < len a + len b := expensive
  have hiA : len a ≤ 2 := length_le_two (H := H) f.val a
  have hiB : len b ≤ 2 := length_le_two (H := H) f.val b
  have fullA := full_of_positive_price tagAd childFeas childEq (e := a) (by linarith : 0 < len a)
  have fullB := full_of_positive_price tagAd childFeas childEq (e := b) (by linarith : 0 < len b)
  have ca : d a = 1 := by cases r <;> simp [d,a,leftActive,cornerCapacity,Fin.addCases_right]
  have cb : d b = 1 := by cases r <;> simp [d,b,rightActive,cornerCapacity,Fin.addCases_right]
  apply tightGrid_of_corner hk c e unit red blue r S childFeas grid (tagPin e red blue f) childEq
      expensive (fullA.trans (by exact_mod_cast ca)) (fullB.trans (by exact_mod_cast cb))
      (lengthOf (G := G) f.val) (pinned_admissible _ f.property)
  · change pinnedCost c f + 2 ≤ value S
    rw [gain]
  · intro p support used other ends
    choose mass mem pos using support
    exact (recovered_pair_reward_of_allowed e f red blue banks (!r) allowed childFeas childEq
      p mass mem pos used other ends).2.le

/-- A tight allowed corner realizes the original pin's exact cost by a feasible stock. -/
theorem value_of_allowed_corner_stock :
    ∃ F : Stock G, Feasible G c F ∧ value F = pinnedCost c f := by
  obtain ⟨F,opt,_,attain⟩ := tightGrid_of_allowed_corner_stock hk c e unit f red blue r banks
    allowed expensive S childFeas grid gain childEq
  exact ⟨F,opt.1,attain⟩

/-- Recover a grid optimum from a tight child at any allowed pure color. -/
theorem gridOpt_of_allowed_corner_stock : GridOpt G c k := by
  obtain ⟨F,opt,grid,_⟩ := tightGrid_of_allowed_corner_stock hk c e unit f red blue r banks
    allowed expensive S childFeas grid gain childEq
  exact ⟨F,opt,grid⟩

end Allowed

/-- Recover a grid optimum from the cheaper original optimum and the grid
optimum at its majority corner. The bank shape and the positive original
color traffic give the recovered-pair reward. The two expensive tag arms
are positively priced and therefore full on the tight child stock. -/
theorem gridOpt_of_corner_stock {k : ℕ} (hk : 0 < k) (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (unit : c e = 1) (F : Stock G) (feas : Feasible G c F) (f : Pinned G)
    (baseEq : value F = pinnedCost c f)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (traffic : 0 < tagColorLoad F e (fun p => terminalBlue p.src) (!r))
    (expensive : 2 < lengthOf (G := tagNetwork e red blue) f.val ((leftActive r).natAdd G.nE) +
      lengthOf (G := tagNetwork e red blue) f.val ((rightActive r).natAdd G.nE))
    (S : Stock (tagNetwork e red blue)) (childFeas : Feasible _ (cornerCapacity c e r) S)
    (grid : OnGrid k S) (gain : value S = value F + 2)
    (childEq : value S = pinnedCost (cornerCapacity c e r) (tagPin e red blue f)) : GridOpt G c k := by
  apply gridOpt_of_allowed_corner_stock hk c e unit f red blue r banks
      (tagColorAllowed_of_traffic c F feas e f baseEq banks (!r) traffic)
      expensive S childFeas grid _ childEq
  simpa only [← baseEq] using gain

end Physical

end Multiflow.DoubleClique.CornerPackets

