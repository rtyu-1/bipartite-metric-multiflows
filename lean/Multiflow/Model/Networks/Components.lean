import Multiflow.Existence.Splitting.SaturatedTerminals
import Multiflow.Model.Networks.Minimum

/-! Splitting the physical graph along saturated terminals. Each positive ordinary
vertex has all its incident positive edges on one side of the partition. -/
namespace Multiflow.Components
open Finset SaturatedTerminals

abbrev Terminal (G : Instance) (v : Fin G.nV) := ∃ i j, G.terminal i j = v

private def firstSide {G : Instance} (tag : Fin G.nE → Bool) (xs : List (Fin G.nE × Fin G.nV)) : Bool :=
  match xs with | [] => false | (e,_) :: _ => tag e

/-- An edge partition may meet across true terminals and zero-capacity edges. -/
def Separated (G : Instance) (tag : Fin G.nE → Bool) : Prop :=
  ∀ v, ¬Terminal G v → ∀ e f, 0 < G.capacity e → 0 < G.capacity f →
    0 < incidences G v e → 0 < incidences G v f → tag e = tag f

private theorem joins_inc {G : Instance} {e : Fin G.nE} {v w : Fin G.nV} (h : G.Joins e v w) :
    0 < incidences G v e ∧ 0 < incidences G w e := by
  rcases h with h | h <;> simp [incidences,hit,h]

private theorem mono_walk {G : Instance} (tag : Fin G.nE → Bool) (sep : Separated G tag)
    {a b : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV)) (w : G.WalksTo a xs b)
    (noTransit : ∀ v, Terminal G v → interior v xs = 0)
    (positive : ∀ e ∈ xs.map Prod.fst, 0 < G.capacity e) :
    ∀ e ∈ xs.map Prod.fst, tag e = firstSide (G := G) tag xs := by
  induction xs generalizing a with
  | nil => simp
  | cons ew rest ih =>
    rcases ew with ⟨e,v⟩
    cases rest with
    | nil => simp [firstSide]
    | cons fw tail =>
      rcases fw with ⟨f,u⟩
      have nv : ¬Terminal G v := by
        intro h; have z := noTransit v h; simp [interior,hit] at z
      have eq := sep v nv e f (positive e (by simp)) (positive f (by simp)) (joins_inc w.1).2 (joins_inc w.2.1).1
      have nt (x) (hx : Terminal G x) : interior x ((f,u) :: tail) = 0 := by
        have h := noTransit x hx; change hit x v + interior x ((f,u) :: tail) = 0 at h; omega
      have hr := ih w.2 nt (fun i hi => positive i (.tail _ hi))
      intro i hi
      rcases List.mem_cons.mp hi with hh | hh
      · simp [hh,firstSide]
      · exact (hr i hh).trans eq.symm

private def part {G : Instance} (F : RealStock G) (tag : Fin G.nE → Bool) (b : Bool) : RealStock G :=
  F.filter fun x => firstSide (G := G) tag x.1.steps == b
def cap (G : Instance) (tag : Fin G.nE → Bool) (b : Bool) (e : Fin G.nE) :=
  if tag e = b then G.capacity e else 0

private theorem sum_parts {G : Instance} (F : RealStock G) (tag : Fin G.nE → Bool) (keep : Route G → Bool) :
    Stock.weightWhere (part F tag false) keep + Stock.weightWhere (part F tag true) keep = Stock.weightWhere F keep := by
  induction F with
  | nil => simp [part,Stock.weightWhere]
  | cons x xs ih =>
    rcases x with ⟨p,w⟩
    unfold part at *; cases h : firstSide (G := G) tag p.steps <;> simp [List.filter_cons,h,Stock.weightWhere] at * <;> linarith

private theorem weight_nonneg_entry {G : Instance} (F : RealStock G) (keep : Route G → Bool)
    (nn : ∀ x ∈ F, 0 ≤ x.2) : 0 ≤ Stock.weightWhere F keep ∧ ∀ x ∈ F, keep x.1 → x.2 ≤ Stock.weightWhere F keep := by
  induction F with
  | nil => simp [Stock.weightWhere]
  | cons x xs ih =>
    rcases x with ⟨p,w⟩
    have hw := nn (p,w) (by simp)
    have h := ih (fun y hy => nn y (.tail _ hy))
    constructor
    · change 0 ≤ (if keep p then w else 0) + _; split <;> linarith [h.1]
    · intro y hy keepy
      rcases List.mem_cons.mp hy with rfl | hy
      · change w ≤ (if keep p then w else 0) + _; rw [if_pos keepy]; linarith [h.1]
      · have hh := h.2 y hy keepy; change _ ≤ (if keep p then w else 0) + _; split <;> linarith

private theorem weight_zero {G : Instance} (F : RealStock G) (keep : Route G → Bool)
    (h : ∀ x ∈ F, keep x.1 → x.2 = 0) : Stock.weightWhere F keep = 0 := by
  induction F with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,w⟩
    have ht := ih (fun y hy => h y (.tail _ hy))
    change (if keep p then w else 0) + _ = 0
    split <;> rename_i ph
    · have wh := h (p,w) (.head _) ph; simp_all
    · simp [ht]

private theorem component_load {G : Instance} (F : RealStock G) (tag : Fin G.nE → Bool) (b : Bool)
    (mono : ∀ x ∈ F, 0 < x.2 → ∀ e, x.1.uses e → tag e = firstSide (G := G) tag x.1.steps)
    (nn : ∀ x ∈ F, 0 ≤ x.2) (e : Fin G.nE) :
    (part F tag b).load e = if tag e = b then F.load e else 0 := by
  have zz (i : Bool) (h : tag e ≠ i) : (part F tag i).load e = 0 := by
    apply weight_zero; intro x hx hu
    obtain ⟨mem,key⟩ := List.mem_filter.mp hx
    by_contra nz; have pos := lt_of_le_of_ne (nn x mem) (Ne.symm nz)
    exact h ((mono x mem pos e hu).trans (beq_iff_eq.mp key))
  have ht := sum_parts F tag (fun p => p.uses e)
  change (part F tag false).load e + (part F tag true).load e = F.load e at ht
  cases h : tag e <;> cases b <;> simp [h] <;> simp_all


private theorem local_balance {G : Instance} (R : RealStock G) (c : Fin G.nE → Nat) (i : Bool) (j : Fin 3)
    (sat : ∀ e, 0 < incidences G (G.terminal i j) e → R.load e = (c e : ℝ))
    (nt : ∀ x ∈ R, 0 < x.2 → interior (G.terminal i j) x.1.steps = 0)
    (nn : ∀ x ∈ R, 0 ≤ x.2) :
    ((G.withData c G.demand).supplyDegree (G.terminal i j) : ℝ) =
      (Commodity.all.map (fun k => R.amount k * (endpoints G (G.terminal i j) k : ℝ))).sum := by
  let v := G.terminal i j
  have exchange := path_exchange v R
  have sub : ∀ x ∈ R, x.2 * ((endpoints G v x.1.commodity + 2*interior v x.1.steps : Nat) : ℝ) =
      x.2 * (endpoints G v x.1.commodity : ℝ) := by
    intro x hx
    by_cases h : x.2 = 0
    · simp [h]
    · simp [v,nt x hx (lt_of_le_of_ne (nn x hx) (Ne.symm h))]
  rw [List.map_congr_left sub,← endpoint_exchange] at exchange
  rw [← exchange,← supply_charge, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro e _
  change ((c e * incidences G v e : ℕ) : ℝ) = _
  by_cases h : 0 < incidences G v e
  · rw [Nat.cast_mul,sat e h]
  · have he : incidences G v e = 0 := by omega
    simp [he]

/-- Each triangle is determined by its three physical terminal degrees. These
are the local demand numerators (twice the path masses). -/
def localDemand (G : Instance) (c : Fin G.nE → Nat) (k : Commodity) : Nat :=
  let d := fun j => (G.withData c G.demand).supplyDegree (G.terminal k.side j)
  match k.pair with
  | .p01 => d 0 + d 1 - d 2
  | .p02 => d 0 + d 2 - d 1
  | .p12 => d 1 + d 2 - d 0

private theorem terminal_eq {G : Instance} {s i t j} : G.terminal s i = G.terminal t j ↔ s = t ∧ i = j :=
  ⟨G.terminal_injective, fun ⟨hs,hi⟩ => by cases hs; cases hi; rfl⟩

private theorem local_quota {G : Instance} (R : RealStock G) (c : Fin G.nE → Nat)
    (nn : ∀ x ∈ R, 0 ≤ x.2)
    (eqs : ∀ i j, ((G.withData c G.demand).supplyDegree (G.terminal i j) : ℝ) =
      (Commodity.all.map (fun k => R.amount k * (endpoints G (G.terminal i j) k : ℝ))).sum) :
    ∀ k, 2 * R.amount k = (localDemand G c k : ℝ) := by
  rintro ⟨s,p⟩
  let d := fun j => (G.withData c G.demand).supplyDegree (G.terminal s j)
  let x := R.amount ⟨s,.p01⟩; let y := R.amount ⟨s,.p02⟩; let z := R.amount ⟨s,.p12⟩
  have dh : (d 0 : ℝ) = x + y ∧ (d 1 : ℝ) = x + z ∧ (d 2 : ℝ) = y + z := by
    have h₀ := eqs s 0; have h₁ := eqs s 1; have h₂ := eqs s 2
    dsimp [x,y,z,d]; cases s <;> simp [Commodity.all,endpoints,hit,Instance.source,Instance.target,Pair.left,Pair.right,terminal_eq] at * <;> tauto
  have nn' (k) : 0 ≤ R.amount k := (weight_nonneg_entry R _ nn).1
  have hx : 0 ≤ x := nn' _; have hy : 0 ≤ y := nn' _; have hz : 0 ≤ z := nn' _
  obtain ⟨h0,h1,h2⟩ := dh
  have tri {a b c : ℕ} (hh : (c : ℝ) ≤ (a : ℝ) + b) : c ≤ a+b := by exact_mod_cast hh
  cases p with
  | p01 => change 2*x = ((d 0 + d 1 - d 2 : ℕ) : ℝ); rw [Nat.cast_sub (tri (by linarith)),Nat.cast_add]; linarith
  | p02 => change 2*y = ((d 0 + d 2 - d 1 : ℕ) : ℝ); rw [Nat.cast_sub (tri (by linarith)),Nat.cast_add]; linarith
  | p12 => change 2*z = ((d 1 + d 2 - d 0 : ℕ) : ℝ); rw [Nat.cast_sub (tri (by linarith)),Nat.cast_add]; linarith

private theorem local_saturated {G : Instance} (R : RealStock G) (c : Fin G.nE → Nat)
    (eqs : ∀ i j, ((G.withData c G.demand).supplyDegree (G.terminal i j) : ℝ) =
      (Commodity.all.map (fun k => R.amount k * (endpoints G (G.terminal i j) k : ℝ))).sum)
    (h : ∀ k, 2 * R.amount k = (localDemand G c k : ℝ)) (i j) :
    let H := G.withData c (localDemand G c)
    2*H.supplyDegree (G.terminal i j) = H.demandDegree (G.terminal i j) := by
  let v := G.terminal i j; let H := G.withData c (localDemand G c)
  change 2*H.supplyDegree v = H.demandDegree v
  rw [← demand_charge]
  apply Nat.cast_injective (R := ℝ)
  rw [cast_sum,Nat.cast_mul]
  have e := eqs i j
  change (H.supplyDegree v : ℝ) = _ at e
  rw [e, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _; change 2 * (R.amount k * _) = ((localDemand G c k * endpoints G v k : ℕ) : ℝ)
  rw [← mul_assoc,h,Nat.cast_mul]


/-- One of the two physical subinstances, retaining edge identifiers and setting
capacities outside the part to zero. -/
def piece (G : Instance) (tag : Fin G.nE → Bool) (b : Bool) : Instance :=
  G.withData (cap G tag b) (localDemand G (cap G tag b))

private theorem degree_nonterminal (G : Instance) {v : Fin G.nV} (hn : ¬Terminal G v) : G.demandDegree v = 0 := by
  have neq : ∀ i j, G.terminal i j ≠ v := fun i j h => hn ⟨i,j,h⟩
  simp [Instance.demandDegree,Commodity.all,Instance.source,Instance.target,neq]

private theorem piece_data (G : Instance) (tag : Fin G.nE → Bool) (b : Bool) (sep : Separated G tag)
    (orig : Minimum.Normalized G) (euler : Enlarged.JointEuler G)
    (sat : ∀ i j, 2*(piece G tag b).supplyDegree (G.terminal i j) = (piece G tag b).demandDegree (G.terminal i j)) :
    Minimum.Normalized (piece G tag b) ∧ Enlarged.IntegralDegrees (piece G tag b) ∧ Enlarged.JointEuler (piece G tag b) := by
  let H := piece G tag b
  have nonterm (v) (h : ¬Terminal G v) : H.demandDegree v = 0 := degree_nonterminal H h
  have sole (v) (hn : ¬Terminal G v) : H.supplyDegree v = 0 ∨ H.supplyDegree v = G.supplyDegree v := by
    by_cases ex : ∃ e, tag e = b ∧ 0 < G.capacity e ∧ 0 < incidences G v e
    · obtain ⟨e,side,hc,hi⟩ := ex
      right; rw [← supply_charge,← supply_charge]; apply Finset.sum_congr rfl
      intro f _
      change (if tag f = b then G.capacity f else 0) * incidences G v f = _
      by_cases fj : tag f = b
      · simp [fj]
      · by_cases hc' : 0 < G.capacity f <;> by_cases hi' : 0 < incidences G v f
        · exact False.elim (fj ((sep v hn e f hc hc' hi hi').symm.trans side))
        all_goals simp_all
    · left; rw [← supply_charge]; apply Finset.sum_eq_zero; intro f _
      change (if tag f = b then G.capacity f else 0) * incidences G v f = 0
      by_cases fj : tag f = b <;> by_cases hc : 0 < G.capacity f <;> simp_all
  refine ⟨⟨fun i j => by have := sat i j; change (piece G tag b).supplyDegree (G.terminal i j) = (piece G tag b).demandDegree (G.terminal i j) / 2; omega, ?_⟩,?_,?_⟩
  · intro v hv
    have nh : ¬Terminal G v := by
      rintro ⟨i,j,h⟩
      have hj : (List.finRange 3).any (fun k => G.terminal false k == v || G.terminal true k == v) :=
        List.any_eq_true.mpr ⟨j,List.mem_finRange _,by cases i <;> simp [h]⟩
      change Minimum.ordinary G v = true at hv
      simp [Minimum.ordinary,hj] at hv
    change H.supplyDegree v ≤ 4
    rcases sole v nh with eq | eq <;> rw [eq]
    · omega
    · exact orig.2 v hv
  · intro v; by_cases ht : Terminal G v
    · obtain ⟨i,j,rfl⟩ := ht; have h := sat i j; omega
    · change H.demandDegree v % 2 = 0; rw [nonterm v ht]
  · intro v; by_cases ht : Terminal G v
    · obtain ⟨i,j,rfl⟩ := ht; have h := sat i j; omega
    · have h := euler v
      rw [degree_nonterminal G ht] at h
      change (H.supplyDegree v + H.demandDegree v / 2) % 2 = 0
      rw [nonterm v ht]; rcases sole v ht with eq | eq <;> rw [eq]
      all_goals omega

private theorem decrease (G : Instance) (tag : Fin G.nE → Bool) (b : Bool)
    (other : ∃ e, tag e ≠ b ∧ 0 < G.capacity e) : Minimum.key (piece G tag b) < Minimum.key G := by
  let H := piece G tag b
  have sumList {α} (xs : List α) (f : α → Nat) (a : α → Bool) :
      (xs.map (fun x => if a x then f x else 0)).sum ≤ (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => cases h : a x <;> simp [h] <;> omega
  have lim : UnitSplit.ordinaryCapacity H (Minimum.ordinary H) ≤ UnitSplit.ordinaryCapacity G (Minimum.ordinary G) := by
    let keep := fun e => Minimum.ordinary G (G.edge e).1 && Minimum.ordinary G (G.edge e).2
    change ((List.finRange G.nE).map (fun e => if keep e then cap G tag b e else 0)).sum ≤
      ((List.finRange G.nE).map (fun e => if keep e then G.capacity e else 0)).sum
    have equivalence (e) : (if keep e then cap G tag b e else 0) =
        (if decide (tag e = b) then (if keep e then G.capacity e else 0) else 0) := by by_cases h : tag e = b <;> cases i : keep e <;> simp [h,cap]
    simp_rw [equivalence]; apply sumList
  have less : UnitSplit.physicalCapacity H < UnitSplit.physicalCapacity G := by
    obtain ⟨e,ne,pos⟩ := other
    change ((List.finRange G.nE).map (cap G tag b)).sum < ((List.finRange G.nE).map G.capacity).sum
    rw [← List.sum_toFinset _ (List.nodup_finRange _), ← List.sum_toFinset _ (List.nodup_finRange _)]
    apply Finset.sum_lt_sum
    · intro i _; dsimp [cap]; split <;> omega
    · exact ⟨e,by simp,by simpa [cap,ne] using pos⟩
  rcases lt_or_eq_of_le lim with lt | eq
  · exact Prod.Lex.left _ _ lt
  · change toLex (UnitSplit.ordinaryCapacity H (Minimum.ordinary H), _) < toLex (UnitSplit.ordinaryCapacity G (Minimum.ordinary G), _)
    rw [eq]; exact Prod.Lex.right _ (Prod.Lex.left _ _ less)


/-- Saturated terminals yield real stocks in both pieces, even when the ordinary
vertices of the input are not Eulerian. Local quotas are integer numerators. -/
theorem separated_real {G : Instance} (tag : Fin G.nE → Bool) (split : Separated G tag)
    (st : ∀ i j, 2*G.supplyDegree (G.terminal i j) = G.demandDegree (G.terminal i j))
    (real : Enlarged.FractionallyFeasible G) :
    (∀ b, Enlarged.FractionallyFeasible (piece G tag b)) ∧
    (∀ b i j, 2*(piece G tag b).supplyDegree (G.terminal i j) = (piece G tag b).demandDegree (G.terminal i j)) ∧
    ∀ k, (piece G tag false).demand k + (piece G tag true).demand k = G.demand k := by
  obtain ⟨F,nn,quota,loads⟩ := real
  have sat (i j) := saturation_real _ (st i j) F nn quota loads
  have mono (x) (hx : x ∈ F) (pos : 0 < x.2) (e) (u : x.1.uses e) : tag e = firstSide (G := G) tag x.1.steps := by
    apply mono_walk tag split x.1.steps x.1.walksTo _ _ e (List.contains_iff_mem.mp u)
    · rintro v ⟨i,j,rfl⟩; exact (sat i j).2 x hx pos
    · intro j hj
      have hu : x.1.uses j := List.contains_iff_mem.mpr hj
      have h : x.2 ≤ F.load j := (weight_nonneg_entry F (fun p => p.uses j) nn).2 x hx hu
      exact_mod_cast pos.trans_le (h.trans (loads j))
  let R := fun b => part F tag b
  have posR (b) (x) (hx : x ∈ R b) := nn x (List.mem_filter.mp hx).1
  have eqs (b i j) : ((G.withData (cap G tag b) G.demand).supplyDegree (G.terminal i j) : ℝ) =
      (Commodity.all.map (fun k => (R b).amount k * (endpoints G (G.terminal i j) k : ℝ))).sum := by
    apply local_balance
    · intro e hi; rw [component_load F tag b mono nn, (sat i j).1 e hi]; simp [cap]
    · intro x hx hp; exact (sat i j).2 x (List.mem_filter.mp hx).1 hp
    · exact posR b
  have qs (b) := local_quota (R b) (cap G tag b) (posR b) (eqs b)
  refine ⟨?_,fun b => local_saturated (R b) (cap G tag b) (eqs b) (qs b),?_⟩
  · intro b
    let H := piece G tag b
    let T : RealStock H := (R b).map (fun x => (x.1.withData (cap G tag b) H.demand,x.2))
    have mass (keep : Route H → Bool) : Stock.weightWhere T keep = Stock.weightWhere (R b)
        (fun p => keep (p.withData (cap G tag b) H.demand)) := Stock.weightWhere_map (H := H) (R b)
          (fun p => p.withData (cap G tag b) H.demand) id rfl (fun _ _ => rfl) keep
    refine ⟨T,?_,?_,?_⟩
    · intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx; exact posR b y hy
    · intro k; have h : T.amount k = (R b).amount k := mass _; rw [h]; exact qs b k
    · intro e; have h : T.load e = (R b).load e := mass _; rw [h,component_load F tag b mono nn]
      change _ ≤ (cap G tag b e : ℝ); by_cases he : tag e = b <;> simp [cap,he,loads]
  · intro k
    change localDemand G (cap G tag false) k + localDemand G (cap G tag true) k = _
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_add,← qs false k,← qs true k,← mul_add,← quota]
    exact congrArg (2*·) (sum_parts F tag (fun p => decide (p.commodity = k)))

/-- Reassemble the two half-grid stocks on physical edges when their quotas sum. -/
theorem separated_restore {G : Instance} (tag : Fin G.nE → Bool)
    (sum : ∀ k, (piece G tag false).demand k + (piece G tag true).demand k = G.demand k)
    (route : ∀ b, Enlarged.HalfIntegrallyFeasible (piece G tag b)) : Enlarged.HalfIntegrallyFeasible G := by
  have lift (b) : ∃ H : NatStock G, (∀ k, H.amount k = localDemand G (cap G tag b) k) ∧ ∀ e, H.load e ≤ 2*cap G tag b e := by
    obtain ⟨H,q,l⟩ := route b
    let C := fun (p : Route (piece G tag b)) => Route.forgetData (G := G) (c := cap G tag b) (d := localDemand G (cap G tag b)) p
    have wt (keep : Route G → Bool) := Stock.weightWhere_map H C id rfl (fun _ _ => rfl) keep
    exact ⟨H.map (fun x : Route (piece G tag b) × Nat => (C x.1,x.2)), fun k => (wt (fun p => decide (p.commodity = k))).trans (q k),
      fun e => (wt (fun p => p.uses e)).le.trans (l e)⟩
  obtain ⟨A,aa,al⟩ := lift false
  obtain ⟨B,ba,bl⟩ := lift true
  refine ⟨A++B,?_,?_⟩
  · intro k; rw [NatStock.amount_append,aa,ba]
    exact sum k
  · intro e; rw [NatStock.load_append]
    apply (Nat.add_le_add (al e) (bl e)).trans
    cases h : tag e <;> simp [cap,h]


/-- Any normalized minimal counterexample has just one nonempty part after
ordinary vertices are separated at true terminals. The two child instances
use only their own physical capacities, and their local half-grid solutions
concatenate on the original edge identifiers. -/
theorem no_nontrivial_partition {G : Instance} (min : Minimum.Minimal G) (tag : Fin G.nE → Bool)
    (split : Separated G tag) : ¬(∀ b : Bool, ∃ e, tag e = b ∧ 0 < G.capacity e) := by
  intro nonempty
  obtain ⟨⟨norm,integ,euler,real,fail⟩,smaller⟩ := min
  have st (i j) : 2 * G.supplyDegree (G.terminal i j) = G.demandDegree (G.terminal i j) := by
    have := norm.1 i j; have := integ (G.terminal i j); omega
  obtain ⟨feas,sat,sum⟩ := separated_real tag split st real
  apply fail (separated_restore tag sum _)
  intro b
  have sub := piece_data G tag b split norm euler (sat b)
  have other : ∃ e, tag e ≠ b ∧ 0 < G.capacity e := by
    obtain ⟨e,h,p⟩ := nonempty (!b); exact ⟨e,by cases b <;> simp_all,p⟩
  by_contra bad
  exact smaller _ (decrease G tag b other) ⟨sub.1,sub.2.1,sub.2.2,feas b,bad⟩

/-- Consecutive positive-capacity edges share an ordinary vertex. -/
def Adjacent (G : Instance) (e f : Fin G.nE) : Prop :=
  0 < G.capacity e ∧ 0 < G.capacity f ∧ ∃ v, ¬Terminal G v ∧
    0 < incidences G v e ∧ 0 < incidences G v f

/-- The support of a normalized minimal bad instance is connected through
ordinary vertices. True terminals are allowed only at the ends of each edge chain. -/
theorem support_connected {G : Instance} (min : Minimum.Minimal G) (e f : Fin G.nE)
    (pe : 0 < G.capacity e) (pf : 0 < G.capacity f) : Relation.ReflTransGen (Adjacent G) e f := by
  classical
  by_contra dis
  let tag := fun i => decide (Relation.ReflTransGen (Adjacent G) e i)
  have sep : Separated G tag := by
    intro v hv a b pa pb ia ib
    have forward : Adjacent G a b := ⟨pa,pb,v,hv,ia,ib⟩
    have backward : Adjacent G b a := ⟨pb,pa,v,hv,ib,ia⟩
    by_cases h : Relation.ReflTransGen (Adjacent G) e a
    · simp [tag,h,h.tail forward]
    · have hn : ¬Relation.ReflTransGen (Adjacent G) e b := fun h' => h (h'.tail backward)
      simp [tag,h,hn]
  apply no_nontrivial_partition min tag sep
  intro side
  cases side with
  | false => exact ⟨f,by simpa [tag] using dis,pf⟩
  | true => exact ⟨e,by simp [tag,Relation.ReflTransGen.refl],pe⟩

/-- Terminal saturation in a separated piece transfers normalization,
integral terminal degrees, and joint Euler parity to that piece. -/
theorem normalized_piece (G : Instance) (tag : Fin G.nE → Bool) (b : Bool)
    (sep : Separated G tag) (orig : Minimum.Normalized G) (euler : Enlarged.JointEuler G)
    (sat : ∀ i j, 2*(piece G tag b).supplyDegree (G.terminal i j) =
      (piece G tag b).demandDegree (G.terminal i j)) :
    Minimum.Normalized (piece G tag b) ∧ Enlarged.IntegralDegrees (piece G tag b) ∧
      Enlarged.JointEuler (piece G tag b) :=
  piece_data G tag b sep orig euler sat

end Multiflow.Components
