import Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
import Mathlib.Algebra.BigOperators.Fin

/-! Incidence accounting for the sparse physical switch. -/
namespace Multiflow.DoubleClique.SparseTurns.SwitchGraph
open private contacts wire number base entrance segments lastPort closeSite pairs sitePorts internalEdges
  owner_port terminal from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize

variable {n m : ℕ} (G : Network n m) (rows : List (Row G))

private def pay (f : α → ℕ) (xs : List α) := (xs.map f).sum
private def incidence (f : α → ℕ) (z : α × α) := f z.1 + f z.2

private theorem pay_part {N : ℕ} (xs : List α) (key : α → Fin N) (f : α → ℕ) :
    (∑ i, pay f (xs.filter fun x => decide (key x = i))) = pay f xs := by
  induction xs with
  | nil => simp [pay]
  | cons x xs ih =>
    have step (i : Fin N) : pay f ((x::xs).filter (fun z => decide (key z = i))) =
        (if key x = i then f x else 0) + pay f (xs.filter (fun z => decide (key z = i))) := by
      by_cases h : key x = i <;> simp [h,pay]
    simp only [step, Finset.sum_add_distrib, ih]
    simp [pay]

private theorem pay_flat (xs : List α) (g : α → List β) (f : β → ℕ) :
    pay f (xs.flatMap g) = pay (fun x => pay f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [pay] using congrArg (pay f (g x) + ·) ih

private theorem pay_fin {N : ℕ} (f : Fin N → ℕ) : pay f (List.finRange N) = ∑ i, f i :=
  (Fin.sum_univ_def f).symm

private theorem pay_segments (f : α → ℕ) (a : α) (xs : List α) :
    pay (incidence f) (segments a xs) + f (xs.getLastD a) = f a + 2*pay f xs := by
  induction xs generalizing a with
  | nil => simp [pay, segments]
  | cons x xs ih =>
    have h := ih x
    have last : (x::xs).getLastD a = xs.getLastD x := by cases xs <;> rfl
    rw [last]
    simp only [segments,pay,incidence,List.map_cons,List.sum_cons] at h ⊢
    omega

private theorem pay_pairs (f : α → ℕ) : (xs : List α) → Even xs.length →
    pay (incidence f) (pairs xs) = pay f xs
  | [], _ => rfl
  | [x], h => by rcases h with ⟨k,hk⟩; simp at hk; omega
  | x :: y :: xs, even => by
    have ev : Even xs.length := by
      rcases even with ⟨k,h⟩
      exact ⟨k-1,by simp only [List.length_cons] at h; omega⟩
    have h := pay_pairs f xs ev
    simpa [pairs,pay,incidence,Nat.add_assoc] using congrArg (f x + ·) (congrArg (f y + ·) h)

private theorem visit_total (w : Vertex G rows → ℕ) :
    (∑ p, pay w (wire G rows p)) = 2 * ∑ i, w (.inr i) := by
  change (∑ p, pay w (((contacts G rows).filter (fun z => decide (z.1 = p))).map _)) = _
  simp only [pay, List.map_map]
  change (∑ p, pay (fun z => w (.inr z.2)) ((contacts G rows).filter fun z => decide (z.1=p))) = _
  rw [pay_part, contacts, pay_flat, pay_fin]
  simp [pay, ← Finset.sum_add_distrib, two_mul]

/-- The last free port of every wire at an ordinary vertex is paired there.
The condition is stated in terms of the original graph's numbered ports. -/
private theorem closure_total (even : ∀ v, terminal G v = false → Even (sitePorts G v).length)
    (w : Vertex G rows → ℕ) :
    (∑ v, pay (incidence w) (closeSite G rows v)) =
      ∑ p, if terminal G (owner G p) then 0 else w (lastPort G rows p) := by
  let f := fun p => if terminal G (owner G p) then 0 else w (lastPort G rows p)
  have atSite (v : Fin G.nV) :
      pay (incidence w) (closeSite G rows v) = pay f (sitePorts G v) := by
    have rewriteCosts (g : Port G → ℕ) (h : ∀ p ∈ sitePorts G v, f p = g p) :
        pay f (sitePorts G v) = pay g (sitePorts G v) :=
      congrArg List.sum (List.map_congr_left h)
    by_cases isTerm : terminal G v = true
    · have eq := rewriteCosts (fun _ => 0) (fun p hp => by
        have own := of_decide_eq_true (List.mem_filter.mp hp).2; simp [f,own,isTerm])
      rw [eq]
      simp [closeSite,isTerm,pay,List.map_const']
    · have ev := even v (Bool.eq_false_of_not_eq_true isTerm)
      have eq := rewriteCosts (fun p => w (lastPort G rows p)) (fun p hp => by
        have own := of_decide_eq_true (List.mem_filter.mp hp).2; simp [f,own,isTerm])
      rw [eq]
      simp only [closeSite, if_neg isTerm]
      rw [pay_pairs w _ (by simpa using ev)]
      simp [pay, List.map_map, Function.comp_def]
  simp only [atSite,sitePorts]
  rw [pay_part, pay_fin]

private theorem weighted_internal (even : ∀ v, terminal G v = false → Even (sitePorts G v).length)
    (w : Vertex G rows → ℕ) :
    pay (incidence w) (internalEdges G rows) +
      (∑ p, if terminal G (owner G p) then w (lastPort G rows p) else 0) =
      (∑ p, w (base G rows p)) + 4 * ∑ i, w (.inr i) := by
  let seg := fun p => pay (incidence w) (segments (base G rows p) (wire G rows p))
  have each (p : Port G) :
      seg p + (if terminal G (owner G p) then 0 else w (lastPort G rows p)) +
        (if terminal G (owner G p) then w (lastPort G rows p) else 0) =
        w (base G rows p) + 2*pay w (wire G rows p) := by
    have h := pay_segments w (base G rows p) (wire G rows p)
    cases ht : terminal G (owner G p) <;> simpa [ht,seg,lastPort] using h
  have all := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _ => each p)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, visit_total] at all
  have splitPay (l r : List (Vertex G rows × Vertex G rows)) :
      pay (incidence w) (l++r) = pay (incidence w) l + pay (incidence w) r := by simp [pay]
  rw [internalEdges, splitPay, pay_flat, pay_flat, pay_fin, pay_fin, closure_total G rows even]
  change (∑ p, seg p) + _ + _ = _ at all
  simpa only [seg, ← Nat.mul_assoc] using all

private def portEquiv : Fin G.nE × Bool ≃ Port G :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ 2)))

private theorem port_sum (f : Port G → ℕ) :
    (∑ p, f p) = ∑ e, (f (port G e false) + f (port G e true)) := by
  rw [← (portEquiv G).sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool, Nat.add_comm]
  congr 1 <;> congr 1 <;> apply Fin.ext <;> simp [portEquiv,port,finTwoEquiv,Nat.add_comm]

private theorem port_count (v : Fin G.nV) :
    (sitePorts G v).length = degree G (fun _ => 1) v := by
  have count (ps : List (Port G)) :
      (ps.filter (fun p => decide (owner G p = v))).length =
        pay (fun p => if owner G p = v then 1 else 0) ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => by_cases h : owner G p = v <;> simp [pay,h] at ih ⊢ <;> omega
  rw [sitePorts,count,pay_fin,port_sum]
  simp [degree,owner_port]

private def hit [DecidableEq α] (z x : α) : ℕ := if x = z then 1 else 0

private theorem degree_parts (z : Vertex G rows) :
    degree (network G rows) (fun _ => 1) (number G rows z) =
      (∑ p, hit z (entrance G rows p)) + pay (incidence (hit z)) (internalEdges G rows) := by
  let fee := fun (e : Fin (network G rows).nE) =>
    (if ((network G rows).edge e).1 = number G rows z then 1 else 0) +
    (if ((network G rows).edge e).2 = number G rows z then 1 else 0)
  change (∑ e, fee e) = _
  refine (Fin.sum_univ_add (a := G.nE) (b := (internalEdges G rows).length) fee).trans ?_
  rw [port_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [fee,network,hit]
  · rw [Fin.sum_univ_def]
    let es := internalEdges G rows
    have eq (i : Fin es.length) :
        fee (i.natAdd G.nE) = incidence (hit z) (es.get i) := by
      simp [fee,network,es,incidence,hit]
    simp only [eq, pay]
    have h := congrArg (List.map (incidence (hit z))) (List.finRange_map_get es)
    simpa only [List.map_map, Function.comp_apply] using congrArg List.sum h

/-- Every turn of the known class stock takes place at an ordinary site. -/
def OrdinaryTurns : Prop := ∀ i : Fin rows.length,
    (∀ t, owner G (rows.get i).arrival ≠ G.terminal t) ∧
    (∀ t, owner G (rows.get i).departure ≠ G.terminal t)

private theorem terminal_last (ord : OrdinaryTurns G rows) (p : Port G)
    (term : terminal G (owner G p) = true) : lastPort G rows p = base G rows p := by
  obtain ⟨t,ht⟩ := of_decide_eq_true term
  have no : wire G rows p = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    obtain ⟨⟨q,i⟩,inq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨entry,same⟩ := List.mem_filter.mp inq
    have qp : q = p := of_decide_eq_true same
    subst q
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp entry
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with eq | eq <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    · exact (ord _).1 t ht.symm
    · exact (ord _).2 t ht.symm
  simp [lastPort,no]

private theorem degree_formula (euler : InnerEuler G (fun _ => 1))
    (ord : OrdinaryTurns G rows) (z : Vertex G rows) :
    degree (network G rows) (fun _ => 1) (number G rows z) +
        (∑ p, if terminal G (owner G p) then hit z (base G rows p) else 0) =
      (∑ p, hit z (entrance G rows p)) +
      (∑ p, hit z (base G rows p)) + 4 * ∑ i, hit z (.inr i) := by
  have ev (v : Fin G.nV) (ordinary : terminal G v = false) : Even (sitePorts G v).length := by
    rw [port_count]
    apply euler v
    intro t same
    have h : terminal G v = true := decide_eq_true (show ∃ j, G.terminal j = v from ⟨t,same.symm⟩)
    simp [ordinary] at h
  have h := weighted_internal G rows ev (hit z)
  have restore (p : Port G) :
      (if terminal G (owner G p) then hit z (lastPort G rows p) else 0) =
        (if terminal G (owner G p) then hit z (base G rows p) else 0) := by
    by_cases hp : terminal G (owner G p) = true <;> simp [hp,terminal_last G rows ord p]
  simp only [restore] at h
  rw [degree_parts]
  omega

/-- After matching all free wire ends at their original sites, old ordinary
slots have degree zero, the bare ports have degree zero or two, and every used
crossing has degree four. Loops are counted twice by `degree`. -/
theorem ordinary_degrees (euler : InnerEuler G (fun _ => 1)) (ord : OrdinaryTurns G rows)
    (v : Fin (network G rows).nV) (hv : ∀ t, v ≠ (network G rows).terminal t) :
    let d := degree (network G rows) (fun _ => 1) v
    d = 0 ∨ d = 2 ∨ d = 4 := by
  obtain ⟨z,rfl⟩ := (number G rows).surjective v
  have total := degree_formula G rows euler ord z
  rcases z with (u | p) | i
  · have skip (p : Port G) : hit (.inl (.inl u)) (entrance G rows p) = 0 := by
      unfold entrance
      split
      next term =>
        obtain ⟨t,ht⟩ := of_decide_eq_true term
        have ne : owner G p ≠ u := by
          intro same
          have eq : G.terminal t = u := ht.trans same
          exact hv t (congrArg (number G rows) (congrArg (Sum.inl ∘ Sum.inl) eq.symm))
        simp [hit,ne]
      · rfl
    left
    simp only [skip] at total
    simpa [hit,base] using total
  · let active := terminal G (owner G p)
    have left (q : Port G) :
        (if terminal G (owner G q) then hit (.inl (.inr p)) (base G rows q) else 0) =
          if q = p then (if active then 1 else 0) else 0 := by
      by_cases qp : q = p <;> by_cases t : terminal G (owner G q) = true <;> simp_all [hit,base,active]
    have right (q : Port G) : hit (.inl (.inr p)) (entrance G rows q) =
          if q = p then (if active then 0 else 1) else 0 := by
      by_cases qp : q = p <;> by_cases t : terminal G (owner G q) = true <;> simp_all [hit,entrance,base,active]
    simp only [left,right] at total
    simp [base,hit] at total
    cases t : active <;> simp [t] at total <;> omega
  · have external_zero (q : Port G) : hit (.inr i) (entrance G rows q) = 0 := by
      unfold entrance
      split <;> rfl
    right; right
    simp only [external_zero] at total
    simpa [hit,base] using total

/-- The concrete padded sparse generator satisfies the exact unit-four
contract required by the recursive solver. The original unit graph must
be inner Eulerian; all listed turns must be made at ordinary ports. -/
theorem padded_unitFour (euler : InnerEuler G (fun _ => 1)) (ord : OrdinaryTurns G rows) :
    Island.UnitFour (FourValent.Pad.graph (network G rows)) (FourValent.Pad.cap (network G rows)) :=
  FourValent.Pad.normal _ (ordinary_degrees G rows euler ord)

/-- The matching already enforces the ordinary-site premise when its keys
are ordinary and the endpoint labels describe their physical incidence. -/
theorem reports_ordinary [DecidableEq κ] (uses : List (LaneUse κ (Port G))) (site : κ → Fin G.nV)
    (located : ∀ a ∈ uses, owner G a.toPort = site a.toKey ∧ owner G a.fromPort = site a.fromKey)
    (keys : List κ) (ordinary : ∀ k ∈ keys, ∀ t, site k ≠ G.terminal t)
    (balance : ∀ k ∈ keys,
      mass (fun _ => true) (arrivals uses k) = mass (fun _ => true) (departures uses k)) :
    OrdinaryTurns G ((reports uses keys balance).flatMap fun r => r.2.1) := by
  intro i
  have same := reports_local G uses site located keys balance i
  suffices first : ∀ t, owner G (((reports uses keys balance).flatMap (fun r : κ × List (Row G) × ℕ => r.2.1)).get i).arrival
      ≠ G.terminal t from ⟨first, same ▸ first⟩
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp (List.get_mem _ i)
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨a,ha,eq⟩ := ((atSite uses k.val (balance _ k.property)).ports mem).1
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨inside,key⟩ := List.mem_filter.mp hx
  have atKey : x.toKey = k.val := of_decide_eq_true key
  have own := (located x inside).1
  rw [atKey] at own
  rw [← eq]
  exact own.symm ▸ ordinary _ k.property

/-- On the graph passed to the unit solver, including all allocated padding
edges, the total size is bounded by the number of directed classes, original
edges and tail paths. The compressed graph and conserved lane stock are inputs. -/
theorem padded_generator [DecidableEq κ] (edges : List (SharedEdge χ ι))
    (locations : χ → ι → (κ × Port G) × (κ × Port G))
    (shortcuts : List (LaneUse κ (Port G))) (k h : Nat)
    (few : ∀ e ∈ edges, e.fragments.length ≤ 2*k ∧ e.lanes.length ≤ 2*k+1)
    (chains : shortcuts.length ≤ 2*k*edges.length+h)
    (reduced : G.nE ≤ (4*k+1)*edges.length+h) (euler : InnerEuler G (fun _ => 1))
    (keys : List κ) (nd : keys.Nodup) (site : κ → Fin G.nV)
    (ord : ∀ key ∈ keys, ∀ t, site key ≠ G.terminal t)
    (located : ∀ a ∈ packedUses edges locations shortcuts,
      owner G a.toPort = site a.toKey ∧ owner G a.fromPort = site a.fromKey)
    (balanced : ∀ key ∈ keys,
      mass (fun _ => true) (arrivals (packedUses edges locations shortcuts) key) =
      mass (fun _ => true) (departures (packedUses edges locations shortcuts) key)) :
    let turns := (reports _ keys balanced).flatMap fun r => r.2.1
    let H := network G turns
    Island.UnitFour (FourValent.Pad.graph H) (FourValent.Pad.cap H) ∧
      (FourValent.Pad.graph H).nV + (FourValent.Pad.graph H).nE ≤
        3*G.nV + (92*k+28)*edges.length + 18*h := by
  let turns := (reports _ keys balanced).flatMap fun r => r.2.1
  refine ⟨padded_unitFour G turns euler
    (reports_ordinary G _ site located keys ord balanced), ?_⟩
  have cap := padded_size G turns
  have size : turns.length ≤ (12*k+4)*edges.length+2*h := by
    simpa [turns,List.length_flatMap] using
      generator_turns edges locations shortcuts k h few chains keys nd balanced
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at size reduced ⊢
  change (FourValent.Pad.graph (network G turns)).nV + (FourValent.Pad.graph (network G turns)).nE ≤ _
  omega

end Multiflow.DoubleClique.SparseTurns.SwitchGraph
