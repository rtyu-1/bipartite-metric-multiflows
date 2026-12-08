import Multiflow.Existence.Splitting.SkewTurns
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Paying a skew turn deficit with actual exterior walks -/
namespace Multiflow.LevelZero.SkewTurns
open Multiflow.Gamma (Label dist dist_triangle dist_symm dist_eq_zero SupplyEdge cost)

variable {V : Type u}

/-- A walk uses named physical edges in either direction and may repeat them. -/
inductive Walk (E : List (SupplyEdge V)) : V → V → Type u where
  | nil (v : V) : Walk E v v
  | forward (i : Fin E.length) {v} (tail : Walk E E[i].dst v) : Walk E E[i].src v
  | reverse (i : Fin E.length) {v} (tail : Walk E E[i].src v) : Walk E E[i].dst v

def Walk.count {E : List (SupplyEdge V)} {a b} (w : Walk E a b) (i : Fin E.length) : Nat :=
  match w with
  | .nil _ => 0
  | .forward j rest | .reverse j rest => (if j = i then 1 else 0) + rest.count i

def edgeLength (f : V → Label) (e : SupplyEdge V) : Nat := dist (f e.src) (f e.dst)

theorem Walk.length_bound {E : List (SupplyEdge V)} {a b} (w : Walk E a b) (f : V → Label) :
    dist (f a) (f b) ≤ ∑ i : Fin E.length, w.count i * edgeLength f E[i] := by
  induction w with
  | nil v => simp [Walk.count, (dist_eq_zero _ _).mpr rfl]
  | forward i tail ih =>
    simp only [Walk.count, Nat.add_mul, Finset.sum_add_distrib]
    simp [ite_mul, edgeLength] at ih ⊢
    exact (dist_triangle _ _ _).trans (Nat.add_le_add_left ih _)
  | @reverse i v tail ih =>
    simp only [Walk.count, Nat.add_mul, Finset.sum_add_distrib]
    simp [ite_mul, edgeLength] at ih ⊢
    have ht := dist_triangle (f E[i].dst) (f E[i].src) (f v)
    rw [dist_symm (f E[i].dst) (f E[i].src)] at ht
    exact ht.trans (Nat.add_le_add_left ih _)

structure Routed (E : List (SupplyEdge V)) where
  src : V
  dst : V
  walk : Walk E src dst
  weight : ℝ
  nonneg : 0 ≤ weight

structure Ticket where
  src : Label
  dst : Label
  weight : ℝ

noncomputable def Ticket.bill (t : Ticket) : ℝ := t.weight * (dist t.src t.dst : ℝ)

def Routed.ticket {E : List (SupplyEdge V)} (r : Routed E) (f : V → Label) : Ticket :=
  ⟨f r.src, f r.dst, r.weight⟩

noncomputable def Routed.load {E : List (SupplyEdge V)} (routes : List (Routed E)) (i : Fin E.length) : ℝ :=
  (routes.map fun r => r.weight * (r.walk.count i : ℝ)).sum

private theorem bills_le_load {E : List (SupplyEdge V)} (routes : List (Routed E)) (f : V → Label) :
    ((routes.map (fun r => r.ticket f)).map Ticket.bill).sum ≤
      ∑ i : Fin E.length, Routed.load routes i * (edgeLength f E[i] : ℝ) := by
  induction routes with
  | nil => simp [Routed.load]
  | cons r rs ih =>
    have hl : (dist (f r.src) (f r.dst) : ℝ) ≤
        ∑ i : Fin E.length, (r.walk.count i : ℝ) * (edgeLength f E[i] : ℝ) := by
      exact_mod_cast r.walk.length_bound f
    have hw := mul_le_mul_of_nonneg_left hl r.nonneg
    rw [Finset.mul_sum] at hw
    simp only [← mul_assoc] at hw
    simp only [List.map_cons, List.sum_cons, Routed.load, List.map_map, Function.comp_def,
      Ticket.bill, Routed.ticket, add_mul, Finset.sum_add_distrib] at ih ⊢
    exact add_le_add hw ih

private theorem cost_sum (E : List (SupplyEdge V)) (f : V → Label) :
    cost f E = ∑ i : Fin E.length, E[i].capacity * edgeLength f E[i] := by
  induction E with
  | nil => simp [cost]
  | cons e es ih =>
    let g : Fin (es.length + 1) → Nat := fun i => (e :: es)[i].capacity * edgeLength f (e :: es)[i]
    change cost f (e :: es) = ∑ i, g i
    rw [Fin.sum_univ_succ g]
    change e.capacity * edgeLength f e + cost f es =
      e.capacity * edgeLength f e + ∑ i : Fin es.length, es[i].capacity * edgeLength f es[i]
    rw [ih]

theorem routed_bill_le_cost {E : List (SupplyEdge V)} (routes : List (Routed E)) (f : V → Label)
    (capacity : ∀ i, Routed.load routes i ≤ (E[i].capacity : ℝ)) :
    ((routes.map (fun r => r.ticket f)).map Ticket.bill).sum ≤ (cost f E : ℝ) := by
  apply (bills_le_load routes f).trans
  rw [cost_sum]
  push_cast
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (capacity i) (Nat.cast_nonneg _)

/-- Outside tails of a through fragment. A true-arm fragment has only one
outside tail. Its missing prefix has price zero in the deficit definition. -/
noncomputable def tailTickets (k : ABBOrder) (third : Bool) (e : Fragment) : List Ticket :=
  let (u,v) := ports e.turn
  let last : Ticket := ⟨pin k third v, e.ends.2, e.weight⟩
  match u with
  | none => [last]
  | some i => [⟨pin k third i, e.ends.1, e.weight⟩, last]

private theorem tails_pay (k : ABBOrder) (j : Bool) (es : List Fragment) :
    ((es.flatMap (tailTickets k j)).map Ticket.bill).sum + deficit k j es =
      4 * (es.map Fragment.weight).sum := by
  induction es with
  | nil => simp [deficit]
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, deficit, List.map_cons, List.sum_cons]
    have term : ((tailTickets k j e).map Ticket.bill).sum +
        e.weight * (coefficient k j e.turn e.ends : ℝ) = 4 * e.weight := by
      unfold tailTickets coefficient
      rcases hp : ports e.turn with ⟨u,v⟩
      cases u <;> simp [Ticket.bill, d] <;> ring
    linarith only [term, ih]

/-- A paid stock decomposes into listed exterior tails and unaffected
whole paths. Each ticket is matched with an actual physical walk; the
load counts every traversal. -/
structure RoutedStock (E : List (SupplyEdge V)) (f : V → Label)
    (k : ABBOrder) (third : Bool) (es : List Fragment) (target : Int) where
  unaffected : List Ticket
  uncut : ∀ t ∈ unaffected, dist t.src t.dst = 4
  routed : List (Routed E)
  tickets : routed.map (fun r => r.ticket f) = es.flatMap (tailTickets k third) ++ unaffected
  capacity : ∀ i, Routed.load routed i ≤ (E[i].capacity : ℝ)
  quota : (target : ℝ) = 4 * ((es.map Fragment.weight).sum + (unaffected.map Ticket.weight).sum)

/-- The blocker costs at most `target - 2`; since its exterior covers the
routed walks, at least two units must be accounted for by through fragments. -/
theorem deficit_of_routing (E : List (SupplyEdge V)) (f : V → Label)
    (k : ABBOrder) (j : Bool) (es : List Fragment) (target : Int)
    (S : RoutedStock E f k j es target) (blockCost : (cost f E : Int) ≤ target - 2) :
    2 ≤ deficit k j es := by
  have pay := routed_bill_le_cost S.routed f S.capacity
  rw [S.tickets, List.map_append, List.sum_append] at pay
  have whole (l : List Ticket) (h : ∀ t ∈ l, dist t.src t.dst = 4) :
      (l.map Ticket.bill).sum = 4 * (l.map Ticket.weight).sum := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have hl := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp [Ticket.bill, h t (by simp), hl, mul_add, mul_comm]
  rw [whole S.unaffected S.uncut] at pay
  have hc : (cost f E : ℝ) ≤ (target : ℝ) - 2 := by exact_mod_cast blockCost
  linarith only [pay, tails_pay k j es, hc, S.quota]

private def witnessPins (k : ABBOrder) (third : Bool) : Pins :=
  if third then ⟨k.types.thd, k.types.thd, 2⟩ else ⟨k.types.snd, 2, k.types.snd⟩

/-- The same weighted exterior walks serve both blockers. Relabeling the
exterior only changes their tickets. The prescribed endpoint pairings
and the three mass balances are inputs from the one-sided skew theorem. -/
structure PhysicalSkew {W : Type u} (G : DeletedStar W) (target : Int) (k : ABBOrder) where
  fragments : List Fragment
  routes : List (Routed G.edges)
  arm : mass .gamma fragments + mass .arm fragments = 1
  liveA : mass .gamma fragments + mass .a fragments = 1/2
  liveB : mass .b fragments = 1/2
  realizes (j : Bool) (f : W → Label) :
    ∃ S : RoutedStock G.edges (G.assign (witnessPins k j) f) k j fragments target, S.routed = routes

private theorem old_le_split {W : Type u} (G : DeletedStar W) (p : Pins) (f : W → Label)
    (k : DeletedStar.Split) :
    (cost (G.assign p f) G.edges : Int) ≤ cost (G.assign p f) (G.splitGraph k) := by
  cases k <;> simp [DeletedStar.splitGraph, DeletedStar.unitEdge, cost] <;> omega

theorem no_live_abb_of_routed_skew {W : Type u} (G : DeletedStar W) (target : Int)
    (k : ABBOrder) (x y : Label) (bounds : G.GraphBounds target)
    (block : G.Blockers target k.types x y) (S : PhysicalSkew G target k) : False := by
  apply no_live_abb_of_blockers G target k x y bounds block
  refine ⟨S.fragments, S.arm, S.liveA, S.liveB, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := block.second
    obtain ⟨pay, _⟩ := S.realizes false f
    exact deficit_of_routing _ _ _ _ _ _ pay ((old_le_split G _ f .second).trans hf)
  · obtain ⟨f, hf⟩ := block.third
    obtain ⟨pay, _⟩ := S.realizes true f
    exact deficit_of_routing _ _ _ _ _ _ pay ((old_le_split G _ f .third).trans hf)

end Multiflow.LevelZero.SkewTurns
