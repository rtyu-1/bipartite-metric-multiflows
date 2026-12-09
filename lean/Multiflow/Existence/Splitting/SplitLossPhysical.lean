import Multiflow.Existence.Splitting.SplitLossBound
import Multiflow.Model.Networks.ExteriorDeficit

/-! Three split losses measured on one physical exterior stock. Cut a path
through the deleted center into its two terminal arms, and leave bypassing
paths intact. A route may have a trivial exterior arm when its port is
already a terminal. Every traversal of a physical exterior edge is billed. -/
namespace Multiflow.SplitLoss.Physical

open Gamma (Label SupplyEdge cost)
open LevelZero.SkewTurns (Walk Routed Ticket routed_bill_le_cost)

def left : Fin 6 → Fin 4
  | 0 | 2 | 4 => 0
  | 1 => 2
  | _ => 1

def right : Fin 6 → Fin 4
  | 0 => 1
  | 2 | 5 => 2
  | _ => 3

variable {V T : Type}

structure Through (E : List (SupplyEdge V)) (v : Fin 4 → V) (term : T → V) (k : Fin 6) where
  src : T
  dst : T
  first : Walk E (term src) (v (left k))
  second : Walk E (term dst) (v (right k))
  weight : ℝ
  nonneg : 0 ≤ weight

structure Bypass (E : List (SupplyEdge V)) (term : T → V) where
  src : T
  dst : T
  path : Walk E (term src) (term dst)
  weight : ℝ
  nonneg : 0 ≤ weight

structure Stock (E : List (SupplyEdge V)) (v : Fin 4 → V) (term : T → V) where
  turns : (k : Fin 6) → List (Through E v term k)
  unaffected : List (Bypass E term)

variable {E : List (SupplyEdge V)} {v : Fin 4 → V} {term : T → V}

private def both {k} (a : Through E v term k) : List (Routed E) :=
  [⟨_,_,a.first,a.weight,a.nonneg⟩,⟨_,_,a.second,a.weight,a.nonneg⟩]

private def intact (a : Bypass E term) : Routed E := ⟨_,_,a.path,a.weight,a.nonneg⟩

def Stock.exterior (S : Stock E v term) : List (Routed E) :=
  S.unaffected.map intact ++ (List.finRange 6).flatMap (fun k => (S.turns k).flatMap both)

private noncomputable def mass {k} (z : List (Through E v term k)) (tag : T → Label) : Mix := fun p =>
  (z.map (fun a => if (tag a.src,tag a.dst) = p then a.weight else 0)).sum

noncomputable def Stock.colored (S : Stock E v term) (tag : T → Label) : ColoredStock :=
  ⟨mass (S.turns 0) tag,mass (S.turns 1) tag,mass (S.turns 2) tag,
   mass (S.turns 3) tag,mass (S.turns 4) tag,mass (S.turns 5) tag⟩

private theorem pos_mass {k} (z : List (Through E v term k)) (tag : T → Label) p : 0 ≤ mass z tag p := by
  induction z with
  | nil => simp [mass]
  | cons a z ih =>
    change 0 ≤ (if _ then _ else _) + mass z tag p
    exact add_nonneg (by split <;> first | exact a.nonneg | exact le_rfl) ih

private theorem weight_mass {k} (z : List (Through E v term k)) (tag : T → Label) (K : Label × Label → ℝ) :
    weighted (mass z tag) K = (z.map (fun a => a.weight*K (tag a.src,tag a.dst))).sum := by
  classical
  induction z with
  | nil => simp [mass,weighted]
  | cons a z ih =>
    unfold weighted
    simp only [mass, List.map_cons,List.sum_cons,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true] using
      congrArg (a.weight*K (tag a.src,tag a.dst) + ·) ih

private noncomputable def throughReward (z : ColoredStock) : ℝ :=
  let w := fun p : Label × Label => d p.1 p.2
  weighted z.a w + weighted z.A w + weighted z.b w + weighted z.B w + weighted z.c w + weighted z.C w

private noncomputable def armBill (f : Labels) (z : ColoredStock) : ℝ :=
  weighted z.a (arms f 0 1) + weighted z.A (arms f 2 3) + weighted z.b (arms f 0 2) +
  weighted z.B (arms f 1 3) + weighted z.c (arms f 0 3) + weighted z.C (arms f 1 2)

private noncomputable def bypassBill (S : Stock E v term) (tag : T → Label) :=
  (S.unaffected.map (fun a => a.weight * d (tag a.src) (tag a.dst))).sum

/-- At the scale of Hirai’s Γ objective (4 for a strong pair, 2 for a
cross-color pair), including all paths that bypass the star. -/
noncomputable def Stock.reward (S : Stock E v term) (tag : T → Label) :=
  throughReward (S.colored tag) + bypassBill S tag

private theorem accounts (f g h : Labels) (z : ColoredStock) :
    exteriorDeficit f g h z =
      3*throughReward z - (armBill f z + armBill g z + armBill h z) := by
  have piece (x : Mix) (i j : Fin 4) :
      weighted x (deficit f g h i j) =
        3*weighted x (fun p => d p.1 p.2) -
        (weighted x (arms f i j)+weighted x (arms g i j)+weighted x (arms h i j)) := by
    simp only [weighted,deficit,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
    have move (p : Label × Label) : x p * (3*d p.1 p.2) = 3*(x p*d p.1 p.2) := by ring
    simp_rw [move]
    ring
  simp only [exteriorDeficit,throughReward,armBill,piece]
  ring

private theorem bills (S : Stock E v term) (tag : T → Label) (f : V → Label) (pins : ∀ t, f (term t) = tag t) :
    ((S.exterior.map (fun r => r.ticket f)).map Ticket.bill).sum =
    armBill (fun i => f (v i)) (S.colored tag) + bypassBill S tag := by
  let B := fun r : Routed E => (r.ticket f).bill
  have whole (a : Bypass E term) : B (intact a) = a.weight * d (tag a.src) (tag a.dst) := by
    simp [B,Ticket.bill,Routed.ticket,intact,d,pins]
  have turn {k} (a : Through E v term k) :
      ((both a).map B).sum =
        a.weight * arms (fun i => f (v i)) (left k) (right k) (tag a.src,tag a.dst) := by
    simp [B,both,Ticket.bill,Routed.ticket,arms,d,pins,mul_add]
  have block {k} (l : List (Through E v term k)) :
      ((l.flatMap both).map B).sum = weighted (mass l tag) (arms (fun i => f (v i)) (left k) (right k)) := by
    rw [weight_mass]
    induction l with
    | nil => simp
    | cons a l ih => simp [List.map_append,turn,ih]
  have six : List.finRange 6 = [0,1,2,3,4,5] := by decide
  rw [List.map_map]
  change ((S.exterior.map B).sum) = _
  simp only [Stock.exterior,List.map_append,List.sum_append,List.map_map,Function.comp_def,whole,
    six,List.flatMap_cons,List.flatMap_nil,List.map_nil,List.sum_nil,block]
  dsimp only [armBill,Stock.colored,bypassBill]
  simp only [show left 0 = 0 from rfl,
    show left 1 = 2 from rfl,
    show left 2 = 0 from rfl,
    show left 3 = 1 from rfl,
    show left 4 = 0 from rfl,
    show left 5 = 1 from rfl,
    show right 0 = 1 from rfl,
    show right 1 = 3 from rfl,
    show right 2 = 2 from rfl,
    show right 3 = 3 from rfl,
    show right 4 = 3 from rfl,
    show right 5 = 2 from rfl]
  ring

/-- On a single physical inventory, any three naturally pinned potentials
for the split graphs lose at most twice the arm capacity in normalized
reward. The exterior hypothesis is solely a per-edge capacity check on actual
walks, shared by all three potentials. -/
theorem three_split_loss (S : Stock E v term) (tag : T → Label) (f g h : V → Label)
    (pf : ∀ t, f (term t) = tag t) (pg : ∀ t, g (term t) = tag t) (ph : ∀ t, h (term t) = tag t)
    (cap : ∀ i, Routed.load S.exterior i ≤ (E[i].capacity : ℝ)) (u : ℝ)
    (ports : Fits (totals (S.colored tag)) u) :
    3*S.reward tag -
      ((cost f E : ℝ)+(cost g E : ℝ)+(cost h E : ℝ) +
       u*(limit (fun i => f (v i)) (fun i => g (v i)) (fun i => h (v i))-8)) ≤ 8*u := by
  have pos : Positive (S.colored tag) := fun p =>
    ⟨pos_mass _ _ _,pos_mass _ _ _,pos_mass _ _ _,pos_mass _ _ _,pos_mass _ _ _,pos_mass _ _ _⟩
  have bound := colored_bound (fun i => f (v i)) (fun i => g (v i)) (fun i => h (v i))
    (S.colored tag) u pos ports
  rw [accounts] at bound
  have pay (k : V → Label) (pk : ∀ t, k (term t) = tag t) :=
    (bills S tag k pk).symm.le.trans (routed_bill_le_cost S.exterior k cap)
  unfold Stock.reward
  linarith only [bound,pay f pf,pay g pg,pay h ph]

end Multiflow.SplitLoss.Physical
