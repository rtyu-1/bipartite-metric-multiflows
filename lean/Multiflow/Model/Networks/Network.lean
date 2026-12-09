import Std

/-! Finite undirected supply multigraphs with the six commodities of two triangles. -/
namespace Multiflow

inductive Pair where
  | p01 | p02 | p12
  deriving DecidableEq, Repr

def Pair.left : Pair → Fin 3
  | .p01 | .p02 => 0
  | .p12 => 1

def Pair.right : Pair → Fin 3
  | .p01 => 1
  | .p02 | .p12 => 2

structure Commodity where
  side : Bool
  pair : Pair
  deriving DecidableEq, Repr

def Commodity.all : List Commodity :=
  [⟨false, .p01⟩, ⟨false, .p02⟩, ⟨false, .p12⟩,
   ⟨true, .p01⟩, ⟨true, .p02⟩, ⟨true, .p12⟩]

/-- Supply edges have their own identities, including parallel edges and loops. -/
structure Instance where
  nV : Nat
  nE : Nat
  edge : Fin nE → Fin nV × Fin nV
  capacity : Fin nE → Nat
  terminal : Bool → Fin 3 → Fin nV
  terminal_injective : ∀ {s i t j}, terminal s i = terminal t j → s = t ∧ i = j
  demand : Commodity → Nat

def Instance.source (G : Instance) (k : Commodity) := G.terminal k.side k.pair.left
def Instance.target (G : Instance) (k : Commodity) := G.terminal k.side k.pair.right

/-- Count both incidences of a loop, as required for the Euler condition. -/
def Instance.supplyDegree (G : Instance) (v : Fin G.nV) : Nat :=
  ((List.finRange G.nE).map fun e =>
    (if (G.edge e).1 = v then G.capacity e else 0) +
    (if (G.edge e).2 = v then G.capacity e else 0)).sum

def Instance.demandDegree (G : Instance) (v : Fin G.nV) : Nat :=
  (Commodity.all.map fun k =>
    (if G.source k = v then G.demand k else 0) +
    (if G.target k = v then G.demand k else 0)).sum

def Instance.JointEuler (G : Instance) : Prop :=
  ∀ v, (G.supplyDegree v + G.demandDegree v) % 2 = 0

def Instance.Joins (G : Instance) (e : Fin G.nE) (u v : Fin G.nV) : Prop :=
  G.edge e = (u,v) ∨ G.edge e = (v,u)

/-- Each step records the edge identity and the vertex reached. -/
def Instance.WalksTo (G : Instance) (u : Fin G.nV)
    (steps : List (Fin G.nE × Fin G.nV)) (v : Fin G.nV) : Prop :=
  match steps with
  | [] => u = v
  | (e,w) :: rest => G.Joins e u w ∧ G.WalksTo w rest v

/-- Orient a simple undirected path from the lower indexed terminal to the higher. -/
structure Route (G : Instance) where
  commodity : Commodity
  steps : List (Fin G.nE × Fin G.nV)
  walksTo : G.WalksTo (G.source commodity) steps (G.target commodity)
  simple : (G.source commodity :: steps.map Prod.snd).Nodup

def Route.uses {G : Instance} (p : Route G) (e : Fin G.nE) : Bool :=
  (p.steps.map Prod.fst).contains e

abbrev Stock (G : Instance) (W : Type) := List (Route G × W)

namespace Stock
variable {G : Instance} {W : Type} [Zero W] [Add W]

def weightWhere (F : Stock G W) (keep : Route G → Bool) : W :=
  match F with
  | [] => 0
  | (p,w) :: rest => (if keep p then w else 0) + weightWhere rest keep

def amount (F : Stock G W) (k : Commodity) : W :=
  weightWhere F fun p => decide (p.commodity = k)

def load (F : Stock G W) (e : Fin G.nE) : W :=
  weightWhere F fun p => p.uses e

end Stock

abbrev NatStock (G : Instance) := Stock G Nat

namespace NatStock
variable {G : Instance}
abbrev amount (F : NatStock G) (k : Commodity) := Stock.amount F k
abbrev load (F : NatStock G) (e : Fin G.nE) := Stock.load F e

@[simp] theorem weightWhere_append (F H : NatStock G) (keep : Route G → Bool) :
    Stock.weightWhere (F ++ H) keep = Stock.weightWhere F keep + Stock.weightWhere H keep := by
  induction F with
  | nil => simp [Stock.weightWhere]
  | cons entry rest ih =>
    rcases entry with ⟨p,w⟩
    simp only [List.cons_append, Stock.weightWhere, ih, Nat.add_assoc]

@[simp] theorem amount_nil (k : Commodity) : amount ([] : NatStock G) k = 0 := rfl
@[simp] theorem load_nil (e : Fin G.nE) : load ([] : NatStock G) e = 0 := rfl
@[simp] theorem amount_append (F H : NatStock G) (k : Commodity) :
    amount (F ++ H) k = amount F k + amount H k := weightWhere_append F H _
@[simp] theorem load_append (F H : NatStock G) (e : Fin G.nE) :
    load (F ++ H) e = load F e + load H e := weightWhere_append F H _
end NatStock

/-- A witness stores twice each path weight as a natural number. -/
def Instance.HalfIntegrallyFeasible (G : Instance) : Prop :=
  ∃ F : NatStock G, (∀ k, F.amount k = 2 * G.demand k) ∧
    ∀ e, F.load e ≤ 2 * G.capacity e

end Multiflow
