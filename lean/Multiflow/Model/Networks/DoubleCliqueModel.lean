import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Free maximum multiflows for the terminal distance of a complete bipartite
graph. Capacities are separate from the topology, so rescaling a stock never
changes any of its physical paths. -/

namespace Multiflow.DoubleClique

abbrev Terminal (n m : ℕ) := Sum (Fin n) (Fin m)

def dist {n m : ℕ} : Terminal n m → Terminal n m → ℕ
  | .inl i, .inl j => if i = j then 0 else 2
  | .inr i, .inr j => if i = j then 0 else 2
  | .inl _, .inr _ | .inr _, .inl _ => 1

/-- Parallel edges and loops retain separate physical edge identifiers. -/
structure Network (n m : ℕ) where
  nV : ℕ
  nE : ℕ
  edge : Fin nE → Fin nV × Fin nV
  terminal : Terminal n m → Fin nV
  terminal_injective : Function.Injective terminal

variable {n m : ℕ}

def Network.Joins (G : Network n m) (e : Fin G.nE) (u v : Fin G.nV) : Prop :=
  G.edge e = (u,v) ∨ G.edge e = (v,u)

def Network.WalksTo (G : Network n m) (u : Fin G.nV)
    (steps : List (Fin G.nE × Fin G.nV)) (v : Fin G.nV) : Prop :=
  match steps with
  | [] => u = v
  | (e,w) :: rest => G.Joins e u w ∧ G.WalksTo w rest v

/-- A simple path between distinct true terminals, with no interior terminal.
Either orientation is allowed. -/
structure Route (G : Network n m) where
  src : Terminal n m
  dst : Terminal n m
  distinct : src ≠ dst
  steps : List (Fin G.nE × Fin G.nV)
  walksTo : G.WalksTo (G.terminal src) steps (G.terminal dst)
  simple : (G.terminal src :: steps.map Prod.snd).Nodup
  interior : ∀ v ∈ (steps.map Prod.snd).dropLast, ∀ t, v ≠ G.terminal t

abbrev Stock (G : Network n m) := List (Route G × ℝ)

variable {G : Network n m}

def Route.uses (p : Route G) (e : Fin G.nE) : Bool :=
  (p.steps.map Prod.fst).contains e

noncomputable def load (F : Stock G) (e : Fin G.nE) : ℝ :=
  (F.map fun a => if a.1.uses e then a.2 else 0).sum

noncomputable def value (F : Stock G) : ℝ :=
  (F.map fun a => (dist a.1.src a.1.dst : ℝ) * a.2).sum

def Feasible (G : Network n m) (c : Fin G.nE → ℕ) (F : Stock G) : Prop :=
  (∀ a ∈ F, 0 ≤ a.2) ∧ ∀ e, load F e ≤ (c e : ℝ)

def Optimal (G : Network n m) (c : Fin G.nE → ℕ) (F : Stock G) : Prop :=
  Feasible G c F ∧ ∀ H : Stock G, Feasible G c H → value H ≤ value F

def OnGrid (k : ℕ) (F : Stock G) : Prop :=
  ∀ a ∈ F, ∃ z : ℕ, (k : ℝ) * a.2 = (z : ℝ)

def GridOpt (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) : Prop :=
  ∃ F : Stock G, Optimal G c F ∧ OnGrid k F

def degree (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) : ℕ :=
  ∑ e, ((if (G.edge e).1 = v then c e else 0) +
        (if (G.edge e).2 = v then c e else 0))

def InnerEuler (G : Network n m) (c : Fin G.nE → ℕ) : Prop :=
  ∀ v, (∀ t, v ≠ G.terminal t) → Even (degree G c v)

def EulerBound (n m k : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), InnerEuler G c → GridOpt G c k

def GeneralBound (n m k : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), GridOpt G c k

end Multiflow.DoubleClique
