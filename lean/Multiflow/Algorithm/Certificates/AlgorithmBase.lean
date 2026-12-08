import Multiflow.Model.Duality.GammaInput
import Multiflow.Model.Networks.TriangleStarInput

/-! The five-terminal base oracle of Karzanov–Manoussakis, Theorem 1.2,
in terminal-spoke coordinates. Each terminal path is stored by its two
original spoke identities and its oriented simple path in the old graph.
The six private spokes have five outer endpoints: the two leaves of the
missing demand edge have the same outer endpoint. -/
namespace Multiflow.AlgorithmBase
open Gamma

/-- Six spoke identities; the endpoints of the missing edge both map to
terminal 0. The other terminal on this side is 1; the other side is 2–4. -/
def boundary (m : Commodity) (side : Bool) (i : Fin 3) : Fin 5 :=
  if side=m.side then (if i=m.pair.left ∨ i=m.pair.right then 0 else 1) else Fin.natAdd 2 i

def distance (a b : Fin 5) : Nat :=
  if a=b then 0 else if (a.val<2 ↔ b.val<2) then 2 else 1

def leftSpoke {G : Instance} : FreeRoute G → Bool × Fin 3
  | .same r => (r.commodity.side,r.commodity.pair.left)
  | .cross r => (false,r.a)

def rightSpoke {G : Instance} : FreeRoute G → Bool × Fin 3
  | .same r => (r.commodity.side,r.commodity.pair.right)
  | .cross r => (true,r.b)

def hits {G : Instance} (r : FreeRoute G) (b : Bool) (i : Fin 3) : Bool :=
  (leftSpoke r == (b,i)) || (rightSpoke r == (b,i))

def reward {G : Instance} (m : Commodity) (r : FreeRoute G) : Nat :=
  distance (boundary m (leftSpoke r).1 (leftSpoke r).2)
    (boundary m (rightSpoke r).1 (rightSpoke r).2)

def quotaDegree {W : Type} [Add W] (q : Commodity → W) (b : Bool) (i : Fin 3) : W :=
  if i=0 then q ⟨b,.p01⟩+q ⟨b,.p02⟩ else if i=1 then q ⟨b,.p01⟩+q ⟨b,.p12⟩ else q ⟨b,.p02⟩+q ⟨b,.p12⟩

def sixTotal {W : Type} [Add W] (h : Bool → Fin 3 → W) :=
  h false 0+h false 1+h false 2+h true 0+h true 1+h true 2

def tally {R W : Type} [Zero W] [Add W] (test : R → Bool) : List (R × W) → W
  | [] => 0
  | (r,w)::xs => (if test r then w else 0)+tally test xs

def value {G : Instance} {W : Type} [NatCast W] [Zero W] [Add W] [Mul W]
    (m : Commodity) : List (FreeRoute G × W) → W
  | [] => 0
  | (r,w)::xs => w*(reward m r : W)+value m xs

/-- Interior vertices retain their original identities. A spoke joins its
old terminal to one of the five new boundary vertices. -/
structure Query (G : Instance) where
  missing : Commodity
  spokeCap : Bool → Fin 3 → Nat

def Query.edge {G : Instance} (Q : Query G) : Fin G.nE ⊕ (Bool × Fin 3) →
    (Fin G.nV ⊕ Fin 5) × (Fin G.nV ⊕ Fin 5)
  | .inl e => (.inl (G.edge e).1,.inl (G.edge e).2)
  | .inr (b,i) => (.inl (G.terminal b i),.inr (boundary Q.missing b i))

def Query.capacity {G : Instance} (Q : Query G) : Fin G.nE ⊕ (Bool × Fin 3) → Nat
  | .inl e => G.capacity e
  | .inr (b,i) => Q.spokeCap b i

def Query.innerEuler {G : Instance} (Q : Query G) : Prop :=
  ∀ v, (G.supplyDegree v + sixTotal (fun b i => if G.terminal b i=v then Q.spokeCap b i else 0))%2=0

def Query.fits {G : Instance} {W : Type} [NatCast W] [Zero W] [Add W] [LE W]
    (Q : Query G) (F : List (FreeRoute G × W)) : Prop :=
  (∀ e,tally (fun r : FreeRoute G => r.uses e) F≤(G.capacity e : W)) ∧
  ∀ b i,tally (fun r => hits r b i) F≤(Q.spokeCap b i : W)

/-- Equal boundary endpoints have reward zero. Such rows may be present
with zero weight; all positively weighted paths join distinct boundaries. -/
def Query.terminalPaths {G : Instance} {W : Type} [Zero W] [LT W]
    (Q : Query G) (F : List (FreeRoute G × W)) : Prop :=
  ∀ x∈F,0<x.2 → 0<reward Q.missing x.1

/-- An integer maximum weighted free multiflow routine for an inner-Euler
five-terminal K₂,₃ instance. Its contract contains no prescribed pair
amounts and compares its weighted objective to every feasible real stock. -/
structure Oracle where
  run : (G : Instance) → (Q : Query G) → List (FreeRoute G × Nat)
  feasible : ∀ (G : Instance) (Q : Query G), Q.innerEuler → Q.fits (run G Q) ∧ Q.terminalPaths (run G Q)
  optimal : ∀ (G : Instance) (Q : Query G), Q.innerEuler → ∀ F : FreeStock G,
    (∀ x∈F,0≤x.2) → Q.fits F → Q.terminalPaths F → value Q.missing F ≤ ((value Q.missing (run G Q) : Nat) : ℝ)

def query (G : Instance) (m : Commodity) : Query G := ⟨m,quotaDegree G.demand⟩

/-- Remove the two terminal spokes, retaining the old path and exactly its
input edge IDs. Cross-part rows are discarded. -/
def recover {G : Instance} : List (FreeRoute G × Nat) → NatStock G
  | [] => []
  | (.same r,w)::F => (r,w)::recover F
  | (.cross _,_)::F => recover F

def solve (O : Oracle) (G : Instance) (m : Commodity) : NatStock G :=
  recover (O.run G (query G m))

private theorem metricSame : ∀ (b : Bool) (p : Pair) (c : Bool) (q : Pair),
    distance (boundary ⟨b,p⟩ c q.left) (boundary ⟨b,p⟩ c q.right) =
      if (⟨c,q⟩ : Commodity)=⟨b,p⟩ then 0 else 2 := by
  intro b p c q;cases b <;> cases p <;> cases c <;> cases q <;> decide

@[simp] theorem reward_same {G : Instance} (m : Commodity) (r : Route G) :
    reward m (.same r)=if r.commodity=m then 0 else 2 := metricSame _ _ _ _

@[simp] theorem reward_cross {G : Instance} (m : Commodity) (r : CrossRoute G) :
    reward m (.cross r)=1 := by
  have h : ∀ (b : Bool) (p : Pair) (i j : Fin 3),
      distance (boundary ⟨b,p⟩ false i) (boundary ⟨b,p⟩ true j)=1 := by
    intro b p;cases b <;> cases p <;> decide
  exact h _ _ _ _

theorem hits_count {G : Instance} (r : FreeRoute G) :
    sixTotal (fun b i => if hits r b i then 1 else 0)=2 := by
  cases r with
  | same p =>
    have h : ∀ b (c : Pair), sixTotal (fun d i => if ((b,c.left)==(d,i)) || ((b,c.right)==(d,i)) then 1 else 0)=2 := by
      intro b c;cases b <;> cases c <;> decide
    exact h _ _
  | cross p =>
    have h : ∀ i j : Fin 3, sixTotal (fun b k => if ((false,i)==(b,k)) || ((true,j)==(b,k)) then 1 else 0)=2 := by decide
    exact h _ _
end Multiflow.AlgorithmBase
