import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse
import Multiflow.Algorithm.Certificates.AlgorithmPriceValues
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Positivity

/-! The compact length LP for the fixed fifteen terminal pairs. Each
physical length and each pair potential occupies a distinct dense coordinate. -/
namespace Multiflow.AlgorithmArithmeticSparse
open AlgorithmPrice

def pairTable : Vector (Fin 6 × Fin 6) 15 := #v[(0,1),(0,2),(0,3),(0,4),(0,5),
    (1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

theorem pairTable_valid : (∀ k : Fin 15,(pairTable[k.val]).1 < (pairTable[k.val]).2) ∧
    ∀ a b : Fin 6,a < b → ∃! k : Fin 15,pairTable[k.val]=(a,b) := by unfold ExistsUnique; decide

def dimension (G : Instance) := G.nE+15*G.nV

def coords (G : Instance) : (Fin G.nE ⊕ (Fin 15 × Fin G.nV)) ≃ Fin (dimension G) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def lenVar (G : Instance) (e : Fin G.nE) := coords G (.inl e)
def potVar (G : Instance) (k : Fin 15) (v : Fin G.nV) := coords G (.inr (k,v))

def source (G : Instance) (k : Fin 15) := terminal G (pairTable[k.val]).1
def target (G : Instance) (k : Fin 15) := terminal G (pairTable[k.val]).2
def metric (k : Fin 15) := Gamma.dist (arm (pairTable[k.val]).1) (arm (pairTable[k.val]).2)

structure Constraint (d : Nat) where
  terms : Terms d
  rhs : ℚ
  deriving Repr

/-- Each constraint has orientation aᵢ x ≥ bᵢ. -/
def separate (G : Instance) (k : Fin 15) : Constraint (dimension G) :=
  ⟨[(potVar G k (source G k),true),(potVar G k (target G k),false)],metric k⟩

def lip (G : Instance) (k : Fin 15) (e : Fin G.nE) (reverse : Bool) : Constraint (dimension G) :=
  let (u,v) := G.edge e
  ⟨[(lenVar G e,true),(potVar G k u,reverse),(potVar G k v,!reverse)],0⟩

def lower (i : Fin d) : Constraint d := ⟨[(i,true)],0⟩
def upper (i : Fin d) : Constraint d := ⟨[(i,false)],-8⟩

def geometry (G : Instance) := (List.finRange 15).flatMap fun k =>
  separate G k :: (List.finRange G.nE).flatMap fun e => [lip G k e false,lip G k e true]

def constraints (G : Instance) : List (Constraint (dimension G)) :=
  geometry G ++ (List.finRange (dimension G)).flatMap fun i=>[lower i,upper i]

def slack (c : Constraint d) (x : Vec d) := rowDot c.terms x-c.rhs

@[simp] theorem separate_slack (G : Instance) (k : Fin 15) (x : Vec (dimension G)) :
    slack (separate G k) x=x[(potVar G k (source G k)).val]-
      x[(potVar G k (target G k)).val]-(metric k:ℚ) := by simp [slack,separate,rowDot,scalar]; ring

@[simp] theorem lip_slack (G : Instance) (k : Fin 15) (e : Fin G.nE) (x : Vec (dimension G)) (rev : Bool) :
    slack (lip G k e rev) x =
    if rev then x[(lenVar G e).val]+x[(potVar G k (G.edge e).1).val]-x[(potVar G k (G.edge e).2).val]
    else x[(lenVar G e).val]-x[(potVar G k (G.edge e).1).val]+x[(potVar G k (G.edge e).2).val] := by
  cases rev <;> simp [slack,lip,rowDot,scalar] <;> ring

@[simp] theorem lower_slack (i : Fin d) (x : Vec d) : slack (lower i) x=x[i.val] := by simp [slack,lower,rowDot,scalar]
@[simp] theorem upper_slack (i : Fin d) (x : Vec d) : slack (upper i) x=8-x[i.val] := by simp [slack,upper,rowDot,scalar];ring

def objective (G : Instance) (c : Fin G.nE → ℚ) (x : Vec (dimension G)) : ℚ :=
  ∑ e : Fin G.nE,c e*x[(lenVar G e).val]

def weighted (x : Vec d) (c : Constraint d) : WeightedRow d := ⟨c.terms,slack c x⟩
def pricingRows (G : Instance) (x : Vec (dimension G)) := (constraints G).map (weighted x)

/-- Generate slacks once. The same table is subsequently reused for every
Hessian product at a fixed barrier iterate. -/
def prepare (x : Vec d) : List (Constraint d) → Work (List (WeightedRow d))
  | [] => ⟨[],0⟩
  | c::cs =>
    (gather x c.terms 0).bind fun t =>
    (minus t c.rhs).bind fun s =>
    let rest := prepare x cs
    ⟨⟨c.terms,s⟩::rest.value, rest.ops⟩

theorem prepare_spec (x : Vec d) (cs : List (Constraint d)) :
    (prepare x cs).value=cs.map (weighted x) ∧
    (prepare x cs).ops=cs.length+(cs.map fun c=>c.terms.length).sum := by
  induction cs with
  | nil => simp [prepare]
  | cons c cs ih =>
    have g := gather_spec x c.terms 0
    simp only [zero_add] at g
    simp [prepare,Work.bind,g.1,g.2,minus,weighted,slack,ih.1,ih.2]; omega

private theorem length_flat {α β : Type} (f : α → List β) (xs : List α) (k : Nat)
    (h : ∀ x,(f x).length=k) : (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

private theorem terms_flat {α : Type} (f : α → List (Constraint d)) (xs : List α) (k : Nat)
    (h : ∀ x,((f x).map fun c=>c.terms.length).sum=k) :
    ((xs.flatMap f).map fun c=>c.terms.length).sum=xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

@[simp] theorem constraints_count (G : Instance) : (constraints G).length=15+30*G.nE+2*dimension G := by
  unfold constraints geometry
  rw [List.length_append,length_flat _ _ (1+G.nE*2),length_flat _ _ 2]
  · simp only [List.length_finRange];omega
  · intro i; rfl
  · intro k
    rw [List.length_cons,length_flat _ _ 2]
    · simp [Nat.add_comm]
    · intro e; rfl

theorem entries_count (G : Instance) :
    ((constraints G).map fun c=>c.terms.length).sum=30+90*G.nE+2*dimension G := by
  unfold constraints geometry
  rw [List.map_append,List.sum_append,terms_flat _ _ (2+G.nE*6),terms_flat _ _ 2]
  · simp only [List.length_finRange];omega
  · intro i; rfl
  · intro k
    simp only [List.map_cons,List.sum_cons]
    rw [terms_flat _ _ 6]
    · simp [separate]
    · intro e;rfl

theorem prepare_pricing_ops (G : Instance) (x : Vec (dimension G)) :
    (prepare x (constraints G)).ops=45+124*G.nE+60*G.nV := by
  rw [(prepare_spec x _).2,constraints_count,entries_count]
  unfold dimension;omega

/-- One actual sparse multiply uses 90+248m+120n field operations and no
input-number comparison. This count includes each signed accumulation,
one square and one division per row. -/
theorem pricing_ops (G : Instance) (x p : Vec (dimension G)) :
    (product (pricingRows G x) p).ops=90+248*G.nE+120*G.nV := by
  rw [product_ops]
  simp only [entries,pricingRows,List.map_map,List.length_map,Function.comp_def,weighted]
  rw [constraints_count,entries_count]
  unfold dimension;omega

end Multiflow.AlgorithmArithmeticSparse
