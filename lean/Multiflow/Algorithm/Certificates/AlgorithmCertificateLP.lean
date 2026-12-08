import Multiflow.Algorithm.Certificates.AlgorithmCertificate

/-! Sparse directed fractional-feasibility LP for an undirected six-commodity instance.
Every variable is nonnegative. A column has two signed balance contributions and one
shared-capacity contribution. A loop's two contributions at its vertex cancel. -/
namespace Multiflow.AlgorithmCertificate.LP

abbrev Arc (G : Instance) := Commodity × (Fin G.nE × Bool)

inductive Row (G : Instance) where
  | balance (k : Commodity) (v : Fin G.nV)
  | capacity (e : Fin G.nE)
  deriving DecidableEq, Repr

inductive Sense where | eq | le
  deriving DecidableEq, Repr

def tail (G : Instance) (a : Arc G) := if a.2.2 then (G.edge a.2.1).2 else (G.edge a.2.1).1
def head (G : Instance) (a : Arc G) := if a.2.2 then (G.edge a.2.1).1 else (G.edge a.2.1).2

def rows (G : Instance) : List (Row G) :=
  (Commodity.all.flatMap fun k => (List.finRange G.nV).map (Row.balance k)) ++
    (List.finRange G.nE).map Row.capacity

def columns (G : Instance) : List (Arc G) :=
  (List.finRange G.nE).flatMap fun e => Commodity.all.flatMap fun k => [(k,e,false),(k,e,true)]

def Row.sense {G : Instance} : Row G → Sense
  | .balance .. => .eq
  | .capacity _ => .le

def Row.rhs {G : Instance} : Row G → Int
  | .balance k v => (if G.source k = v then (G.demand k : ℤ) else 0) -
      (if G.target k = v then (G.demand k : ℤ) else 0)
  | .capacity e => G.capacity e

def entries (G : Instance) (a : Arc G) : List (Row G × Int) :=
  [(.balance a.1 (tail G a),1),(.balance a.1 (head G a),-1),(.capacity a.2.1,1)]

def coefficient {G : Instance} (r : Row G) (a : Arc G) : Int :=
  ((entries G a).map fun row => if row.1 = r then row.2 else 0).sum

def sparseLP (G : Instance) :=
  ((rows G).map (fun r => (r,r.sense,r.rhs)), (columns G).map (fun a => (a,entries G a)))

@[simp] theorem rows_length (G : Instance) : (rows G).length = 6*G.nV + G.nE := by
  simp [rows,Commodity.all]; omega

@[simp] theorem columns_length (G : Instance) : (columns G).length = 12*G.nE := by
  simp [columns,List.length_flatMap,Commodity.all,Nat.mul_comm]

@[simp] theorem entries_length {G : Instance} (a : Arc G) : (entries G a).length = 3 := rfl

theorem capacity_coefficient {G : Instance} (e : Fin G.nE) (a : Arc G) :
    coefficient (.capacity e) a = if a.2.1 = e then 1 else 0 := by simp [coefficient,entries]

theorem balance_coefficient {G : Instance} (k : Commodity) (v : Fin G.nV) (a : Arc G) :
    coefficient (.balance k v) a = if a.1=k then
      (if tail G a=v then 1 else 0) - (if head G a=v then 1 else 0) else 0 := by
  simp [coefficient,entries]
  split_ifs <;> simp_all

theorem verified_arc_price {G : Instance} {d : Dual G} (h : checkDual G d = true) (a : Arc G) :
    d.potential a.1 (head G a) - d.potential a.1 (tail G a) ≤ d.length a.2.1 := by
  have bound := (checkDual_iff.mp h).2.1 a.1 a.2.1
  cases hdir : a.2.2 with
  | false => simpa [head,tail,hdir] using bound.1
  | true => simpa [head,tail,hdir] using bound.2

end Multiflow.AlgorithmCertificate.LP
