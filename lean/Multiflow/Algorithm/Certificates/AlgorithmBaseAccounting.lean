import Multiflow.Algorithm.Certificates.AlgorithmBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Multiflow.AlgorithmBase
open Gamma
variable {G : Instance}

def endsAt (k : Commodity) (b : Bool) (i : Fin 3) : Bool :=
  ((k.side,k.pair.left)==(b,i)) || ((k.side,k.pair.right)==(b,i))

theorem degree_cons {W : Type} [AddCommMonoid W] (q : Commodity → W) (k : Commodity)
    (w : W) (b : Bool) (i : Fin 3) :
    quotaDegree (fun j => (if k=j then w else 0)+q j) b i =
      (if endsAt k b i then w else 0)+quotaDegree q b i := by
  obtain ⟨c,p⟩ := k
  cases c <;> cases p <;> cases b <;> fin_cases i <;>
    simp [quotaDegree,endsAt,Pair.left,Pair.right,add_left_comm,add_assoc,add_comm]

theorem query_euler (G : Instance) (m : Commodity) (he : G.JointEuler) : (query G m).innerEuler := by
  intro v
  have eq : sixTotal (fun b i => if G.terminal b i=v then quotaDegree G.demand b i else 0)=G.demandDegree v := by
    simp only [sixTotal,quotaDegree,Instance.demandDegree,Commodity.all,Instance.source,Instance.target,
      Pair.left,Pair.right,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Fin.isValue,Fin.zero_eta,ite_true,ite_false,reduceCtorEq,add_zero]
    split_ifs <;> omega
  exact eq ▸ he v

def promote {W : Type} (F : Stock G W) : List (FreeRoute G × W) :=
  F.map (fun x => (.same x.1,x.2))

theorem promote_edges {W : Type} [AddMonoid W] (F : Stock G W) (e) :
    tally (fun r : FreeRoute G => r.uses e) (promote F)=Stock.load F e := by
  induction F with
  | nil => rfl
  | cons x F ih =>
    change (if x.1.uses e then x.2 else 0)+_ = (if x.1.uses e then x.2 else 0)+_
    exact congrArg (_+·) ih

theorem stock_amount_cons {W : Type} [AddMonoid W] (r : Route G) (w : W) (F : Stock G W) :
    Stock.amount ((r,w)::F) = fun j => (if r.commodity=j then w else 0)+Stock.amount F j := by
  funext j
  simp [Stock.amount,Stock.weightWhere]

theorem promote_spokes {W : Type} [AddCommMonoid W] (F : Stock G W) (b) (i) :
    tally (fun r => hits r b i) (promote F)=quotaDegree (Stock.amount F) b i := by
  induction F with
  | nil => simp [promote,tally,quotaDegree,Stock.amount,Stock.weightWhere]
  | cons x F ih =>
    obtain ⟨p,w⟩ := x
    rw [stock_amount_cons,degree_cons]
    exact congrArg (_+·) ih

theorem recovered_load (F : List (FreeRoute G × Nat)) (e) :
    (recover F).load e≤tally (fun r : FreeRoute G => r.uses e) F := by
  induction F with
  | nil => exact le_rfl
  | cons x F ih =>
    obtain ⟨r,w⟩ := x
    cases r with
    | same p => exact Nat.add_le_add_left ih _
    | cross p => exact ih.trans (Nat.le_add_left _ _)

def crossMass : List (FreeRoute G × Nat) → Nat
  | [] => 0
  | (.same _,_)::F => crossMass F
  | (.cross _,w)::F => w+crossMass F

theorem recover_spoke (F : List (FreeRoute G × Nat)) (zero : crossMass F=0) (b) (i) :
    quotaDegree (recover F).amount b i=tally (fun r => hits r b i) F := by
  induction F with
  | nil => simp [recover,tally,quotaDegree]
  | cons x F ih =>
    obtain ⟨r,w⟩ := x
    cases r with
    | same p =>
      change quotaDegree (Stock.amount ((p,w)::recover F)) b i =
        (if endsAt p.commodity b i then w else 0)+tally (fun r => hits r b i) F
      rw [stock_amount_cons,degree_cons]
      exact congrArg ((if endsAt p.commodity b i then w else 0)+·) (ih zero)
    | cross p =>
      change w+crossMass F=0 at zero
      obtain ⟨wz,cz⟩ := Nat.add_eq_zero.mp zero
      simp [tally,recover,wz,ih cz]

theorem degree_injective {p q : Commodity → Nat}
    (eq : ∀ b i,quotaDegree p b i=quotaDegree q b i) (k : Commodity) : p k=q k := by
  obtain ⟨b,k⟩ := k
  have a := eq b 0
  have c := eq b 1
  have d := eq b 2
  simp [quotaDegree] at a c d
  cases k <;> omega

theorem six_eq {p q : Bool → Fin 3 → Nat} (leq : ∀ b i,p b i≤q b i)
    (total : sixTotal q≤sixTotal p) (b : Bool) (i : Fin 3) : p b i=q b i := by
  have a := leq false 0;have c := leq false 1;have d := leq false 2
  have e := leq true 0;have f := leq true 1;have g := leq true 2
  unfold sixTotal at total
  have ix : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  rcases ix with rfl|rfl|rfl <;> cases b <;> omega

end Multiflow.AlgorithmBase
