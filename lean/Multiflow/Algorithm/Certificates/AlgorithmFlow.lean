import Multiflow.Algorithm.Certificates.AlgorithmFlowPeel
import Multiflow.Algorithm.Certificates.AlgorithmCompression
import Mathlib.Data.Fintype.Prod

/-! Sparse path output of the six-commodity directed-arc LP on the original
multigraph. Rational LP coordinates have one positive common denominator. -/
namespace Multiflow.AlgorithmFlow
open ThreeTerminal ThreeTerminal.Paths
variable (G : Instance)

abbrev Arc (G : Instance) := Fin G.nE × Bool
def tail (a : Arc G) : Fin G.nV := if a.2 then (G.edge a.1).2 else (G.edge a.1).1
def head (a : Arc G) : Fin G.nV := if a.2 then (G.edge a.1).1 else (G.edge a.1).2

structure ArcPoint (G : Instance) where
  denominator : Nat
  positive : 0 < denominator
  numerator : Commodity → Arc G → Nat
  balance : ∀ k v, divergence (tail G) (head G) (fun a => (numerator k a : ℤ)) v =
    netValue (G.source k) (G.target k) (denominator * G.demand k) v
  capacity : ∀ e, (Commodity.all.map fun k =>
    numerator k (e,false) + numerator k (e,true)).sum ≤ denominator * G.capacity e

def arcs := (List.finRange G.nE).flatMap fun e => [(e,false),(e,true)]
theorem all_arcs (a : Arc G) : a ∈ arcs G := by
  rcases a with ⟨e,b⟩
  apply List.mem_flatMap.mpr
  refine ⟨e,List.mem_finRange _,?_⟩
  cases b <;> simp

theorem walks {c : Arc G → Nat} {u v es} (w : Walk (tail G) (head G) c u v es) :
    G.WalksTo u (es.map fun a => (a.1,head G a)) v := by
  induction w with
  | nil => rfl
  | cons e _ _ ih =>
    refine ⟨?_,ih⟩
    rcases e with ⟨i,b⟩
    cases b <;> simp [tail,head,Instance.Joins]

private def rows (k : Commodity) (c : Arc G → Nat) (xs : List (List (Arc G) × Nat))
    (valid : ∀ pw ∈ xs, Walk (tail G) (head G) c (G.source k) (G.target k) pw.1 ∧
      (G.source k :: pw.1.map (head G)).Nodup ∧ 0 < pw.2) : NatStock G :=
  xs.pmap (fun pw hp => (⟨k,pw.1.map fun a => (a.1,head G a),walks G hp.1,
    by simpa [List.map_map,Function.comp_def] using hp.2.1⟩, pw.2)) valid

private theorem rows_amount (k j : Commodity) (c) (xs) (valid) :
    (rows G k c xs valid).amount j = if k = j then (xs.map Prod.snd).sum else 0 := by
  induction xs with
  | nil => simp [rows,NatStock.amount,Stock.amount,Stock.weightWhere]
  | cons x xs ih =>
    have h := ih (fun pw hp => valid pw (List.mem_cons_of_mem _ hp))
    unfold NatStock.amount Stock.amount rows at h ⊢
    by_cases eq : k = j <;> simp_all [Stock.weightWhere]

private theorem rows_load (k : Commodity) (c) (xs) (valid) (e) :
    (rows G k c xs valid).load e ≤ used xs (e,false) + used xs (e,true) := by
  induction xs with
  | nil => simp [rows,NatStock.load,Stock.load,Stock.weightWhere,used]
  | cons x xs ih =>
    have h := ih (fun pw hp => valid pw (List.mem_cons_of_mem _ hp))
    rcases x with ⟨p,w⟩
    unfold NatStock.load Stock.load rows at h ⊢
    simp only [List.pmap_cons,Stock.weightWhere,used,List.map_cons,List.sum_cons]
    unfold used at h
    simp only [Route.uses,List.map_map,Function.comp_def]
    have add : (if (p.map Prod.fst).contains e then w else 0) ≤
        (if (e,false) ∈ p then w else 0) + (if (e,true) ∈ p then w else 0) := by
      split
      · rename_i hm
        obtain ⟨⟨i,b⟩,hi,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
        change i = e at eq
        subst i
        cases b <;> simp [hi]
      · omega
    exact (Nat.add_le_add add h).trans (by omega)

private theorem rows_len (k : Commodity) (c) (xs) (valid) :
    (rows G k c xs valid).length = xs.length := by simp [rows]

theorem ne_ends (k : Commodity) : G.source k ≠ G.target k := by
  intro h
  have he := (G.terminal_injective h).2
  rcases k with ⟨b,j⟩
  cases j <;> simp [Pair.left,Pair.right] at he

def pieces (P : ArcPoint G) (k : Commodity) :=
  peel (tail G) (head G) (arcs G) (all_arcs G) (G.source k) (G.target k)
    (ne_ends G k) (P.numerator k) (P.denominator * G.demand k) (P.balance k)

def one (P : ArcPoint G) (k : Commodity) : NatStock G :=
  rows G k (P.numerator k) (pieces G P k).paths (pieces G P k).valid

theorem one_weights (P : ArcPoint G) (k : Commodity) :
    (one G P k).map Prod.snd = (pieces G P k).paths.map Prod.snd := by
  unfold one rows
  simp only [List.map_pmap]
  exact List.pmap_eq_map _

theorem one_amount (P : ArcPoint G) (k j : Commodity) :
    (one G P k).amount j = if k=j then P.denominator * G.demand k else 0 := by
  unfold one
  rw [rows_amount, (pieces G P k).amount]

theorem one_load (P : ArcPoint G) (k : Commodity) (e) :
    (one G P k).load e ≤ P.numerator k (e,false) + P.numerator k (e,true) :=
  (rows_load G k _ _ _ e).trans (Nat.add_le_add ((pieces G P k).load _) ((pieces G P k).load _))

theorem one_length (P : ArcPoint G) (k : Commodity) :
    (one G P k).length ≤ 2*G.nE := by
  rw [one,rows_len]
  exact (pieces G P k).records.trans (by
    simpa [Arc,Nat.mul_comm] using Finset.card_le_univ (active (P.numerator k)))

def scaled (P : ArcPoint G) : NatStock G := Commodity.all.flatMap (one G P)

theorem all_amount (P : ArcPoint G) (j : Commodity) :
    (scaled G P).amount j = P.denominator * G.demand j := by
  unfold scaled Commodity.all
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,NatStock.amount_append,one_amount]
  rcases j with ⟨b,j⟩
  cases b <;> cases j <;> simp

theorem all_load (P : ArcPoint G) (e) : (scaled G P).load e ≤ P.denominator * G.capacity e := by
  refine le_trans ?_ (P.capacity e)
  suffices ∀ ks : List Commodity, Stock.load (ks.flatMap (one G P)) e ≤
      (ks.map fun k => P.numerator k (e,false) + P.numerator k (e,true)).sum from this Commodity.all
  intro ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simpa [NatStock.load_append] using Nat.add_le_add (one_load G P k e) ih

def stock (P : ArcPoint G) : Stock G ℚ :=
  (scaled G P).map fun pw => (pw.1,(pw.2 : ℚ) / P.denominator)

theorem feasible (P : ArcPoint G) : AlgorithmCompression.Feasible (stock G P) := by
  have dp : (0:ℚ) < P.denominator := by exact_mod_cast P.positive
  have weight (keep : Route G → Bool) :
      Stock.weightWhere (stock G P) keep = ((Stock.weightWhere (scaled G P) keep : Nat) : ℚ) / P.denominator :=
    Stock.weightWhere_map (scaled G P) id (fun z : Nat => (z : ℚ) / P.denominator)
      (by simp) (by intro a b; simp [add_div]) keep
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨⟨p,n⟩,_,rfl⟩ := List.mem_map.mp hx
    exact div_nonneg (Nat.cast_nonneg _) dp.le
  · intro k
    rw [Stock.amount,weight]
    change (((scaled G P).amount k : Nat) : ℚ) / _ = _
    rw [all_amount,Nat.cast_mul]
    field_simp
  · intro e
    rw [Stock.load,weight]
    apply (div_le_iff₀ dp).mpr
    have h := all_load G P e
    change (((scaled G P).load e : Nat) : ℚ) ≤ _
    rw [mul_comm]
    exact_mod_cast h

theorem stock_length (P : ArcPoint G) : (stock G P).length ≤ 12*G.nE := by
  simp only [stock,List.length_map,scaled,Commodity.all,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil]
  have h := one_length G P
  have h1 := h ⟨false,.p01⟩
  have h2 := h ⟨false,.p02⟩
  have h3 := h ⟨false,.p12⟩
  have h4 := h ⟨true,.p01⟩
  have h5 := h ⟨true,.p02⟩
  have h6 := h ⟨true,.p12⟩
  omega

end Multiflow.AlgorithmFlow
