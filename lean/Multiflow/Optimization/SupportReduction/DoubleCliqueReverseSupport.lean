import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! Find a path from any positive imbalance to a single selected negative
imbalance in the oriented physical support. A single backwards reached set
and a suffix vector replace the search over ordered terminal pairs. -/
namespace Multiflow.DoubleClique.ReverseSupport

open Multiflow.ThreeTerminal Multiflow.ThreeTerminal.Paths Multiflow.AlgorithmFlow
open LineFlow
open private crossing from Multiflow.Algorithm.Certificates.AlgorithmFlowPath
open private surplus_path div_total from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposition
open Multiflow.AlgorithmArithmeticSparse (Work)
open OptimizedPricing.SparseNewton.Prepared (owners owner_some)
variable {n m : ℕ} {G : Network n m}

private def chooseEdge {a : Type} (p : a → Bool) : List a → Work (Option a)
  | [] => ⟨none,0⟩
  | e::es => if p e then ⟨some e,1⟩ else
      let rest := chooseEdge p es
      ⟨rest.value,1+rest.ops⟩

private theorem choose_spec {a : Type} (p : a → Bool) (xs : List a) :
    (chooseEdge p xs).value = xs.find? p ∧ (chooseEdge p xs).ops ≤ xs.length := by
  induction xs with
  | nil => simp [chooseEdge]
  | cons e es ih => 
    cases h : p e
    · simp [chooseEdge,h,ih.1]; omega
    · simp [chooseEdge,h]

/-- The search can be used with any class of candidate starting vertices.
A negative answer certifies that none can reach the selected vertex. -/
inductive Result {v e : ℕ} (tail head : Fin e → Fin v) (c : Fin e → ℕ)
    (source : Fin v → Bool) (t : Fin v) where
  | found (s : Fin v) (yes : source s = true) (path : Simple tail head c s t)
  | blocked (noPath : ∀ s, source s = true → ¬ ∃ es, Walk tail head c s t es)

private def grow {v e : ℕ} (tail head : Fin e → Fin v) (c : Fin e → ℕ)
    (source : Fin v → Bool) (t : Fin v) (edges : List (Fin e)) (complete : ∀ i, i ∈ edges)
    (S : Finset (Fin v)) (sink : t ∈ S) (miss : ∀ u ∈ S, source u = false)
    (mark : Vector Bool v) (marked : ∀ u : Fin v, mark[u.val]=true ↔ u ∈ S)
    (path : Vector (List (Fin e)) v)
    (tree : ∀ u ∈ S, Walk tail head c u t path[u.val] ∧
      (u :: path[u.val].map head).Nodup ∧ ∀ x ∈ path[u.val].map head, x ∈ S) :
    {w : Work (Result tail head c source t) //
      w.ops ≤ (v-S.card+1)*(3*edges.length+5)} := by
  let test (a : Fin e) := decide (0<c a) && !mark[(tail a).val] && mark[(head a).val]
  have meaning (a : Fin e) : test a = true ↔ 0<c a ∧ tail a ∉ S ∧ head a ∈ S := by
    simp only [test,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
    have mt := marked (tail a)
    have mh := marked (head a)
    cases xt : mark[(tail a).val] <;> cases xh : mark[(head a).val] <;> simp_all
  let read := chooseEdge test edges
  have sc := choose_spec test edges
  have cap : read.ops ≤ edges.length := sc.2
  cases h : read.value with
  | none =>
    have no (a) : ¬ (0<c a ∧ tail a ∉ S ∧ head a ∈ S) := by
      intro hit
      have nil := (List.find?_eq_none.mp (sc.1.symm.trans h)) a (complete a)
      simp [((meaning a).mpr hit)] at nil
    refine ⟨⟨.blocked ?_,3*read.ops⟩,?_⟩
    · intro s yes reached
      obtain ⟨es,walk⟩ := reached
      have outside : s ∉ S := by intro sm; have := miss s sm; simp_all
      obtain ⟨a,b⟩ := crossing S walk outside sink
      exact no a b
    · change 3*read.ops ≤ _
      have one := Nat.mul_le_mul_right (3*edges.length+5) (show 1 ≤ v-S.card+1 by omega)
      omega
  | some a =>
    have good := (meaning a).mp (List.find?_some (sc.1.symm.trans h))
    obtain ⟨positive,out,ins⟩ := good
    let u := tail a
    let b := head a
    let es := a :: path[b.val]
    have old := tree b ins
    have walk : Walk tail head c u t es := .cons a positive old.1
    have nd : (u :: es.map head).Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨?_,old.2.1⟩
      intro inside
      rcases List.mem_cons.mp inside with eq|mem
      · have uu : u ∈ S := eq ▸ ins
        exact out uu
      · exact out (old.2.2 _ mem)
    cases yes : source u with
    | true =>
      refine ⟨⟨.found u yes ⟨es,walk,nd⟩,3*read.ops+3⟩,?_⟩
      change 3*read.ops+3 ≤ _
      have one := Nat.mul_le_mul_right (3*edges.length+5) (show 1 ≤ v-S.card+1 by omega)
      omega
    | false =>
      let T := insert u S
      let next := mark.set u.val true
      let paths := path.set u.val es
      have member (x : Fin v) : next[x.val] = true ↔ x ∈ T := by
        by_cases hx : u=x
        · subst x; simp [next,T]
        · have ne : u.val ≠ x.val := fun h => hx (Fin.ext h)
          simp [next,T,ne,Ne.symm hx,marked]
      have suffixes (x : Fin v) (xin : x ∈ T) :
          Walk tail head c x t paths[x.val] ∧ (x :: paths[x.val].map head).Nodup ∧
          ∀ z ∈ paths[x.val].map head, z ∈ T := by
        by_cases hx : u=x
        · subst x
          simp only [paths,Vector.getElem_set_self]
          refine ⟨walk,nd,?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with eq|below
          · exact Finset.mem_insert_of_mem (eq ▸ ins)
          · exact Finset.mem_insert_of_mem (old.2.2 _ below)
        · have ne : u.val ≠ x.val := fun h => hx (Fin.ext h)
          have ox := tree x ((Finset.mem_insert.mp xin).resolve_left (Ne.symm hx))
          have eqxs : paths[x.val] = path[x.val] := by simp [paths,ne]
          rw [eqxs]
          exact ⟨ox.1,ox.2.1,fun z hz => Finset.mem_insert_of_mem (ox.2.2 z hz)⟩
      have missed (x) (hx : x ∈ T) : source x = false := by
        rcases Finset.mem_insert.mp hx with rfl|h
        · exact yes
        · exact miss x h
      have card : T.card = S.card+1 := Finset.card_insert_of_not_mem out
      have size : T.card ≤ v := (Finset.card_le_univ T).trans_eq (Fintype.card_fin _)
      have eqn : v-S.card+1 = (v-T.card+1)+1 := by omega
      have total : (3*edges.length+5) + (v-T.card+1)*(3*edges.length+5) =
          (v-S.card+1)*(3*edges.length+5) := calc
        _ = (v-T.card+1+1)*(3*edges.length+5) := by ring
        _ = _ := congrArg (fun x => x*(3*edges.length+5)) eqn.symm
      have scan_bound := Nat.add_le_add_right (Nat.mul_le_mul_left 3 cap) 5
      let child := grow tail head c source t edges complete T (Finset.mem_insert_of_mem sink)
        missed next member paths suffixes
      refine ⟨⟨child.val.value,3*read.ops+5+child.val.ops⟩,?_⟩
      have less := child.property
      exact (Nat.add_le_add scan_bound less).trans_eq total
termination_by v-S.card
decreasing_by
  have gain : (insert (tail a) S).card = S.card+1 := Finset.card_insert_of_not_mem out
  change v - (insert (tail a) S).card < v - S.card
  omega

def search {v e : ℕ} (tail head : Fin e → Fin v) (c : Fin e → ℕ)
    (source : Fin v → Bool) (t : Fin v) :
    {w : Work (Result tail head c source t) // w.ops ≤ 2+(v+1)*(3*e+5)} := by
  cases yes : source t with
  | true => exact ⟨⟨.found t yes ⟨[],.nil _,by simp⟩,1⟩,by change 1 ≤ _; omega⟩
  | false =>
    let mark : Vector Bool v := (Vector.replicate v false).set t.val true
    have marked (u : Fin v) : mark[u.val] = true ↔ u ∈ ({t}:Finset _) := by
      by_cases h : t=u
      · subst u; simp [mark]
      · have ne : t.val ≠ u.val := fun x => h (Fin.ext x)
        simp [mark,ne,Ne.symm h]
    let path : Vector (List (Fin e)) v := Vector.replicate v []
    let res := grow tail head c source t (List.finRange e) (fun i => List.mem_finRange i)
      {t} (by simp) (by intro u mem; simpa using (Finset.mem_singleton.mp mem ▸ yes)) mark marked
      path (by intro u mem; obtain rfl := Finset.mem_singleton.mp mem
               simp only [path,Vector.getElem_replicate,List.map_nil,List.nodup_cons,List.not_mem_nil,
                 not_false_eq_true,List.nodup_nil,and_self,List.mem_nil_iff,false_implies,implies_true]
               exact ⟨.nil _,by simp⟩)
    refine ⟨⟨res.val.value,2+res.val.ops⟩,?_⟩
    have work := res.property
    simp only [Finset.card_singleton,List.length_finRange] at work
    have big := Nat.mul_le_mul_right (3*e+5) (show v-1+1 ≤ v+1 by omega)
    change 2+res.val.ops ≤ _
    omega

private def addAt {v : ℕ} (acc : Vector ℤ v) (u : Fin v) (a : ℤ) : Vector ℤ v :=
  acc.set u.val (acc[u.val]+a)

private theorem addAt_get {v : ℕ} (acc : Vector ℤ v) (u w : Fin v) (a : ℤ) :
    (addAt acc u a)[w.val] = acc[w.val]+if u=w then a else 0 := by
  by_cases h : u=w
  · subst w; simp [addAt]
  · have ne : u.val ≠ w.val := fun eq => h (Fin.ext eq)
    simp [addAt,ne,h]

private def balances {v e : ℕ} (tail head : Fin e → Fin v) (c : Fin e → ℕ)
    (xs : List (Fin e)) (acc : Vector ℤ v) : Vector ℤ v :=
  xs.foldl (fun a i => addAt (addAt a (tail i) (c i)) (head i) (-(c i:ℤ))) acc

private theorem balances_get {v e : ℕ} (tail head : Fin e → Fin v) (c : Fin e → ℕ)
    (xs : List (Fin e)) (acc : Vector ℤ v) (u : Fin v) :
    (balances tail head c xs acc)[u.val] = acc[u.val] +
      (xs.map fun i => (if tail i = u then (c i : ℤ) else 0) -
        (if head i = u then (c i : ℤ) else 0)).sum := by
  induction xs generalizing acc with
  | nil => simp [balances]
  | cons i xs ih =>
    change (balances tail head c xs _)[u.val] = _
    rw [ih,addAt_get,addAt_get]
    by_cases hh : head i=u <;> simp [hh] <;> omega

private def net {v e : ℕ} (tail head : Fin e → Fin v) (c : Fin e → ℕ) : Vector ℤ v :=
  balances tail head c (List.finRange e) (Vector.replicate v 0)

private theorem net_get {v e : ℕ} (tail head : Fin e → Fin v) (c : Fin e → ℕ) (u : Fin v) :
    (net tail head c)[u.val] = divergence tail head (fun i => (c i:ℤ)) u := by
  rw [net, balances_get,Vector.getElem_replicate,zero_add]
  unfold divergence
  rw [← List.toFinset_finRange e, List.sum_toFinset _ (List.nodup_finRange e)]

inductive PhysicalResult (G : Network n m) (tail head : E G → V G) (c : E G → ℕ) where
  | found (src dst : Terminal n m) (distinct : src ≠ dst)
      (path : Simple tail head c (G.terminal src) (G.terminal dst))
  | flat (noImbalance : ∀ u, divergence tail head (fun i => (c i:ℤ)) u = 0)

/-- One pass builds the signed imbalances. After selecting one deficit, one
backward search finds a surplus terminal. Each expansion scans the edge
array once, adding a new vertex and retaining the simple suffix for it. -/
def findPath (G : Network n m) (tail head : E G → V G) (c : E G → ℕ)
    (ordinary : ∀ v, (∀ t, v ≠ G.terminal t) → divergence tail head (fun i => (c i:ℤ)) v = 0) :
    { w : Work (PhysicalResult G tail head c) //
      w.ops ≤ 16*(1+G.nE+G.nV)^2 } := by
  let d := net tail head c
  let neg (u : V G) := decide (d[u.val]<0)
  let pos (u : V G) := decide (0<d[u.val])
  let sink := chooseEdge neg (List.finRange G.nV)
  have spec := choose_spec neg (List.finRange G.nV)
  have sc : sink.ops ≤ G.nV := by simpa only [List.length_finRange] using spec.2
  cases pick : sink.value with
  | none =>
    refine ⟨⟨.flat ?_,2*G.nE+G.nV+sink.ops⟩,?_⟩
    · intro u
      have nonneg (x : V G) : 0 ≤ divergence tail head (fun i => (c i:ℤ)) x := by
        have no := List.find?_eq_none.mp (spec.1.symm.trans pick) x (List.mem_finRange _)
        simpa [neg,d,net_get] using no
      have total := div_total tail head c
      have each := Finset.single_le_sum (s:=Finset.univ)
        (f:=divergence tail head (fun i => (c i:ℤ))) (fun x _ => nonneg x) (Finset.mem_univ u)
      exact (each.trans_eq total).antisymm (nonneg u)
    · change 2*G.nE+G.nV+sink.ops ≤ _
      nlinarith only [sc,Nat.zero_le G.nE,Nat.zero_le G.nV,Nat.zero_le (G.nE*G.nV),
        Nat.zero_le (G.nE^2),Nat.zero_le (G.nV^2)]
  | some t =>
    have below : divergence tail head (fun i => (c i:ℤ)) t < 0 := by
      simpa [neg,d,net_get] using List.find?_some (spec.1.symm.trans pick)
    let run := search tail head c pos t
    have effort := run.property
    let owner := OptimizedPricing.SparseNewton.Prepared.ownerTable G
    have ow := OptimizedPricing.SparseNewton.Prepared.owner_table_ops G
    have terms : n+m ≤ G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
    have report (r : PhysicalResult G tail head c) :
        {w : Work (PhysicalResult G tail head c) // w.ops ≤ 16*(1+G.nE+G.nV)^2} := by
      refine ⟨⟨r,2*G.nE+G.nV+sink.ops+run.val.ops+owner.ops+2⟩,?_⟩
      change 2*G.nE+G.nV+sink.ops+run.val.ops+owner.ops+2 ≤ _
      have bound : owner.ops ≤ G.nV^2 := ow.trans (by simpa [pow_two] using Nat.mul_le_mul_left G.nV terms)
      nlinarith only [sc,effort,bound,Nat.zero_le G.nV,Nat.zero_le G.nE,
        Nat.zero_le (G.nV*G.nE),Nat.zero_le (G.nV^2),Nat.zero_le (G.nE^2)]
    have get (u : V G) (nz : divergence tail head (fun i => (c i:ℤ)) u ≠ 0) :
        {a : Terminal n m // G.terminal a = u} := by
      cases o : owner.value[u.val] with
      | some a => exact ⟨a, (owner_some G u a).mp o⟩
      | none =>
        have nterm := (OptimizedPricing.SparseNewton.Prepared.owner_none G u).mp o
        exact False.elim (nz (ordinary u fun a eq => nterm ⟨a,eq.symm⟩))
    cases ans : run.val.value with
    | found s yes path =>
      have above : 0 < divergence tail head (fun i => (c i:ℤ)) s := by simpa [pos,d,net_get] using yes
      let a := get s above.ne'
      let b := get t below.ne
      have diff : a.val ≠ b.val := by
        intro eq
        have st := a.property.symm.trans ((congrArg G.terminal eq).trans b.property)
        exact (not_lt_of_ge (st ▸ above.le)) below
      exact report (.found a b diff (a.property.symm ▸ b.property.symm ▸ path))
    | blocked no =>
      apply False.elim
      obtain ⟨s,plus,es,walk,_⟩ := surplus_path tail head c t below
      exact no s (by simpa [pos,d,net_get] using plus) ⟨es,walk⟩

end Multiflow.DoubleClique.ReverseSupport
