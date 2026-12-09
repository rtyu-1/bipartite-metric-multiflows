import Multiflow.Algorithm.Certificates.AlgorithmFlow
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse

/-! Extraction of the six original-edge path families from an integral
directed arc point. The backwards search stores only reached vertices. -/
namespace Multiflow.AlgorithmFlow.PhysicalPeel
open Multiflow.ThreeTerminal Multiflow.ThreeTerminal.Paths
open Multiflow.AlgorithmArithmeticSparse (Work)
open private crossing from Multiflow.Algorithm.Certificates.AlgorithmFlowPath

variable {V E : Type} [DecidableEq V] [DecidableEq E]

private def first (test : E → Bool) : List E → Work (Option E)
  | [] => ⟨none,0⟩
  | e::es => if test e then ⟨some e,1⟩ else
      let r := first test es
      ⟨r.value,1+r.ops⟩

omit [DecidableEq E] in
private theorem first_spec (test : E → Bool) (es : List E) :
    (first test es).value = es.find? test ∧ (first test es).ops ≤ es.length := by
  induction es with
  | nil => simp [first]
  | cons e es ih =>
    cases h : test e
    · simp [first,h,ih.1]; omega
    · simp [first,h]

private def pool (tail : E → V) (t : V) (es : List E) := insert t ((es.map tail).toFinset)

omit [DecidableEq E] in
private theorem pool_bound (tail : E → V) (t : V) (es : List E) :
    (pool tail t es).card ≤ es.length+1 := by
  have h := (es.map tail).toFinset_card_le
  simp only [List.length_map] at h
  exact (Finset.card_insert_le _ _).trans (by omega)

/-- Includes both membership tests per candidate and the suffix lookup or
insertion on each successful scan. Each reached set and suffix table has at
most one entry for the sink plus one per input arc. -/
private def scanBudget (a : ℕ) := (a+1)*(8*(a+1)+16)

private theorem room_step {slots old next : ℕ} (inc : next=old+1) (bound : next≤slots) :
    slots-old+1=(slots-next+1)+1 := by omega

private def grow (tail head : E → V) (c : E → Nat) (s t : V)
    (edges : List E) (allEdges : ∀ e, e ∈ edges)
    (S : Finset V) (sink : t ∈ S) (sub : S ⊆ pool tail t edges)
    (tree : ∀ v ∈ S, {p : Simple tail head c v t // ∀ x ∈ p.edges.map head, x ∈ S}) :
    {r : Work (Search tail head c s t) //
      r.ops ≤ ((pool tail t edges).card-S.card+1)*scanBudget edges.length} := by
  let cell := 8*(edges.length+1)+16
  have budget (visits : ℕ) (h : visits ≤ edges.length) : (visits+1)*cell ≤ scanBudget edges.length :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)
  have base : scanBudget edges.length ≤ ((pool tail t edges).card-S.card+1)*scanBudget edges.length :=
    by exact Nat.le_mul_of_pos_left _ (by omega)
  if hs : s ∈ S then
    have small : cell ≤ scanBudget edges.length := by simpa using budget 0 (Nat.zero_le _)
    exact ⟨⟨.found (tree s hs).val,cell⟩,small.trans base⟩
  else
    let eligible (e : E) := decide (0<c e ∧ tail e ∉ S ∧ head e ∈ S)
    let scan := first eligible edges
    have spec := first_spec eligible edges
    cases h : scan.value with
    | none =>
      have no : ¬∃ es, Walk tail head c s t es := by
        rintro ⟨es,walk⟩
        obtain ⟨e,hit⟩ := crossing S walk hs sink
        have bad := (List.find?_eq_none.mp (spec.1.symm.trans h)) e (allEdges e)
        simp [eligible,hit] at bad
      exact ⟨⟨.blocked no,(scan.ops+1)*cell⟩,(budget _ spec.2).trans base⟩
    | some e =>
      have chosen : eligible e = true := List.find?_some (spec.1.symm.trans h)
      have he : 0<c e ∧ tail e ∉ S ∧ head e ∈ S := of_decide_eq_true chosen
      let suffix := tree (head e) he.2.2
      let more := insert (tail e) S
      let tree' (v : V) (hv : v ∈ more) :
          {p : Simple tail head c v t // ∀ x ∈ p.edges.map head, x ∈ more} :=
        if hh : v = tail e then hh ▸ (⟨⟨e :: suffix.val.edges,
          .cons e he.1 suffix.val.walk, by
            apply List.nodup_cons.mpr
            refine ⟨?_,suffix.val.simple⟩
            intro hm
            rcases List.mem_cons.mp hm with eq | hm
            · exact he.2.1 (eq ▸ he.2.2)
            · exact he.2.1 (suffix.property _ hm)⟩, by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Finset.mem_insert_of_mem he.2.2
              · exact Finset.mem_insert_of_mem (suffix.property _ hx)⟩ :
                {p : Simple tail head c (tail e) t // ∀ x ∈ p.edges.map head, x ∈ more})
        else
          let old := tree v ((Finset.mem_insert.mp hv).resolve_left hh)
          ⟨old.val,fun x hx => Finset.mem_insert_of_mem (old.property x hx)⟩
      have moreSub : more ⊆ pool tail t edges := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl|mem
        · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem (allEdges e)))
        · exact sub mem
      have inc : more.card=S.card+1 := Finset.card_insert_of_not_mem he.2.1
      have le := Finset.card_le_card moreSub
      have step := room_step inc le
      let r := grow tail head c s t edges allEdges more (Finset.mem_insert_of_mem sink) moreSub tree'
      refine ⟨⟨r.val.value,(scan.ops+1)*cell+r.val.ops⟩,?_⟩
      exact (Nat.add_le_add (budget _ spec.2) r.property).trans_eq (by rw [step]; ring)
termination_by (pool tail t edges).card-S.card
decreasing_by
  have gain : (insert (tail e) S).card = S.card+1 := Finset.card_insert_of_not_mem he.2.1
  have _cap : (insert (tail e) S).card ≤ (pool tail t edges).card := Finset.card_le_card moreSub
  omega

private def search (tail head : E → V) (c : E → Nat) (s t : V)
    (edges : List E) (allEdges : ∀ e, e ∈ edges) :
    {r : Work (Search tail head c s t) // r.ops ≤ (edges.length+1)*scanBudget edges.length} := by
  let r := grow tail head c s t edges allEdges {t} (by simp)
    (by simp [pool]) (by
      intro v hv
      obtain rfl := Finset.mem_singleton.mp hv
      exact ⟨⟨[],.nil _,by simp⟩,by simp⟩)
  refine ⟨r.val,r.property.trans (Nat.mul_le_mul_right _ ?_)⟩
  have pos : 0 < (pool tail t edges).card := Finset.card_pos.mpr ⟨t,by simp [pool]⟩
  have lim := pool_bound tail t edges
  simp only [Finset.card_singleton]
  omega

open Finset
open private monoWalk from Multiflow.Algorithm.Certificates.AlgorithmFlowPeel

private def roundBudget (a : ℕ) := (a+1)*scanBudget a + 16*(a+1)*(a+1)+10

private def peelTable [Fintype V] [Fintype E] (tail head : E → V)
    (edges : List E) (allEdges : ∀ e, e ∈ edges) (cardLe : Fintype.card E ≤ edges.length)
    (cache : (E → ℕ) → E → ℕ) (cacheEq : ∀ f e, cache f e=f e)
    (s t : V) (st : s≠t) (c : E → ℕ) (r : ℕ)
    (balance : ∀ v, divergence tail head (fun e => (c e : ℤ)) v=netValue s t r v) :
    {w : Work (Pieces tail head c s t r) // w.ops ≤ (active c).card*roundBudget edges.length+1} := by
  if zero : r=0 then
    exact ⟨⟨⟨[],by simp, by simp [zero],by simp [used],by simp,zero ▸ .nil⟩,1⟩,by simp⟩
  else
    have reach : ∃ es, Walk tail head c s t es := by
      obtain ⟨es,w,_⟩ := exists_positive_path tail head c (s:=s) (t:=t)
        (by rw [balance]; simp [netValue,st]; omega)
        (fun v hv => by rw [balance]; simp [netValue,Ne.symm hv]; split <;> omega)
      exact ⟨es,w⟩
    let result := search tail head c s t edges allEdges
    let p : Simple tail head c s t := match result.val.value with
      | .found p => p
      | .blocked no => False.elim (no reach)
    have pathSize : p.edges.length ≤ edges.length :=
      (List.Nodup.length_le_card (List.Nodup.of_map head (List.nodup_cons.mp p.simple).2)).trans cardLe
    let spent := result.val.ops + 16*(edges.length+1)*(p.edges.length+1)+10
    have spent_le : spent ≤ roundBudget edges.length := by
      exact Nat.add_le_add_right (Nat.add_le_add result.property
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right pathSize 1))) 10
    let z := bottle c r p.edges
    have spec := bottle_spec c (Nat.pos_of_ne_zero zero) p.edges (edge_pos p.walk)
    have zp : 0 < z := spec.1
    have zr : z ≤ r := spec.2.1
    have le : ∀ e ∈ p.edges, z ≤ c e := spec.2.2.1
    let rem := cache fun e => if e ∈ p.edges then c e-z else c e
    have rem_eq (e) : rem e = if e ∈ p.edges then c e-z else c e := cacheEq _ _
    have reduce (e : E) : rem e ≤ c e := by rw [rem_eq]; split <;> omega
    have addBack (e : E) :
        (rem e : ℤ) + (if e ∈ p.edges then (z : ℤ) else 0) = (c e : ℤ) := by
      by_cases h : e ∈ p.edges
      · simp [rem_eq,h,Int.natCast_sub (le e h)]
      · simp [rem_eq,h]
    have law (v) : divergence tail head (fun e => (rem e : ℤ)) v = netValue s t (r-z) v := by
      have h := div_add tail head (fun e => (rem e : ℤ))
        (fun a => if a ∈ p.edges then (z : ℤ) else 0) v
      simp_rw [addBack] at h
      rw [balance,div_path p.walk p.simple] at h
      by_cases hs : s = v <;> by_cases ht : t = v <;>
        simp [netValue,hs,ht,Int.natCast_sub zr] at h ⊢ <;> omega
    have elive : (active c).Nonempty := by
      cases hp : p.edges with
      | nil =>
        have w := p.walk
        rw [hp] at w
        cases w
        exact False.elim (st rfl)
      | cons e es =>
        exact ⟨e, by simpa [active] using edge_pos p.walk e (by simp [hp])⟩
    if done : z = r then
      let out : Pieces tail head c s t r :=
        ⟨[(p.edges,z)],by simpa using And.intro p.walk (And.intro p.simple zp),
         by simp [done],by
          intro e
          by_cases h : e ∈ p.edges <;> simp [used,h,le e], by
          simpa using Finset.card_pos.mpr elive,
         .cons rfl ⟨zr,le⟩ (by rw [done,Nat.sub_self];exact .nil)⟩
      refine ⟨⟨out,spent⟩,?_⟩
      have one : 0 < (active c).card := Finset.card_pos.mpr elive
      exact spent_le.trans ((Nat.le_mul_of_pos_left _ one).trans (Nat.le_succ _))
    else
      have drop : (active rem).card < (active c).card := by
        obtain ⟨e,he,tight⟩ := spec.2.2.2.resolve_left done
        apply Finset.card_lt_card
        apply (Finset.ssubset_iff_of_subset ?_).mpr
        · refine ⟨e,?_,?_⟩
          · simp only [active,mem_filter,mem_univ,true_and]
            exact edge_pos p.walk e he
          · change ¬ e ∈ (univ.filter fun a => 0 < rem a)
            simp [rem_eq,he,←tight,z]
        · intro a ha
          simp [active] at ha ⊢
          exact ha.trans_le (reduce a)
      let child := peelTable tail head edges allEdges cardLe cache cacheEq s t st rem (r-z) law
      let rest := child.val.value
      let out : Pieces tail head c s t r :=
        ⟨(p.edges,z)::rest.paths, by
          intro pw hw
          rcases List.mem_cons.mp hw with rfl | h
          · exact ⟨p.walk,p.simple,zp⟩
          · obtain ⟨w,nd,hz⟩ := rest.valid _ h
            exact ⟨monoWalk w reduce,nd,hz⟩,by
          simp only [List.map_cons,List.sum_cons,rest.amount]; exact Nat.add_sub_of_le zr,by
          intro e
          have h := rest.load e
          change (if e ∈ p.edges then z else 0) + used rest.paths e ≤ c e
          by_cases he : e ∈ p.edges
          · rw [if_pos he]; have hz := le e he
            rw [rem_eq] at h
            rw [if_pos he] at h
            exact (Nat.add_le_add_left h z).trans (by rw [Nat.add_comm, Nat.sub_add_cancel hz])
          · simpa [he,rem_eq] using h, by
          exact Nat.succ_le_of_lt (lt_of_le_of_lt rest.records drop),
           .cons rfl ⟨zr,le⟩ (by simpa only [← funext rem_eq] using rest.trace)⟩
      refine ⟨⟨out,spent+child.val.ops⟩,?_⟩
      have small := Nat.add_le_add spent_le child.property
      calc
        _ ≤ roundBudget edges.length + ((active rem).card*roundBudget edges.length+1) := small
        _ = ((active rem).card+1)*roundBudget edges.length+1 := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ drop) 1
termination_by (active c).card
decreasing_by exact drop

private def cacheArcs (G : Instance) (f : Arc G → ℕ) : Arc G → ℕ :=
  let table := Vector.ofFn fun e : Fin G.nE => (f (e,false), f (e,true))
  fun a => if a.2 then table[a.1.val].2 else table[a.1.val].1

private theorem cacheArcs_eq (G : Instance) (f : Arc G → ℕ) (a : Arc G) : cacheArcs G f a=f a := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [cacheArcs]

private theorem arcs_length (G : Instance) : (arcs G).length=2*G.nE := by
  have len (xs : List (Fin G.nE)) :
      (xs.flatMap (fun e => [(e,false),(e,true)])).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  simpa [arcs] using len (List.finRange G.nE)

open private rows rows_amount rows_load rows_len from Multiflow.Algorithm.Certificates.AlgorithmFlow

private structure Single (G : Instance) (P : ArcPoint G) (k : Commodity) where
  value : NatStock G
  ops : ℕ
  amount : ∀ j, value.amount j = if k=j then P.denominator*G.demand k else 0
  load : ∀ e, value.load e ≤ P.numerator k (e,false) + P.numerator k (e,true)
  length : value.length ≤ 2*G.nE
  bound : ops ≤ 512*(G.nE+1)^4

private def single (G : Instance) (P : ArcPoint G) (k : Commodity) : Single G P k := by
  let c := cacheArcs G (P.numerator k)
  have eq : c = P.numerator k := funext (cacheArcs_eq G _)
  have card : Fintype.card (Arc G) = 2*G.nE := by simp [Arc,Nat.mul_comm]
  let r := peelTable (tail G) (head G) (arcs G) (all_arcs G) (card.trans (arcs_length G).symm).le
    (cacheArcs G) (cacheArcs_eq G) (G.source k) (G.target k) (ne_ends G k)
    c (P.denominator*G.demand k) (eq.symm ▸ P.balance k)
  let out := r.val.value
  let F := rows G k c out.paths out.valid
  have size : out.paths.length ≤ 2*G.nE := out.records.trans ((Finset.card_le_univ _).trans_eq card)
  have bound : r.val.ops ≤ (active c).card*roundBudget (2*G.nE)+1 :=
    r.property.trans_eq (congrArg (fun len => (active c).card*roundBudget len+1) (arcs_length G))
  have few : (active c).card ≤ 2*G.nE := (Finset.card_le_univ _).trans_eq card
  have lim := bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ few) 1)
  let work := r.val.ops + 8*(2*G.nE+1) + 6*(2*G.nE+1)*(out.paths.length+1)
  refine ⟨F,work,?_,?_,?_,?_⟩
  · intro j
    rw [show F=rows G k c out.paths out.valid from rfl,rows_amount,out.amount]
  · intro e
    have h := (rows_load G k _ _ out.valid e).trans (Nat.add_le_add (out.load (e,false)) (out.load (e,true)))
    exact h.trans_eq (congrArg₂ (·+·) (cacheArcs_eq G _ (e,false)) (cacheArcs_eq G _ (e,true)))
  · exact (rows_len G _ _ _ _).trans_le size
  · change r.val.ops + 8*(2*G.nE+1) + 6*(2*G.nE+1)*(out.paths.length+1) ≤ _
    apply (Nat.add_le_add (Nat.add_le_add_right lim _) (Nat.mul_le_mul_left _ (Nat.add_le_add_right size 1))).trans
    unfold roundBudget scanBudget
    nlinarith only [Nat.zero_le G.nE,Nat.zero_le (G.nE^2),Nat.zero_le (G.nE^3),Nat.zero_le (G.nE^4)]

/-- Original vertices and physical edge IDs remain in each path. Costs count
only the two orientations of physical edges and the six fixed commodities. -/
structure Result (G : Instance) (P : ArcPoint G) where
  value : NatStock G
  ops : ℕ
  amount : ∀ j, value.amount j = P.denominator*G.demand j
  load : ∀ e, value.load e ≤ P.denominator*G.capacity e
  length : value.length ≤ 12*G.nE
  bound : ops ≤ 3100*(G.nE+1)^4

/-- Read each arc numerator once per commodity into its initial table and
peel whole bottlenecks. Residual tables are materialized after every peel. -/
def shorten (G : Instance) (P : ArcPoint G) : Result G P := by
  let one := single G P
  let table := Commodity.all.map fun k =>
    let r := one k
    (r.value,r.ops)
  let F := (table.map Prod.fst).flatten
  let work := (table.map Prod.snd).sum+24
  have value_eq : F = (Commodity.all.map (fun k => (one k).value)).flatten := by
    simp [F,table,List.map_map,Function.comp_def]
  have cost_eq : work = (Commodity.all.map fun k => (one k).ops).sum+24 := by
    simp [work,table,List.map_map,Function.comp_def]
  have totals (ks : List Commodity) (e) :
      NatStock.load ((ks.map fun k => (one k).value).flatten) e ≤
        (ks.map fun k => P.numerator k (e,false)+P.numerator k (e,true)).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih => simpa [NatStock.load_append] using Nat.add_le_add ((one k).load e) ih
  have all (prop : Commodity → ℕ) (a : ℕ) (h : ∀ k, prop k ≤ a) (ks : List Commodity) :
      (ks.map prop).sum ≤ ks.length*a := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (h k) ih
  refine ⟨F,work,?_,fun e => value_eq ▸ (totals Commodity.all e).trans (P.capacity e),?_,?_⟩
  · intro j
    rw [value_eq]
    simp only [Commodity.all,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      NatStock.amount_append,Single.amount]
    rcases j with ⟨b,j⟩
    cases b <;> cases j <;> simp [NatStock.amount,Stock.amount,Stock.weightWhere]
  · have sizes (ks : List Commodity) : ((ks.map (fun k => (one k).value)).flatten).length =
        (ks.map fun k => (one k).value.length).sum := by
      induction ks with
      | nil => rfl
      | cons k ks ih => simp [ih]
    rw [value_eq]
    exact (sizes Commodity.all).trans_le ((all _ _ (fun k => (one k).length) Commodity.all).trans_eq (by
      change 6*(2*G.nE)=12*G.nE;ring))
  · rw [cost_eq]
    have costs := all _ _ (fun k => (one k).bound) Commodity.all
    change _ ≤ 6*(512*(G.nE+1)^4) at costs
    apply (Nat.add_le_add_right costs 24).trans
    nlinarith only [Nat.zero_le G.nE,Nat.zero_le (G.nE^2),Nat.zero_le (G.nE^3),Nat.zero_le (G.nE^4)]

end Multiflow.AlgorithmFlow.PhysicalPeel
