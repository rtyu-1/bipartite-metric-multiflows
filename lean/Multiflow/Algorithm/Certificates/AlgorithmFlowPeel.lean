import Multiflow.Algorithm.Certificates.AlgorithmFlowPath

/-! Decompose one commodity of an exact arc LP result, peeling the whole
bottleneck at once. The recursion counts nonzero arcs, independently of the
common denominator. Residual circulations need no output path records. -/
namespace Multiflow.AlgorithmFlow
open ThreeTerminal ThreeTerminal.Paths Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]

def netValue (s t : V) (z : Nat) (v : V) : ℤ :=
  (if s = v then (z : ℤ) else 0) - (if t = v then (z : ℤ) else 0)

def active (c : E → Nat) : Finset E := univ.filter fun e => 0 < c e

def bottle (c : E → Nat) (r : Nat) : List E → Nat
  | [] => r
  | e :: es => min (c e) (bottle c r es)

theorem bottle_spec (c : E → Nat) {r : Nat} (hr : 0 < r) (es : List E)
    (pos : ∀ e ∈ es, 0 < c e) :
    0 < bottle c r es ∧ bottle c r es ≤ r ∧
    (∀ e ∈ es, bottle c r es ≤ c e) ∧
    (bottle c r es = r ∨ ∃ e ∈ es, bottle c r es = c e) := by
  induction es with
  | nil => simp [bottle, hr]
  | cons e es ih =>
    obtain ⟨hh,hr',le,hcase⟩ := ih (fun a ha => pos a (List.mem_cons_of_mem e ha))
    have he := pos e (by simp)
    simp only [bottle]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (le a ha)
    · by_cases h : c e ≤ bottle c r es
      · exact Or.inr ⟨e,by simp,min_eq_left h⟩
      · rw [min_eq_right (by omega)]
        rcases hcase with h | ⟨a,ha,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨a,by simp [ha],h⟩

theorem edge_pos {tail head : E → V} {c : E → Nat} {s t es}
    (w : Walk tail head c s t es) : ∀ e ∈ es, 0 < c e := by
  induction w with
  | nil => simp
  | cons a ha w ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ha
    · exact ih e h

private theorem tail_mem {tail head : E → V} {c : E → Nat} {s t es}
    (w : Walk tail head c s t es) : ∀ e ∈ es, tail e ∈ s :: es.map head := by
  induction w with
  | nil => simp
  | cons a ha w ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih e h)

theorem div_add (tail head : E → V) (a b : E → ℤ) (v : V) :
    divergence tail head (fun e => a e + b e) v =
    divergence tail head a v + divergence tail head b v := by
  unfold divergence
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ht : tail e = v <;> by_cases hh : head e = v <;> simp [ht,hh] <;> omega

theorem div_path {tail head : E → V} {c : E → Nat} {s t es}
    (w : Walk tail head c s t es) (nd : (s :: es.map head).Nodup) (z : Nat) (v : V) :
    divergence tail head (fun a => if a ∈ es then (z : ℤ) else 0) v = netValue s t z v := by
  induction w with
  | nil => simp [divergence,netValue]
  | @cons e t es _ w ih =>
    have ne : e ∉ es := fun h => (List.nodup_cons.mp nd).1 (tail_mem w e h)
    have split (a : E) :
        (if a ∈ e::es then (z : ℤ) else 0) =
        (if a = e then (z : ℤ) else 0) + (if a ∈ es then (z : ℤ) else 0) := by
      by_cases h : a = e <;> simp [h,ne]
    simp_rw [split]
    rw [div_add,ih (List.nodup_cons.mp nd).2]
    have singleton :
        divergence tail head (fun a => if a = e then (z : ℤ) else 0) v =
        netValue (tail e) (head e) z v := by
      unfold divergence netValue
      rw [sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [singleton]
    unfold netValue
    omega

private theorem monoWalk {tail head : E → V} {c d : E → Nat} {s t es}
    (w : Walk tail head c s t es) (h : ∀ a, c a ≤ d a) : Walk tail head d s t es := by
  induction w with
  | nil => constructor
  | cons e he w ih => exact .cons e (he.trans_le (h e)) ih

def used (paths : List (List E × Nat)) (e : E) : Nat :=
  (paths.map fun pw => if e ∈ pw.1 then pw.2 else 0).sum

/-- Each recorded multiplicity is the current whole bottleneck. This trace
lets a second pass follow exactly the same subtractions on small residues. -/
inductive Bottlenecks {E : Type} [DecidableEq E] :
    (E → Nat) → Nat → List (List E × Nat) → Prop where
  | nil {c} : Bottlenecks c 0 []
  | cons {c r es z xs} (min_eq : z=bottle c r es) (fits : z≤r ∧ ∀ e∈es,z≤c e)
      (later : Bottlenecks (fun e=>if e∈es then c e-z else c e) (r-z) xs) :
      Bottlenecks c r ((es,z)::xs)

structure Pieces (tail head : E → V) (c : E → Nat) (s t : V) (r : Nat) where
  paths : List (List E × Nat)
  valid : ∀ pw ∈ paths, Walk tail head c s t pw.1 ∧ (s :: pw.1.map head).Nodup ∧ 0 < pw.2
  amount : (paths.map Prod.snd).sum = r
  load : ∀ e, used paths e ≤ c e
  records : paths.length ≤ (active c).card
  trace : Bottlenecks c r paths

def peel (tail head : E → V) (edges : List E) (allEdges : ∀ e, e ∈ edges)
    (s t : V) (st : s ≠ t) (c : E → Nat) (r : Nat)
    (balance : ∀ v, divergence tail head (fun e => (c e : ℤ)) v = netValue s t r v) :
    Pieces tail head c s t r :=
  if zero : r = 0 then ⟨[],by simp, by simp [zero],by simp [used],by simp,zero ▸ .nil⟩ else
    have reach : ∃ es, Walk tail head c s t es := by
      obtain ⟨es,w,_⟩ := exists_positive_path tail head c (s:=s) (t:=t)
        (by rw [balance]; simp [netValue,st]; omega)
        (fun v hv => by rw [balance]; simp [netValue,Ne.symm hv]; split <;> omega)
      exact ⟨es,w⟩
    let p := positivePath tail head c s t edges allEdges reach
    let z := bottle c r p.edges
    have spec := bottle_spec c (Nat.pos_of_ne_zero zero) p.edges (edge_pos p.walk)
    have zp : 0 < z := spec.1
    have zr : z ≤ r := spec.2.1
    have le : ∀ e ∈ p.edges, z ≤ c e := spec.2.2.1
    let rem (e : E) := if e ∈ p.edges then c e - z else c e
    have reduce (e : E) : rem e ≤ c e := by dsimp [rem]; split <;> omega
    have addBack (e : E) :
        (rem e : ℤ) + (if e ∈ p.edges then (z : ℤ) else 0) = (c e : ℤ) := by
      by_cases h : e ∈ p.edges
      · simp [rem,h,Int.natCast_sub (le e h)]
      · simp [rem,h]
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
      ⟨[(p.edges,z)],by simpa using And.intro p.walk (And.intro p.simple zp),
       by simp [done],by
        intro e
        by_cases h : e ∈ p.edges <;> simp [used,h,le e], by
        simpa using Finset.card_pos.mpr elive,
       .cons rfl ⟨zr,le⟩ (by rw [done,Nat.sub_self];exact .nil)⟩
    else
      have drop : (active rem).card < (active c).card := by
        obtain ⟨e,he,tight⟩ := spec.2.2.2.resolve_left done
        apply Finset.card_lt_card
        apply (Finset.ssubset_iff_of_subset ?_).mpr
        · refine ⟨e,?_,?_⟩
          · simp only [active,mem_filter,mem_univ,true_and]
            exact edge_pos p.walk e he
          · change ¬ e ∈ (univ.filter fun a => 0 < rem a)
            simp [rem,he,←tight,z]
        · intro a ha
          simp [active] at ha ⊢
          exact ha.trans_le (reduce a)
      let rest := peel tail head edges allEdges s t st rem (r-z) law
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
          change used rest.paths e ≤ (if e ∈ p.edges then c e - z else c e) at h
          rw [if_pos he] at h
          exact (Nat.add_le_add_left h z).trans (by rw [Nat.add_comm, Nat.sub_add_cancel hz])
        · simpa [he,rem] using h, by
        exact Nat.succ_le_of_lt (lt_of_le_of_lt rest.records drop),
        .cons rfl ⟨zr,le⟩ rest.trace⟩
termination_by (active c).card
decreasing_by exact drop

end Multiflow.AlgorithmFlow
