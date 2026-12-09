import Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring
import Multiflow.Algorithm.Certificates.AlgorithmNumbering
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

/-! Incidence switches for the free double-clique metric, for arbitrary terminal counts. -/
namespace Multiflow.DoubleClique.FourValent

open Multiflow.DegreeFour (Reach)
open Multiflow.DegreeFour
section
variable {n m : ℕ}

def ordinary (G : Network n m) (v : Fin G.nV) : Bool := decide (∀ t, v ≠ G.terminal t)

abbrev Ord (G : Network n m) := {v : Fin G.nV // ordinary G v = true}
def width {G : Network n m} (o : Ord G) := degree G (fun _ => 1) o.val / 2
abbrev Site (G : Network n m) := Fin G.nV ⊕ (Σ o : Ord G, Switch.Site (width o))
abbrev Edge (G : Network n m) := Fin G.nE ⊕ (Σ o : Ord G, Switch.Edge (width o))

def portEndpoint (G : Network n m) (h : Fin G.nE × Bool) := endpoint (G:=G) h.1 h.2
abbrev Port (G : Network n m) (v : Fin G.nV) := {h : Fin G.nE × Bool // portEndpoint G h = v}

theorem port_card (G : Network n m) (v : Fin G.nV) :
    Fintype.card (Port G v) = degree G (fun _ => 1) v := by
  unfold degree Port
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  simp [portEndpoint, endpoint, Nat.add_comm]

def eqv (G : Network n m) (he : InnerEuler G (fun _ => 1)) (o : Ord G) :
    Port G o.val ≃ Switch.Port (width o) :=
  let rank := ((Numbering.fin G.nE).prod Numbering.bool).subtype (fun h => portEndpoint G h = o.val)
  rank.cardinal.trans (finCongr (by
    rw [port_card]
    obtain ⟨k,hk⟩ := he _ (of_decide_eq_true o.property)
    unfold width
    omega))

private def ordinaryIndex (G : Network n m) : Numbering (Ord G) :=
  (Numbering.fin G.nV).subtype (fun v => ordinary G v = true)

private def localSiteIndex (k : Nat) : Numbering (Switch.Site k) :=
  (Numbering.fin (k+k)).prod (Numbering.fin (k+k+1))

private def localEdgeIndex (k : Nat) : Numbering (Switch.Edge k) :=
  let port := Numbering.fin (k+k)
  let cell := port.prod port
  (cell.sum cell).sum (Numbering.fin k)

/-- Original vertices form the initial block, followed by one block per switch. -/
def vnum (G : Network n m) : Site G ≃ Fin (Fintype.card (Site G)) :=
  ((Numbering.fin G.nV).sum ((ordinaryIndex G).sigma fun o => localSiteIndex (width o))).cardinal

/-- Original edges form the initial block, in their original order. -/
def enum (G : Network n m) : Edge G ≃ Fin (Fintype.card (Edge G)) :=
  ((Numbering.fin G.nE).sum ((ordinaryIndex G).sigma fun o => localEdgeIndex (width o))).cardinal

abbrev Old {G : Network n m} (v : Fin G.nV) : Site G := Sum.inl v
abbrev Local {G : Network n m} (o : Ord G) (x : Switch.Site (width o)) : Site G := Sum.inr ⟨o,x⟩

/-- The labelled endpoint port lands at its original terminal or its switch anchor. -/
def loc (G : Network n m) (he : InnerEuler G (fun _ => 1))
    (e : Fin G.nE) (b : Bool) : Site G :=
  if ho : ordinary G (endpoint e b) = true then
    Local ⟨endpoint e b,ho⟩ (Switch.anchor (eqv G he ⟨endpoint e b,ho⟩ ⟨(e,b),rfl⟩))
  else Old (endpoint e b)

def ends (G : Network n m) (he : InnerEuler G (fun _ => 1)) :
    Edge G → Site G × Site G
  | .inl e => (loc G he e false,loc G he e true)
  | .inr ⟨o,j⟩ => (Local o (Switch.edge j).1, Local o (Switch.edge j).2)

def owner (G : Network n m) (he : InnerEuler G (fun _ => 1)) : Edge G → Fin G.nE
  | .inl e => e
  | .inr ⟨o,j⟩ => ((eqv G he o).symm (Switch.owner j)).val.1

def down (G : Network n m) : Site G → Fin G.nV
  | .inl v => v
  | .inr ⟨o,_⟩ => o.val

@[simp] theorem down_loc (G : Network n m) (he : InnerEuler G (fun _ => 1))
    (e : Fin G.nE) (b : Bool) : down G (loc G he e b) = endpoint e b := by
  unfold loc
  split <;> rfl

def graph (G : Network n m) (he : InnerEuler G (fun _ => 1)) : Network n m where
  nV := Fintype.card (Site G)
  nE := Fintype.card (Edge G)
  edge f := let uv := ends G he ((enum G).symm f)
            (vnum G uv.1,vnum G uv.2)
  terminal s := vnum G (Old (G.terminal s))
  terminal_injective := fun _ _ h => G.terminal_injective (Sum.inl.inj ((vnum G).injective h))

def siteSupply (G : Network n m) (he : InnerEuler G (fun _ => 1)) (x : Site G) : Nat :=
  ∑ e : Edge G, ((if (ends G he e).1 = x then 1 else 0) +
    (if (ends G he e).2 = x then 1 else 0))

theorem supply_eq (G : Network n m) (he : InnerEuler G (fun _ => 1)) (x : Site G) :
    degree (graph G he) (fun _ => 1) (vnum G x) = siteSupply G he x := by
  unfold degree
  unfold siteSupply
  let fee (e : Edge G) := (if (ends G he e).1 = x then (1:Nat) else 0) +
    (if (ends G he e).2 = x then 1 else 0)
  have hh := (enum G).symm.sum_comp fee
  simpa only [graph,(vnum G).injective.eq_iff,fee] using hh

@[simp] theorem numbered_ends (G : Network n m) (he : InnerEuler G (fun _ => 1))
    (e : Edge G) : (graph G he).edge (enum G e) =
      (vnum G (ends G he e).1,vnum G (ends G he e).2) := by
  simp [graph]

theorem terminal_not_ordinary (G : Network n m) (s : Terminal n m) : ordinary G (G.terminal s) = false := by
  exact decide_eq_false (fun h => h s rfl)

theorem loc_ordinary (G : Network n m) (he : InnerEuler G (fun _ => 1))
    (o : Ord G) (i : Port G o.val) :
    loc G he i.val.1 i.val.2 = Local o (Switch.anchor (eqv G he o i)) := by
  obtain ⟨v,hv⟩ := o
  obtain ⟨⟨e,b⟩,p⟩ := i
  change endpoint e b = v at p
  subst v
  simp only [loc,hv,dif_pos]

private theorem anchor_contacts (G : Network n m) 
    (he : InnerEuler G (fun _ => 1)) (e : Fin G.nE) (b : Bool) (j : Fin G.nE) (c : Bool)
    (h : endpoint e b = endpoint j c) :
    Reach (ends G he) (fun f => owner G he f = e ∨ owner G he f = j)
      (loc G he e b) (loc G he j c) := by
  by_cases ov : ordinary G (endpoint e b) = true
  · let o : Ord G := ⟨endpoint e b,ov⟩
    let i : Port G o.val := ⟨(e,b),rfl⟩
    let t : Port G o.val := ⟨(j,c),h.symm⟩
    rw [show loc G he e b = _ from loc_ordinary G he o i,
      show loc G he j c = _ from loc_ordinary G he o t]
    refine (Switch.connect (eqv G he o i) (eqv G he o t)).map (Local o)
      (fun x => Sum.inr ⟨o,x⟩) (fun _ => rfl) ?_
    intro f hf
    change ((eqv G he o).symm (Switch.owner f)).val.1 = e ∨
      ((eqv G he o).symm (Switch.owner f)).val.1 = j
    rcases hf with ha|ha
    · exact Or.inl (by rw [ha,Equiv.symm_apply_apply])
    · exact Or.inr (by rw [ha,Equiv.symm_apply_apply])
  · have oj : ¬ordinary G (endpoint j c) = true := h ▸ ov
    simp only [loc,ov,oj,dif_neg,h]
    exact .refl _

/-- The global wiring records a single exclusive original-edge owner for every
internal physical wire and routes every old transition through its own two lanes. -/
def wiring (G : Network n m) (he : InnerEuler G (fun _ => 1)) :
    Wiring G (graph G he) (fun _ => 1) (fun _ => 1) where
  anchor e b := vnum G (loc G he e b)
  owner f := some (owner G he ((enum G).symm f))
  external e := enum G (.inl e)
  down v := down G ((vnum G).symm v)
  pin s := by simp [graph,down]
  external_cap _ := rfl
  owner_cap _ _ _ := le_rfl
  across e := by
    have h := Reach.edge (edge:=(graph G he).edge)
      (allowed:= fun f => some (owner G he ((enum G).symm f)) = some e)
      (enum G (.inl e)) (by simp [owner])
    simpa only [numbered_ends,ends] using h
  contact e b j c h := by
    refine (anchor_contacts G he e b j c h).map (vnum G) (enum G)
      (numbered_ends G he) ?_
    intro f hf
    simpa using hf
  start s e b ht := by
    have ho : ordinary G (endpoint e b) = false := ht ▸ terminal_not_ordinary G s
    change Reach (graph G he).edge _ (vnum G (Old (G.terminal s))) (vnum G (loc G he e b))
    rw [loc, dif_neg (by simpa only [ho] using Bool.false_ne_true), ← ht]
    exact .refl _
  collapsed f := by
    obtain ⟨idx,rfl⟩ := (enum G).surjective f
    rcases idx with e|⟨o,j⟩
    · right; refine ⟨e,rfl,?_⟩
      rw [numbered_ends]
      simp only [ends,Equiv.symm_apply_apply,down_loc]
      exact Or.inl (Prod.ext rfl rfl)
    · left
      rw [numbered_ends]
      simp only [ends, Equiv.symm_apply_apply, down, Local]

variable (G : Network n m) (he : InnerEuler G (fun _ => 1))

private def signal {α : Type} [DecidableEq α] (a b : α) := if a = b then 1 else 0

private def outside (x : Site G) :=
  ∑ h : Fin G.nE × Bool, signal (loc G he h.1 h.2) x

private def inside (o : Ord G) (x : Site G) :=
  ∑ j : Switch.Edge (width o), (signal (Local o (Switch.edge j).1) x +
    signal (Local o (Switch.edge j).2) x)

private theorem supply_parts (x : Site G) :
    siteSupply G he x = outside G he x + ∑ o : Ord G, inside G o x := by
  unfold siteSupply outside inside signal
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type]
  apply congrArg₂ (· + ·) _ rfl
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  simp only [ends,Nat.add_comm]

private theorem outside_old (v : Fin G.nV) :
    outside G he (Old v) = if ordinary G v then 0 else degree G (fun _ => 1) v := by
  by_cases hv : ordinary G v = true
  · simp only [hv,if_true]
    apply Finset.sum_eq_zero
    intro h _
    have hn : loc G he h.1 h.2 ≠ Old v := by
      intro hk
      have vv : endpoint h.1 h.2 = v := (down_loc G he _ _).symm.trans (congrArg (down G) hk)
      unfold loc at hk
      split at hk
      · contradiction
      · rename_i hh; exact hh (vv ▸ hv)
    exact if_neg hn
  · simp only [hv,if_false]
    unfold degree outside
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    have fee (b : Bool) : signal (loc G he e b) (Old v) = signal (endpoint (G:=G) e b) v := by
      by_cases hf : endpoint (G:=G) e b = v
      · have ho : ¬ ordinary G (endpoint e b) = true := hf ▸ hv
        rw [show loc G he e b = Old (endpoint e b) from dif_neg ho]
        simp [signal,hf]
      · have hn : loc G he e b ≠ Old v := fun hh =>
          hf ((down_loc G he e b).symm.trans (congrArg (down G) hh))
        simp [signal,hn,hf]
    rw [Fintype.sum_bool]
    change signal (loc G he e true) _ + signal (loc G he e false) _ = _
    rw [fee,fee]
    simp [endpoint,signal,Nat.add_comm]

private theorem inside_old (o : Ord G) (v : Fin G.nV) : inside G o (Old v) = 0 := by
  simp [inside,signal]

/-- A replaced ordinary vertex, retained as an isolated old index, has degree zero. -/
theorem ordinary_old_degree (o : Ord G) : siteSupply G he (Old o.val) = 0 := by
  simp [supply_parts,outside_old,inside_old,o.property]

/-- Every original terminal keeps exactly its old supply degree. -/
theorem terminal_degree (v : Fin G.nV) (hv : ordinary G v = false) :
    siteSupply G he (Old v) = degree G (fun _ => 1) v := by
  simp [supply_parts,outside_old,inside_old,hv]

private theorem outside_new (o : Ord G) (x : Switch.Site (width o)) :
    outside G he (Local o x) = ∑ i : Switch.Port (width o), signal (Switch.anchor i) x := by
  let fee (h : Fin G.nE × Bool) := signal (loc G he h.1 h.2) (Local o x)
  let incident (h : Fin G.nE × Bool) := portEndpoint G h = o.val
  change (∑ h, fee h) = _
  calc
    _ = ∑ h ∈ Finset.univ.filter incident, fee h := by
      symm
      apply Finset.sum_filter_of_ne
      intro h _ hn
      have eq : loc G he h.1 h.2 = Local o x := by
        by_contra hh; exact hn (by simp [fee,signal,hh])
      exact (down_loc G he _ _).symm.trans (congrArg (down G) eq)
    _ = ∑ p : Port G o.val, fee p.val := Finset.sum_subtype _ (by simp [incident]) fee
    _ = ∑ p : Port G o.val, signal (Switch.anchor (eqv G he o p)) x := by
      apply Finset.sum_congr rfl
      intro p _
      rw [show fee p.val = signal (loc G he p.val.1 p.val.2) (Local o x) from rfl,loc_ordinary]
      simp [signal]
    _ = _ := (eqv G he o).sum_comp (fun i => signal (Switch.anchor i) x)

private theorem inside_new (o : Ord G) (x : Switch.Site (width o)) :
    (∑ a : Ord G, inside G a (Local o x)) = ∑ j : Switch.Edge (width o),
      (signal (Switch.edge j).1 x + signal (Switch.edge j).2 x) := by
  rw [Finset.sum_eq_single o]
  · unfold inside
    apply Finset.sum_congr rfl
    intro e _
    simp [signal]
  · intro a _ h
    have neq (y : Switch.Site (width a)) : Local a y ≠ Local o x := by
      intro hy; exact h (congrArg Sigma.fst (Sum.inr.inj hy))
    simp [inside,signal,neq]
  · simp

/-- Every new site sees exactly its internal wires and the external port
incident at its anchor. The identity includes self-loops and repeated ends. -/
theorem new_degree (o : Ord G) (x : Switch.Site (width o)) :
    siteSupply G he (Local o x) = Switch.degree x := by
  rw [supply_parts,outside_new,inside_new,Nat.add_comm]
  rfl


theorem ordinary_degree_cases (v : Fin (graph G he).nV)
    (ho : ∀ t, v ≠ (graph G he).terminal t) :
    degree (graph G he) (fun _ => 1) v = 0 ∨
    degree (graph G he) (fun _ => 1) v = 2 ∨ degree (graph G he) (fun _ => 1) v = 4 := by
  obtain ⟨x,rfl⟩ := (vnum G).surjective v
  rw [supply_eq]
  rcases x with u|⟨o,x⟩
  · have h : ordinary G u = true := by
      apply decide_eq_true
      intro t ht
      exact ho t (by simp [graph,Old,ht])
    exact Or.inl (ordinary_old_degree G he ⟨u,h⟩)
  · rw [new_degree G he o x,Switch.degree_eq]
    split <;> simp

end
end Multiflow.DoubleClique.FourValent

