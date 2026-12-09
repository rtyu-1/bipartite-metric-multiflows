import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSiteCandidates
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortPrices
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortBudget
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenRedVisit

/-! Classify a frozen component using only its incident edge pins and their
red-bank labels. The geodesic used to prove coverage is erased. -/
namespace Multiflow.DoubleClique.Island.Frozen.IncidentSites
open CutParity CutParity.Restriction CutParity.Recovery PortGeometry EdgePriceQuery OptimizedPricing
open Multiflow.AlgorithmArithmeticSparse (Work)
variable {n m : ℕ} {G : Network n m}

private def red (hn : 0<n) : Terminal n m → Fin n
  | .inl a => a
  | .inr _ => ⟨0,hn⟩

def candidates (hn : 0<n) (S : Finset (Fin G.nV)) (pins : Fin G.nE→Pinned G)
    (fallback : Terminal n m) (es : List (Fin G.nE)) : List (Fin n) :=
  es.flatMap fun e => [red hn (PortPrices.centerBank (pins e) S fallback e false),
    red hn (PortPrices.centerBank (pins e) S fallback e true)]

theorem candidate_length (hn : 0<n) (S : Finset (Fin G.nV)) (pins : Fin G.nE→Pinned G)
    (fallback : Terminal n m) (es : List (Fin G.nE)) :
    (candidates hn S pins fallback es).length=2*es.length := by
  induction es with
  | nil => simp [candidates]
  | cons e es ih => simp only [candidates,List.flatMap_cons,List.length_append,List.length_cons,
      List.length_nil] at ih ⊢; omega

private theorem bank_mem (hn : 0<n) (S : Finset (Fin G.nV)) (pins : Fin G.nE→Pinned G)
    (fallback : Terminal n m) {es : List (Fin G.nE)} {e a} (he : e∈es) (bit : Bool)
    (eq : PortPrices.centerBank (pins e) S fallback e bit=.inl a) :
    a ∈ candidates hn S pins fallback es := by
  apply List.mem_flatMap.mpr
  refine ⟨e,he,?_⟩
  cases bit <;> simp [eq,red]

private theorem boundary {S : Finset (Fin G.nV)} {e u v} (joins : G.Joins e u v)
    (inside : u∈S) (outside : v∉S) : e∈PortBudget.edges G S := by
  apply (PortBudget.mem_edges S e).mpr
  rcases joins with h|h <;> simp [h,inside,outside]

private theorem best (B : Instance n m) (hn : 0<n) (hm : 0<m) (e : Fin B.G.nE) :
    PortPrices.pin hn hm B.c e ∈ minimizers B.G B.c :=
  (readPrice_correct _ (BoundedQuery.exact_value hn hm) B.c e (by rw [B.one];decide)
    (BoundedQuery.labels_minimize hn hm (probe B.c e))).1

private theorem covered (B : Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (nonempty : B.cut≠[]) (x : Fin B.G.nV) (ord : Ordinary B.G x)
    (S : Finset (Fin B.G.nV)) (eqS : S=zeroComponent B.G B.c x) (pins : Fin B.G.nE→Pinned B.G)
    (source : ∀ e,pins e=PortPrices.pin hn hm B.c e) (fallback : Terminal n m)
    (atCenter : ∀ e∈PortBudget.edges B.G S,(pins e).val x=.center) :
    ∀ f∈minimizers B.G B.c, ∀ a b,f.val x=.midpoint a b →
      a∈candidates hn S pins fallback (PortBudget.edges B.G S) := by
  subst S
  let S := zeroComponent B.G B.c x
  have ordinary (t) : B.G.terminal t∉S := fun h => zeroComponent_ordinary B.G B.c h t rfl
  obtain ⟨F,opt,r,w,mem,pos,same,redPath,v,hv⟩ := redVisit B hn hm conn nonempty x ord ordinary
  let dual := pinned_minmax B.G hn hm
  have core (u) (ou : Ordinary B.G u) := fun g hg => B.core g hg u ou
  obtain ⟨l,h⟩ := visit_crossings B.c dual opt mem pos same S ordinary v hv
    (boundary_positive B.c dual v.entered.symm v.a.property v.src_out (core _ (zeroComponent_ordinary _ _ v.a.property)))
    (boundary_positive B.c dual v.left v.b.property v.dst_out (core _ (zeroComponent_ordinary _ _ v.b.property)))
  let bit := assignment (pricedSleeve B.c) (fun p => !terminalBlue p.src) false r
  obtain ⟨cl,cr⟩ := visit_colors B.c dual x ordinary core r same v hv false
  have add {u t s z e b} (cross : Crossing B.c b e u z s t) (adj : B.G.Joins e u z)
      (hu : u∈S) (hz : z∉S) (col : actualColor B.G z (bit e)=b) {a : Fin n} (eq : t=.inl a) :
      a∈candidates hn S pins fallback (PortBudget.edges B.G S) := by
    have he := boundary adj hu hz
    have pinCenter : (PortPrices.pin hn hm B.c e).val u=.center :=
      (zeroComponent_constant B.G B.c hu _ (best B hn hm e)).symm.trans (source e ▸ atCenter e he)
    apply bank_mem hn S pins fallback he (bit e)
    rw [source,PortPrices.centerBank_of_crossing hn hm S fallback _ cross adj hu hz col
      (by rw [B.one]; decide) pinCenter,eq]
  intro f mf a b mid
  have owns := l.midpoint_owner f mf ((zeroComponent_constant B.G B.c v.a.property f mf).symm.trans mid)
  rw [redPath] at owns
  change Sum.inl a=r.dst ∨ Sum.inl a=r.src at owns
  rcases owns with dst|src
  · exact add h v.left v.b.property v.dst_out cr dst.symm
  · exact add l v.entered.symm v.a.property v.src_out cl src.symm

private def off : Site n m → Bool
  | .center => false
  | _ => true

private theorem off_eq (s : Site n m) : off s=true ↔ s≠.center := by cases s <;> simp [off]

private def readHit {c : Fin G.nE→ℕ} (v : Fin G.nV) (f : Pinned G)
    (min : f∈minimizers G c) (core : CoreSite (f.val v)) (ne : f.val v≠.center) : FrozenSiteQuery.Result c v := by
  cases eq : f.val v with
  | center => exact False.elim (ne eq)
  | midpoint a b => exact .midpoint a b ⟨f,min,eq⟩
  | left a => exact False.elim (by rw [eq] at core; cases core)
  | right b => exact False.elim (by rw [eq] at core; cases core)

def measured (B : Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (nonempty : B.cut≠[]) (U : Component B.G B.c) (pins : Fin B.G.nE→Pinned B.G)
    (source : ∀e,pins e=PortPrices.pin hn hm B.c e) (fallback : Terminal n m) :
    Work (FrozenSiteQuery.Result B.c U.minVertex) := by
  let es := PortBudget.edges B.G U.val
  let x := U.minVertex
  let core := fun f hf => B.core f hf x U.minVertex_spec.1
  match h : es.find? (fun e => off ((pins e).val x)) with
  | some e =>
    have min : pins e∈minimizers B.G B.c := by rw [source]; exact best B hn hm e
    have hit := List.find?_some (p:=fun e => off ((pins e).val x)) h
    exact ⟨readHit x (pins e) min (core _ min) ((off_eq _).mp hit),0⟩
  | none =>
    have center e (he : e∈es) : (pins e).val x=.center :=
      Classical.byContradiction (fun bad => List.find?_eq_none.mp h e he ((off_eq _).mpr bad))
    exact FrozenSiteQuery.among hn hm B.c x (candidates hn U.val pins fallback es)
      (covered B hn hm conn nonempty x U.minVertex_spec.1 U.val U.minVertex_spec.2.symm pins source fallback center) core

theorem measured_work (B : Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (nonempty : B.cut≠[]) (U : Component B.G B.c) (pins : Fin B.G.nE→Pinned B.G)
    (source : ∀e,pins e=PortPrices.pin hn hm B.c e) (fallback : Terminal n m) :
    (measured B hn hm conn nonempty U pins source fallback).ops ≤
      2*(PortBudget.edges B.G U.val).length*(PositiveSweepWork.allowance (2+B.G.nV+B.G.nE)+1) := by
  unfold measured
  dsimp only
  split
  · exact Nat.zero_le _
  · rw [← candidate_length hn U.val pins fallback (PortBudget.edges B.G U.val)]
    apply FrozenSiteQuery.among_work hn hm B.c (fun e => (B.one e).le)

end Multiflow.DoubleClique.Island.Frozen.IncidentSites
