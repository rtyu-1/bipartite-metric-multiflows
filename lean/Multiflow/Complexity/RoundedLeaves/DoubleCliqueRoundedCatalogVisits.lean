import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenCatalog
import Multiflow.Complexity.Arithmetic.DoubleCliqueSelectorPriceVisits

/-! Price calls issued while building the frozen catalog: one per physical
edge, then the tested prefix of anchored candidates on each unresolved island. -/
namespace Multiflow.DoubleClique.Island.RoundedFrozenCatalog
open OptimizedPricing CutParity Frozen RecursiveInputRegisters EdgePriceQuery
open Frozen.IncidentSites (candidates)
open private off from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenIncidentSites
open private measured fromPins from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenCatalog
open private RoundedSiteQuery.probe RoundedSiteQuery.priced RoundedSiteQuery.scan from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSiteQuery
variable {n m : ℕ} {G : Network n m}

inductive Visit (G : Network n m) where
  | edge (slot : Fin G.nE)
  | anchor (vertex : Fin G.nV) (red : Fin n)

def Visit.query (c : Fin G.nE→ℕ) : Visit G → SelectorPriceVisits.Query n m
  | .edge e => ⟨G, EdgePriceQuery.probe c e⟩
  | .anchor v a => ⟨AnchorQuery.network G [(v,.inl a)], AnchorQuery.capacity c [(v,.inl a)]⟩

theorem Visit.direct (c : Fin G.nE→ℕ) (u : Visit G) : DirectProbe G c (u.query c).1 (u.query c).2 := by
  cases u with
  | edge e => exact .edge e
  | anchor v a => exact .anchor (v,.inl a)

def Visit.charge (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : Visit G) : ℕ :=
  let q := u.query c
  (RoundedScalar.report (G:=q.1) hn hm q.2).ops+(match u with | .edge _ => 0 | .anchor _ _ => 1)

private def anchorPrefix (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (v : Fin G.nV) : List (Fin n) → List (Visit G)
  | [] => []
  | a::xs => .anchor v a :: (match (RoundedSiteQuery.probe hn hm c v a).value with
    | some _ => [] | none => anchorPrefix hn hm c v xs)

private theorem probe_charge (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (v : Fin G.nV) (a : Fin n) :
    (RoundedSiteQuery.probe hn hm c v a).ops = (Visit.anchor v a).charge hn hm c := by
  unfold RoundedSiteQuery.probe
  dsimp only
  split <;> rfl

private theorem prefix_charge (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (v : Fin G.nV) (xs : List (Fin n)) :
    (RoundedSiteQuery.scan hn hm c v xs).ops = ((anchorPrefix hn hm c v xs).map (Visit.charge hn hm c)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hit : (RoundedSiteQuery.probe hn hm c v a).value <;>
      simp [RoundedSiteQuery.scan,anchorPrefix,hit,probe_charge,ih]

private def onIsland (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (pins : Fin B.G.nE→Pinned B.G)
    (fallback : Terminal n m) (U : Component B.G B.c) : List (Visit B.G) :=
  let es := PortBudget.edges B.G U.val
  match es.find? (fun e => off ((pins e).val U.minVertex)) with
  | some _ => []
  | none => anchorPrefix hn hm B.c U.minVertex (candidates hn U.val pins fallback es)

private theorem measured_charge (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (live : B.cut≠[]) (U : Component B.G B.c) (pins : Fin B.G.nE→Pinned B.G)
    (source : ∀ e,pins e∈minimizers B.G (EdgePriceQuery.probe B.c e)) (fallback : Terminal n m) :
    (measured B hn hm conn live U pins source fallback).ops=
      ((onIsland B hn hm pins fallback U).map (Visit.charge hn hm B.c)).sum := by
  unfold measured onIsland
  dsimp only
  split
  · rename_i e hit
    conv_rhs => rw [hit]
    rfl
  · rename_i miss
    conv_rhs => rw [miss]
    unfold RoundedSiteQuery.among
    dsimp only
    split <;> exact prefix_charge ..

private def pins (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (e : Fin B.G.nE) :=
  (RoundedPositiveCalls.labels (G:=B.G) hn hm (EdgePriceQuery.probe B.c e)).value

def visits (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B) (live : B.cut≠[]) (fallback : Terminal n m) :
    List (Visit B.G) :=
  let I := (prepare B hn hm conn live fallback).index
  ((List.finRange B.G.nE).map Visit.edge) ++ (List.finRange I.ids.length).flatMap
    (fun i => onIsland B hn hm (pins B hn hm) fallback (I.equiv i))

def queries (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B) (live : B.cut≠[]) (fallback : Terminal n m) :
    List (SelectorPriceVisits.Query n m) :=
  (visits B hn hm conn live fallback).map (Visit.query B.c)

theorem queries_direct (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B) (live : B.cut≠[]) (fallback : Terminal n m)
    (q : SelectorPriceVisits.Query n m) (mem : q∈queries B hn hm conn live fallback) : DirectProbe B.G B.c q.1 q.2 := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  exact Visit.direct B.c u

private theorem sum_finRange {r : ℕ} (f : Fin r→ℕ) : ((List.finRange r).map f).sum=∑ i,f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

private theorem flat_sum {α β} (xs : List α) (f : α→List β) (g : β→ℕ) :
    ((xs.flatMap f).map g).sum=(xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

/-- All charged optimizer calls of this concrete catalog, including misses
preceding a successful anchor, with one comparison per tested anchor. -/
theorem prepare_charge (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B) (live : B.cut≠[]) (fallback : Terminal n m) :
    let C := prepare B hn hm conn live fallback
    C.edgeOps+C.siteOps=((visits B hn hm conn live fallback).map (Visit.charge hn hm B.c)).sum := by
  unfold visits
  dsimp only
  rw [List.map_append,List.sum_append, List.map_map, flat_sum, sum_finRange, sum_finRange]
  congr 1
  · unfold prepare fromPins
    dsimp only
    apply Finset.sum_congr rfl
    intro e _
    rw [Vector.getElem_ofFn]
    rfl
  · unfold prepare fromPins
    dsimp only
    apply Finset.sum_congr rfl
    intro i _
    rw [Vector.getElem_ofFn]
    simp only [Vector.getElem_ofFn,Fin.eta,pins]
    exact measured_charge ..

end Multiflow.DoubleClique.Island.RoundedFrozenCatalog
