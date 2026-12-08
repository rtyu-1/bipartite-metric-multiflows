import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBlocks
import Multiflow.Algorithm.Certificates.DoubleCliqueOutputCheck

/-! Index each accepted local path occurrence by its submitted row and
copy position. Rebase these same entries to their physical component,
preserving their capacities, tight stubs and endpoint classifications. -/
namespace Multiflow.DoubleClique.Island.Frozen

open CutParity CutParity.Restriction CutParity.Recovery LocalStocks PortGeometry GeneratorAssembly
open private rebase_class from Multiflow.Algorithm.FlowAssembly.DoubleCliqueRoutedStocks

variable {n m : ℕ} {B : Instance n m} {U : Component B.G B.c} {fallback : Terminal n m}
variable {G : Network n m}

/-- One list entry per unit, in the order of the submitted rows. -/
def unitRows (ps : Counts G) : Counts G :=
  ps.flatMap fun z => List.replicate z.2 (z.1,1)

private theorem unitRows_load (ps : Counts G) (e : Fin G.nE) :
    RawPaths.loadUnits (unitRows ps) e = RawPaths.loadUnits ps e := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    simp only [unitRows,List.flatMap_cons,RawPaths.loadUnits,List.map_append,List.sum_append,
      List.map_replicate,List.sum_replicate,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : z.1.uses e = true <;> simp [h,ih]

private theorem unitRows_reward (ps : Counts G) :
    RawPaths.rewardUnits (unitRows ps) = RawPaths.rewardUnits ps := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    simp only [unitRows,List.flatMap_cons,RawPaths.rewardUnits,List.map_append,List.sum_append,
      List.map_replicate,List.sum_replicate,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp [Nat.mul_comm]

private theorem unitRows_opt {ps : Counts G} {c : Fin G.nE → ℕ}
    (opt : Optimal G c (interpret 1 ps)) : Optimal G c (interpret 1 (unitRows ps)) := by
  exact ⟨⟨nonneg_interpret _ _,fun e => by simpa only [RawPaths.load_interpret,unitRows_load] using opt.1.2 e⟩,
    fun A h => by simpa only [RawPaths.value_interpret,unitRows_reward] using opt.2 A h⟩

private theorem weight_one (ps : Counts G) (z) (hz : z ∈ interpret 1 (unitRows ps)) : z.2 = 1 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  obtain ⟨r,_,copy⟩ := List.mem_flatMap.mp hp
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp copy
  norm_num

namespace Block

/-- Reindex by the equality of the actual component vertex sets; order,
multiplicities and routes are the ones in the input. -/
noncomputable def copies (T : Block B U fallback) (ps : Counts T.graph) :
    Counts (localNetwork B.G U.val T.label) :=
  T.vertices.symm ▸ unitRows ps

private theorem copy_data (T : Block B U fallback) (dual : PinnedDuality B.G)
    (ps : Counts T.graph) (opt : Optimal T.graph T.caps (interpret 1 ps)) :
    let F := interpret 1 (T.copies ps)
    let C := shareCap B.G B.c U.val T.label (pricedSleeve B.c) (fun _ => 1/2)
    (∀ z ∈ F, z.2 = 1) ∧ (∀ j, load F j ≤ C j) ∧
    (∀ j s, physicalStub B.G U.val T.label j = some s → load F j = C j) ∧
    (∀ z ∈ F, SegmentClass B.c (baseVertex_eq U ▸ segmentOf z.1)) := by
  obtain ⟨s,hs⟩ := U
  obtain ⟨v,ord,eq,p,q,label,site,shape⟩ := T
  dsimp only at eq
  subst s
  let t : Block B ⟨_,hs⟩ fallback := ⟨v,ord,rfl,p,q,label,site,shape⟩
  let F := interpret 1 (unitRows ps)
  have best := unitRows_opt opt
  have top := t.optimal_target dual F best
  obtain ⟨full,cls⟩ := t.paid dual _ F best.1.1 best.1.2 top.ge
  simp only [shareCap_half]
  refine ⟨weight_one ps,best.1.2,full,fun z hz => ?_⟩
  exact rebase_class (baseVertex_eq ⟨_,hs⟩) (baseVertex_ordinary _) (segmentOf z.1)
    (cls z hz (by rw [weight_one ps z hz]; norm_num))

end Block

variable (B) (T : (U : Component B.G B.c) → Block B U fallback)
variable (ps : (U : Component B.G B.c) → Counts (T U).graph)

/-- The exact submitted local counts expanded as physical unit records. -/
noncomputable def records : LocalStocks B.G B.c :=
  ⟨fun U => (T U).p,fun U => (T U).q,fun U => (T U).label,fun U => interpret 1 ((T U).copies (ps U))⟩

theorem records_valid (dual : PinnedDuality B.G) (best : ∀ U, Optimal (T U).graph (T U).caps (interpret 1 (ps U))) :
    let D := records B T ps
    D.Atomic ∧ D.Saturated (pricedSleeve B.c) (fun _ => 1/2) ∧
      ∀ i : D.Record, SegmentClass B.c (D.islandSegment i) := by
  let D := records B T ps
  have h := fun U => (T U).copy_data dual (ps U) (best U)
  refine ⟨?_,⟨fun U => nonneg_interpret _ _,fun U => (h U).2.1,?_⟩,?_⟩
  · rintro ⟨U,i⟩
    exact congrArg (fun w : ℝ => w / 2) ((h U).1 _ (List.get_mem _ i))
  · intro U s
    exact Finset.sum_congr rfl (fun j hj => (h U).2.2.1 j s (Finset.mem_filter.mp hj).2)
  · rintro ⟨U,i⟩
    exact (h U).2.2.2 _ (List.get_mem _ _)

structure Report (G : Network n m) where
  rows : List RawPaths.Record
  denominator : ℕ
  prices : Fin G.nE → ℕ

def Report.check (c : Fin G.nE → ℕ) (r : Report G) :=
  OutputCheck.check G c 1 r.rows r.denominator r.prices

def Report.counts (r : Report G) : Counts G := (RawPaths.parse G r.rows).getD []

theorem Report.accepted (c : Fin G.nE → ℕ) (r : Report G) (ok : r.check c = true) :
    RawPaths.parse G r.rows = some r.counts ∧ Optimal G c (interpret 1 r.counts) := by
  obtain ⟨ps,parse,opt,_⟩ := OutputCheck.check_sound _ _ _ _ _ _ ok
  simpa [Report.counts,parse] using And.intro parse opt

end Multiflow.DoubleClique.Island.Frozen
