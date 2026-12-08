import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecovery
import Multiflow.Model.Duality.DoubleCliquePrice

/-! Recover a whole local stock, conserving the load of each individual copy,
including the marginal of each boundary arm. Integral packets keep the
same endpoint labels as the actual routes used by the stock. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Sewing
variable {n m p q : ℕ} {G : Network n m} {U : Finset (Fin G.nV)}
  {label : Fin G.nE → Bool → Terminal p q}

noncomputable def segmentOf (r : Route (localNetwork G U label)) : Segment G U :=
  (recover_route G U label r).choose

theorem segmentOf_spec (r : Route (localNetwork G U label)) :
    label (segmentOf r).first.edge (segmentOf r).first.bit = r.src ∧
    label (segmentOf r).last.edge (segmentOf r).last.bit = r.dst ∧
    r.steps.map Prod.fst = (segmentOf r).keys.map (copyId G) :=
  (recover_route G U label r).choose_spec

theorem segmentOf_count (r : Route (localNetwork G U label)) (z : Copies G) :
    (segmentOf r).keys.count z = if r.uses (copyId G z) then 1 else 0 := by
  have map_count (xs : List (Copies G)) :
      (xs.map (copyId G)).count (copyId G z) = xs.count z := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [List.count_cons,ih,beq_iff_eq]
  rw [← map_count, ← (segmentOf_spec r).2.2,
    List.count_eq_of_nodup (edges_nodup _ r.walksTo r.simple)]
  simp [Route.uses,List.contains_iff_mem]

def Segment.armCount (P : Segment G U) (z : Copies G) : ℕ :=
  [P.first.key,P.last.key].count z

theorem Segment.count_at_boundary (P : Segment G U) (z : Copies G)
    (hz : ¬ ((G.edge z.1).1 ∈ U ∧ (G.edge z.1).2 ∈ U)) :
    P.keys.count z = P.armCount z := by
  have zero : P.core.keys.count z = 0 :=
    List.count_eq_zero.mpr (fun h => hz (P.core.internal_key z h))
  simp [Segment.keys,Segment.armCount,List.count_cons,List.count_append,zero]

/-- Weighted occurrences in the native physical records equal the load in
the pooled local stock, for every physical edge and each copy separately. -/
theorem recovered_load (F : Stock (localNetwork G U label)) (z : Copies G) :
    (F.map fun a => ((segmentOf a.1).keys.count z : ℝ) * a.2).sum =
      load F (copyId G z) := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    simp only [load,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,segmentOf_count]
    split <;> simp_all [load]

theorem recovered_arm_load (F : Stock (localNetwork G U label)) (z : Copies G)
    (hz : ¬ ((G.edge z.1).1 ∈ U ∧ (G.edge z.1).2 ∈ U)) :
    (F.map fun a => ((segmentOf a.1).armCount z : ℝ) * a.2).sum =
      load F (copyId G z) := by
  simpa only [Segment.count_at_boundary _ z hz] using recovered_load F z

/-- A single packet list recovers every physical load at once. The provenance
condition also carries the two actual endpoint labels and positive mass. -/
theorem grid_segments {k : ℕ} (hk : 0 < k) (F : Stock (localNetwork G U label))
    (grid : OnGrid k F) : ∃ P : List (Segment G U),
      (∀ s ∈ P, ∃ r w, (r,w) ∈ F ∧ 0 < w ∧ segmentOf r = s) ∧
      (∀ z : Copies G, (((P.map fun s => s.keys.count z).sum : ℕ) : ℝ) =
        k * load F (copyId G z)) ∧
      (∀ z : Copies G, ¬ ((G.edge z.1).1 ∈ U ∧ (G.edge z.1).2 ∈ U) →
        (((P.map fun s => s.armCount z).sum : ℕ) : ℝ) = k * load F (copyId G z)) := by
  obtain ⟨R,support,test⟩ := copies_of_onGrid hk F grid
  refine ⟨R.map segmentOf,?_,?_⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    obtain ⟨w,hw,pos⟩ := support _ hr
    exact ⟨r,w,hw,pos,rfl⟩
  · have loads (z : Copies G) :
        ((((R.map segmentOf).map fun s => s.keys.count z).sum : ℕ) : ℝ) =
          k * load F (copyId G z) := by
      have h := test (fun r => ((segmentOf r).keys.count z : ℝ))
      rw [← recovered_load F z]
      simpa [List.map_map,Function.comp_def,mul_comm] using h
    exact ⟨loads,fun z hz => by simpa only [Segment.count_at_boundary _ z hz] using loads z⟩

end Multiflow.DoubleClique.CutParity.Recovery
