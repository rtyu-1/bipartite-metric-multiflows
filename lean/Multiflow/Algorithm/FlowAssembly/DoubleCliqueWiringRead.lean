import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadIndex
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWiringReadCuts
import Multiflow.Algorithm.PathRecovery.DoubleCliqueEraseRoute
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock

/-! Project each switch walk to its old physical edges, erase closed
excursions, then cut at transit terminals. The surviving external edge IDs
are an ordered sublist of the original child route. -/
namespace Multiflow.DoubleClique.FourValent.Wiring

open Island
open private eraseSteps from Multiflow.Algorithm.PathRecovery.DoubleCliqueEraseRoute
variable {n m : ℕ} {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ}
variable (D : Wiring G H c d)

private def decoded (C : Decoder D) (q : Route H) :
    {rs : List (Route G) //
      (((rs.flatMap Route.steps).map (fun z => D.external z.1)).Sublist (q.steps.map Prod.fst)) ∧
      dist q.src q.dst ≤ packetReward rs ∧
      ∀ e, packetHits rs e ≤ if q.uses (D.external e) then 1 else 0} := by
  let xs := D.downSteps C q.steps
  have walk : G.WalksTo (G.terminal q.src) xs (G.terminal q.dst) := by
    simpa only [D.pin] using D.downSteps_walk C q.walksTo
  let erased := eraseSteps xs walk
  let parts := Sewing.cutRoutes q.src q.dst erased.val erased.property.1 erased.property.2.1
  have retain := (erased.property.2.2.map (fun z => D.external z.1)).trans (D.downSteps_edges C q.steps)
  refine ⟨parts.val, parts.property.1.symm ▸ retain, parts.property.2,?_⟩
  intro e
  change ((parts.val.flatMap Route.steps).map Prod.fst).count e ≤ _
  rw [parts.property.1]
  by_cases used : e ∈ erased.val.map Prod.fst
  · obtain ⟨z,step,eq⟩ := List.mem_map.mp used
    have old : D.external e ∈ q.steps.map Prod.fst :=
      retain.subset (List.mem_map.mpr ⟨z,step,congrArg D.external eq⟩)
    have simple := edges_nodup erased.val erased.property.1 erased.property.2.1
    simpa only [Route.uses, List.contains_iff_mem.mpr old, if_true] using
      List.nodup_iff_count_le_one.mp simple e
  · simp [List.count_eq_zero_of_not_mem used]

/-- Read a single physical route using an already constructed edge decoder. -/
def readPacketWith (C : Decoder D) (q : Route H) : List (Route G) := (decoded D C q).val

theorem readPacketWith_sublist (C : Decoder D) (q : Route H) :
    (((D.readPacketWith C q).flatMap Route.steps).map (fun z => D.external z.1)).Sublist
      (q.steps.map Prod.fst) := (decoded D C q).property.1

theorem readPacketWith_reward (C : Decoder D) (q : Route H) :
    dist q.src q.dst ≤ packetReward (D.readPacketWith C q) := (decoded D C q).property.2.1

theorem readPacketWith_hits (C : Decoder D) (q : Route H) (e : Fin G.nE) :
    packetHits (D.readPacketWith C q) e ≤ if q.uses (D.external e) then 1 else 0 :=
  (decoded D C q).property.2.2 e

/-- The generic decoder table can be shared across all input rows. -/
def readPacket : Route H → List (Route G) := D.readPacketWith D.decoder

theorem readPacket_sublist (q : Route H) :
    (((D.readPacket q).flatMap Route.steps).map (fun z => D.external z.1)).Sublist
      (q.steps.map Prod.fst) := D.readPacketWith_sublist D.decoder q

theorem readPacket_reward (q : Route H) :
    dist q.src q.dst ≤ packetReward (D.readPacket q) := D.readPacketWith_reward D.decoder q

theorem readPacket_hits (q : Route H) (e : Fin G.nE) :
    packetHits (D.readPacket q) e ≤ if q.uses (D.external e) then 1 else 0 :=
  D.readPacketWith_hits D.decoder q e

end Multiflow.DoubleClique.FourValent.Wiring
