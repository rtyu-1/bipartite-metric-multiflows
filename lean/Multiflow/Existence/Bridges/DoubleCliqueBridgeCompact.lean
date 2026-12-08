import Multiflow.Existence.Reassembly.DoubleCliqueComponentSlice
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeStep

/-! Discarding isolated ordinary vertices restores four-valence on a tagged
bridge child. Positive edge slots and all true terminals survive, so the
recursive call has strictly less ordinary mass even after compaction. -/
namespace Multiflow.DoubleClique.Island.BridgeRouting
open BridgeRepair GateQuery EdgePriceQuery BridgeSew
variable {n m : ℕ} {G : Network n m}

private theorem degree_pos_of_incident {c : Fin G.nE → ℕ} (e : Fin G.nE) (pos : 0<c e)
    (v : Fin G.nV) (incident : (G.edge e).1=v ∨ (G.edge e).2=v) : 0<degree G c v := by
  unfold degree
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (f := fun j => (if (G.edge j).1=v then c j else 0) + (if (G.edge j).2=v then c j else 0))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
  rcases incident with h|h <;> simp [h] <;> omega

/-- Remove every isolated ordinary vertex of a unit-capacity graph whose
other ordinary degrees are four. A grid optimum on the compact graph lifts
to the original physical graph without increasing ordinary mass. -/
theorem compact_zero_four (hn : 0<n) (hm : 0<m) (k : ℕ) (hk : 0<k) (c : Fin G.nE → ℕ)
    (unit : ∀ e, c e ≤ 1) (degrees : ∀ v, CutParity.Ordinary G v → degree G c v=0 ∨ degree G c v=4) :
    ∃ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d ∧
      ordinaryMass H d ≤ ordinaryMass G c ∧ (GridOpt H d k → GridOpt G c k) := by
  classical
  let live (v : Fin G.nV) : Prop := (∃ t, v=G.terminal t) ∨ 0<degree G c v
  let S : ComponentSlice G :=
    ⟨Finset.univ.filter live, fun t => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨t,rfl⟩⟩,
      Sum.inl ⟨0,hn⟩⟩
  have mem (v : Fin G.nV) : v ∈ S.vertices ↔ live v := by simp [S]
  have masks : S.mask c = c := by
    funext e
    by_cases z : c e=0
    · simp [ComponentSlice.mask,z]
    · have p : 0<c e := Nat.pos_of_ne_zero z
      have keep : S.keep e :=
        ⟨(mem _).mpr (.inr (degree_pos_of_incident e p _ (.inl rfl))),
         (mem _).mpr (.inr (degree_pos_of_incident e p _ (.inr rfl)))⟩
      simp [ComponentSlice.mask,keep]
  refine ⟨S.network,S.mask c,⟨?_,?_⟩,S.mass_le c,?_⟩
  · intro e
    simpa only [masks] using unit e
  · intro v ord
    obtain ⟨u,rfl⟩ := S.num.surjective v
    have orig := (S.ordinary_at u).mp ord
    have pos : 0<degree G c u.val := ((mem u.val).mp u.property).resolve_left
      (fun ⟨t,eq⟩ => orig t eq)
    rw [S.degree_at,masks]
    rcases degrees _ orig with z|four
    · omega
    · exact four
  · intro child
    simpa only [masks] using S.grid_mask hk c (pinned_minmax S.network hn hm) child

/-- The single-bridge recursive hypothesis is needed only for normalized
unit-four graphs of smaller ordinary mass. Every tagged child satisfies
this measure after its isolated discarded-shore vertices are removed. -/
theorem recursive_step_unit_four (hn : 2≤n) (hm : 2≤m) (stock : Fin G.nE → ℕ)
    (normal : UnitFour G stock) (nd : NoSleeves.NoDirect stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (one : ∀ j, stock j=1)
    (conn : NoSleeves.Connected stock) (e : Fin G.nE) (ord : IsOrdinaryEdge G e)
    (side : Fin G.nV → Bool) (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2)
    (oracle : (H : Network n m) → (Fin H.nE → ℕ) → ℕ) (correct : ∀ H, ExactValue H (oracle H))
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (recur : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
      ordinaryMass H d < ordinaryMass G stock → GridOpt H d 2)
    (first : Bool) : GridOpt G stock 2 := by
  have even : InnerEuler G stock := fun v h => by rw [normal.2 v h]; decide
  apply recursive_step_tagged hn hm stock nd even single one conn e ord side sep closed oracle correct red blue _ first
  intro g t
  let w := gateVertex e g
  let v := gateVertex e (!g)
  let d := capacity stock e side w t
  have join : G.Joins e v w := by cases g <;> simp [v,w,gateVertex,Network.Joins]
  have across : side v ≠ side w := by cases g <;> simp [v,w,gateVertex,sep,sep.symm]
  have unit (j : Fin (child G w t).nE) : d j ≤ 1 := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [d, capacity, Fin.addCases_left, one]
      split <;> decide
    · simp [d,capacity]
  have degrees (x : Fin (child G w t).nV) (ox : CutParity.Ordinary (child G w t) x) :
      degree (child G w t) d x=0 ∨ degree (child G w t) d x=4 := by
    rw [child_degree stock e v w t join (one e) side across closed x ox, normal.2 x ox]
    split <;> simp
  obtain ⟨H,cap,norm,size,lift⟩ := compact_zero_four (by omega : 0<n) (by omega : 0<m) 2
    (by decide) d unit degrees
  exact lift (recur H cap norm (size.trans_lt (child_smaller stock e w t (one e) ord side)))

end Multiflow.DoubleClique.Island.BridgeRouting
