import Multiflow.Existence.Bridges.DoubleCliqueBridgeTagOptimum
import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreExtract
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeTagCopies
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! Retain the two terminal-to-gate half paths of a solved one-arm child.
Relabeling its single temporary edge into the corresponding tagged bank lets
the existing physical extraction read exactly the same route records. -/
namespace Multiflow.DoubleClique.Island.BridgeRepair
open Sewing BridgeSew CornerPackets
variable {n m : ℕ} {G : Network n m}

private def embed {k : ℕ} (j : Fin 4) : Fin (k+1) → Fin (k+4) :=
  Fin.addCases (fun e => e.castAdd 4) (fun _ => j.natAdd k)

private theorem embed_inj {k : ℕ} (i : Fin 4) : Function.Injective (embed (k:=k) i) := by
  intro x y
  refine Fin.addCases (fun a => ?_) (fun a => ?_) x <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) y <;>
    simp only [embed, Fin.addCases_left, Fin.addCases_right]
  · intro h; exact congrArg (Fin.castAdd 1) (Fin.castAdd_injective _ _ h)
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro _; simp [Subsingleton.elim a b]

variable (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) (g col : Bool)
local notation "H" => child G (gateVertex e g) (tagRoot red blue g col)
local notation "J" => tagNetwork e red blue
local notation "ι" => embed (k:=G.nE) (tagIndex g col)

private theorem embed_edge (j : Fin (H).nE) : (J).edge (ι j) = (H).edge j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [embed,tagNetwork,child]
  · simp [embed,tagNetwork,child,cornerTag_pair]

private def liftStep (s : Fin (H).nE × Fin (H).nV) : Fin (J).nE × Fin (J).nV := (ι s.1,s.2)

private theorem lift_walk (xs : List (Fin (H).nE × Fin (H).nV)) (u v : Fin (H).nV)
    (h : (H).WalksTo u xs v) : (J).WalksTo u (xs.map (liftStep e red blue g col)) v := by
  induction xs generalizing u with
  | nil => exact h
  | cons x xs ih =>
    change (J).Joins (ι x.1) u x.2 ∧ _
    exact ⟨by simpa only [Network.Joins,embed_edge] using h.1, ih _ h.2⟩

private def liftRoute (p : Route H) : Route J where
  src := p.src
  dst := p.dst
  distinct := p.distinct
  steps := p.steps.map (liftStep e red blue g col)
  walksTo := lift_walk e red blue g col _ _ _ p.walksTo
  simple := by simpa [liftStep,List.map_map,Function.comp_def] using p.simple
  interior := by simpa [liftStep,List.map_map,Function.comp_def] using p.interior

private theorem use_lift (p : Route H) (j : Fin (J).nE) :
    (liftRoute e red blue g col p).uses j = true ↔ ∃ s ∈ p.steps.map Prod.fst, ι s = j := by
  simp only [Route.uses,List.contains_iff_mem, liftRoute, List.map_map, List.mem_map]
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z.1,⟨z,hz,rfl⟩,h⟩
  · rintro ⟨s,⟨z,hz,rfl⟩,h⟩
    exact ⟨z,hz,h⟩

private theorem use_embed (p : Route H) (j : Fin (H).nE) :
    (liftRoute e red blue g col p).uses (ι j) = p.uses j := by
  apply Bool.eq_iff_iff.mpr
  rw [use_lift]
  simp [Route.uses,List.contains_iff_mem,(embed_inj (k:=G.nE) (tagIndex g col)).eq_iff]

private theorem uniqueTag (p : Route H) (i : Fin 4)
    (used : (liftRoute e red blue g col p).uses (i.natAdd G.nE) = true) : i=tagIndex g col := by
  obtain ⟨s,_,eq⟩ := (use_lift e red blue g col p _).mp used
  revert eq
  refine Fin.addCases (fun j => ?_) (fun j => ?_) s <;> intro h
  · have z := congrArg Fin.val h
    simp [embed] at z
    omega
  · have z := congrArg Fin.val h
    simp [embed] at z
    exact Fin.ext z.symm

/-- Adding the tag increases the terminal ceiling of its shore by one. -/
theorem one_arm_ceiling (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool)
    (w : Fin G.nV) (ow : CutParity.Ordinary G w) (t : Terminal n m) :
    terminalCeiling (child G w t) (capacity c e side w t) =
      terminalCeiling G (shoreCapacity G c e side (side w)) + 1 := by
  classical
  have deg (s : Terminal n m) : degree (child G w t) (capacity c e side w t) (G.terminal s) =
      degree G (shoreCapacity G c e side (side w)) (G.terminal s) + (if t=s then 1 else 0) := by
    unfold degree
    change (∑ j : Fin (G.nE+1), _) = _
    rw [Fin.sum_univ_add]
    simp only [old_capacity,child,Fin.addCases_left,Fin.sum_univ_one,Fin.addCases_right,capacity]
    simp [ow s, G.terminal_injective.eq_iff]
    apply Finset.sum_congr rfl
    intro j _
    have eq := old_capacity c e side w t j
    simp only [capacity,Fin.addCases_left] at eq
    rw [eq]
  unfold terminalCeiling
  change (∑ s : Terminal n m, (degree (child G w t) (capacity c e side w t) (G.terminal s) : ℝ)) = _
  simp_rw [deg]
  simp [Finset.sum_add_distrib]

/-- A half-grid optimum of the one-arm child supplies two physical walks to
the gate and plain routes on the original shore. -/
theorem shore_of_optimum (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c)
    (side : Fin G.nV → Bool) (ow : CutParity.Ordinary G (gateVertex e g))
    (even : InnerEuler H (capacity c e side (gateVertex e g) (tagRoot red blue g col)))
    (centerMin : SaturatedCenter.pin G ∈ minimizers G (shoreCapacity G c e side (side (gateVertex e g))))
    (free : ¬ ∃ f ∈ minimizers G (shoreCapacity G c e side (side (gateVertex e g))),
      f.val (gateVertex e g) = natural (tagRoot red blue g col)) (dual : PinnedDuality H)
    (F : Stock H) (opt : Optimal H (capacity c e side (gateVertex e g) (tagRoot red blue g col)) F)
    (grid : OnGrid 2 F) :
    Nonempty (ShoreData G (shoreCapacity G c e side (side (gateVertex e g))) (gateVertex e g)
      (tagRoot red blue g col)) := by
  let t := tagRoot red blue g col
  let w := gateVertex e g
  let d := capacity c e side w t
  have ceiling := one_arm_ceiling c e side w ow t
  have valueEq := tagged_value c nd e side w ow t even centerMin free dual F opt
  have saturated := (ceiling_iff_saturated opt.1).mp (valueEq.trans ceiling.symm)
  obtain ⟨P,far,budget,full,count⟩ := saturated_tag_copies d F opt.1 grid saturated
  let lift := liftRoute e red blue g col
  have counts (j : Fin (H).nE) :
      ((P.map lift).filter (fun p => p.uses (ι j))).length = (P.filter (fun p => p.uses j)).length := by
    simp [List.filter_map, Function.comp_def,lift,use_embed]
    rfl
  apply of_bank_copies e red blue g col _ (P.map lift)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact far q hq
  · intro p hp i used
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact uniqueTag e red blue g col q i used
  · let j := (0 : Fin 1).natAdd G.nE
    have one := full j t (Or.inr (by simp [j,child,t,w]))
    have h := counts j
    simp only [embed,Fin.addCases_right,j] at h
    rw [h]
    simpa only [j,d,capacity,Fin.addCases_right] using one
  · intro j
    have h := counts (j.castAdd 1)
    simp only [embed,Fin.addCases_left] at h
    rw [h]
    simpa only [d,old_capacity] using budget (j.castAdd 1)
  · simpa only [List.length_map] using count.trans ceiling


/-- Extract the shore records for an arbitrary nontight tag chosen by the
algorithm, with the parity and decreasing-size obligations of this call. -/
theorem child_certificate (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (nd : NoSleeves.NoDirect c) (eu : InnerEuler G c) (single : minimizers G c = {SaturatedCenter.pin G})
    (e : Fin G.nE) (unit : c e=1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2)
    (g : Bool) (t : Terminal n m)
    (free : ¬ ∃ f ∈ minimizers G (shoreCapacity G c e side (side (gateVertex e g))),
      f.val (gateVertex e g) = natural t) :
    let w := gateVertex e g
    let S := child G w t
    let d := capacity c e side w t
    InnerEuler S d ∧ ordinaryMass S d < ordinaryMass G c ∧
      (∀ F : Stock S, Optimal S d F → OnGrid 2 F →
        Nonempty (ShoreData G (shoreCapacity G c e side (side w)) w t)) := by
  dsimp only
  have endpoints : G.Joins e (gateVertex e (!g)) (gateVertex e g) := by
    cases g <;> simp [gateVertex,Network.Joins]
  have separate : side (gateVertex e (!g)) ≠ side (gateVertex e g) := by
    cases g <;> simp [gateVertex,across,Ne.symm across]
  have ow : CutParity.Ordinary G (gateVertex e g) := by
    cases g <;> simp only [gateVertex,if_false,if_true,Bool.false_eq_true] <;> first | exact ord.1 | exact ord.2
  have even := child_euler c eu e _ _ t endpoints unit side separate closed
  have dual := pinned_minmax (child G (gateVertex e g) t) hn hm
  have center := shore_center c nd eu single e unit ord side across closed (side (gateVertex e g))
  refine ⟨even,child_smaller c e _ t unit ord side,?_⟩
  cases t with
  | inl a =>
    intro F opt grid
    exact shore_of_optimum e (fun _ => a) (fun _ => ⟨0,hm⟩) g false c nd side ow even center free dual F opt grid
  | inr b =>
    intro F opt grid
    exact shore_of_optimum e (fun _ => ⟨0,hn⟩) (fun _ => b) g true c nd side ow even center free dual F opt grid

end Multiflow.DoubleClique.Island.BridgeRepair
