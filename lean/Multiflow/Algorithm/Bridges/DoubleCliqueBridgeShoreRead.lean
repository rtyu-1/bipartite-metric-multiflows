import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeStep
import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerCopyRead

/-! Extract the two half-unit arms and the unchanged routes from the typed
path-count output of a solved, singly tagged bridge shore. -/
namespace Multiflow.DoubleClique.Island.BridgeShoreRead

open Sewing CornerPackets BridgeSew BridgeRepair GeneratorAssembly RawPaths
open private hit_sum indicator_hit from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
open private symmetric split_sum const_score from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreExtract
open private singles copy_spec from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerCopyRead
open private embed liftRoute use_embed uniqueTag from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeChildData

variable {n m : ℕ} {G : Network n m}

/-- Split the supplied bank records and retain their two actual terminal-to-gate
walks, in the order of the tagged records in the child output. -/
def bank (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (g col : Bool) (c : Fin G.nE → ℕ) (Q : List (Route (tagNetwork e red blue)))
    (scores : ∀ p∈Q, score p = 2)
    (exclusive : ∀ p∈Q, ∀ i : Fin 4, p.uses (i.natAdd G.nE) = true → i=tagIndex g col)
    (doubleTag : (Q.filter (fun p => p.uses ((tagIndex g col).natAdd G.nE))).length = 2)
    (budget : ∀ j : Fin G.nE, (Q.filter (fun p => p.uses (j.castAdd 4))).length ≤ 2*c j)
    (count : (Q.length : ℝ) = terminalCeiling G c + 1) :
    ShoreData G c (gateVertex e g) (tagRoot red blue g col) := by
  let tagged (p : Route (tagNetwork e red blue)) := p.uses ((tagIndex g col).natAdd G.nE)
  let plain := Q.filter fun p => !tagged p
  let pair := Q.filter tagged
  have localMem {p} (hp : p∈plain) : p∈Q := (List.mem_filter.mp hp).1
  let R := singles (G:=G) (fun j => j.castAdd 4) plain (fun p hp => by
    have old (i : Fin 4) (used : i.natAdd G.nE ∈ p.steps.map Prod.fst) : False := by
      obtain rfl := exclusive p (localMem hp) i (List.contains_iff_mem.mpr used)
      have off : tagged p=false := (Bool.not_eq_true' _).mp (List.mem_filter.mp hp).2
      have on : tagged p=true := List.contains_iff_mem.mpr used
      simp [on] at off
    let walk := CornerWalkRead.plain p old
    let rows := CornerWalkRead.packet walk.val
    exact ⟨rows.val,fun j => (rows.property.1 j).trans_eq ((walk.property _).trans (indicator_hit p j)),rows.property.2⟩)
  have len : pair.length=2 := doubleTag
  let p := pair[0]'(by omega)
  let q := pair[1]'(by omega)
  have both : pair=[p,q] := by
    obtain ⟨a,b,eq⟩ := List.length_eq_two.mp len
    simp [p,q,eq]
  let pick (b : Bool) := if b then q else p
  have yes (b : Bool) : pick b ∈ Q ∧ tagged (pick b)=true := by
    apply (List.mem_filter (p:=tagged)).mp
    change pick b∈pair
    rw [both]
    cases b <;> simp [pick]
  let first := CornerWalkRead.strip (pick false) _ _ _ (cornerTag_pair e red blue g col)
    (yes false).2 (exclusive _ (yes false).1)
  let second := CornerWalkRead.strip (pick true) _ _ _ (cornerTag_pair e red blue g col)
    (yes true).2 (exclusive _ (yes true).1)
  let atSide (b : Bool) : CornerWalkRead.Arm (pick b) (tagRoot red blue g col) (gateVertex e g) := by
    cases b
    · exact first
    · exact second
  refine ⟨R.val,fun b => (atSide b).other,?_,fun b => (atSide b).walk,?_,?_⟩
  · intro b
    have h := scores _ (yes b).1
    change dist (pick b).src (pick b).dst=2 at h
    rcases (atSide b).ends with ⟨s,d⟩|⟨s,d⟩
    · rw [s,d] at h
      exact (symmetric _ _).trans h
    · rwa [s,d] at h
  · intro j
    have total := split_sum Q tagged (fun a => hit a (j.castAdd 4))
    change (plain.map _).sum + (pair.map _).sum = _ at total
    rw [both,hit_sum Q] at total
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at total
    rw [(atSide false).price,(atSide true).price,indicator_hit,indicator_hit]
    change bill R.val j+hit p (j.castAdd 4)+hit q (j.castAdd 4) ≤ _
    calc
      _ ≤ (plain.map (fun a => hit a (j.castAdd 4))).sum + hit p (j.castAdd 4) + hit q (j.castAdd 4) :=
        Nat.add_le_add_right (Nat.add_le_add_right (R.property.1 j) _) _
      _ = _ := (Nat.add_assoc ..).trans total
      _ ≤ _ := budget j
  · have size := List.length_eq_length_filter_add (l:=Q) tagged
    change Q.length=pair.length+plain.length at size
    have eq : (Q.length : ℝ) = 2 + (plain.length : ℝ) := by rw [len] at size; exact_mod_cast size
    have reward : 2*plain.length ≤ (R.val.map score).sum :=
      (const_score plain (fun p hp => scores _ (localMem hp))).symm.trans_le R.property.2
    have scoreR : 2*(plain.length : ℝ) ≤ ((R.val.map score).sum : ℕ) := by exact_mod_cast reward
    linarith

private theorem copy_data {H : Network n m} (d : Fin H.nE → ℕ) (ps : Counts H)
    (valid : Feasible H d (interpret 2 ps)) (sat : SaturatedPairing H d (interpret 2 ps)) :
    let P := CornerCopyRead.copies ps
    (∀ p∈P, score p=2) ∧
    (∀ j,(P.filter (fun p => p.uses j)).length ≤ 2*d j) ∧
    (∀ j t, (H.edge j).1=H.terminal t ∨ (H.edge j).2=H.terminal t →
      (P.filter (fun p => p.uses j)).length=2*d j) ∧ (P.length : ℝ)=terminalCeiling H d := by
  let P := CornerCopyRead.copies ps
  have data := copy_spec 2 (by decide) ps
  have far (p) (hp : p∈P) : score p=2 := by
    obtain ⟨w,mem,pos⟩ := data.1 p hp
    exact sat.2 _ mem pos
  have hits (j) : (((P.filter (fun p => p.uses j)).length : ℕ) : ℝ) = 2*load (interpret 2 ps) j := by
    rw [data.2.1,load_interpret]
    norm_num; ring
  refine ⟨far,fun j => ?_,fun j t incident => ?_,?_⟩
  · have h := (hits j).trans_le (mul_le_mul_of_nonneg_left (valid.2 j) (by norm_num))
    exact_mod_cast h
  · have eq := hits j
    rw [incident_full_of_terminalLoad valid t (sat.1 t) j incident] at eq
    exact_mod_cast eq
  · have eq : (((P.map score).sum : ℕ) : ℝ) = 2 * value (interpret 2 ps) := by
      rw [data.2.2,value_interpret]
      norm_num; ring
    rw [const_score P far,(ceiling_iff_saturated valid).mpr sat] at eq
    push_cast at eq
    linarith

variable (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) (g col : Bool)
local notation "H" => child G (gateVertex e g) (tagRoot red blue g col)
local notation "ι" => embed (k:=G.nE) (tagIndex g col)

/-- One-arm parity forces the tagged edge to carry two copies in the given
child table. The reader preserves their ordered terminal endpoints. -/
def fromSaturatedCounts (b : Fin G.nE→ℕ) (rows : Counts H)
    (fit : Feasible H (Fin.addCases b (fun _ : Fin 1 => 1)) (interpret 2 rows))
    (sat : SaturatedPairing H (Fin.addCases b (fun _ : Fin 1 => 1)) (interpret 2 rows))
    (ceiling : terminalCeiling H (Fin.addCases b (fun _ : Fin 1 => 1))=terminalCeiling G b+1) :
    ShoreData G b (gateVertex e g) (tagRoot red blue g col) := by
  let t := tagRoot red blue g col
  let w := gateVertex e g
  let d : Fin (H).nE → ℕ := Fin.addCases b (fun _ : Fin 1 => 1)
  let P := CornerCopyRead.copies rows
  obtain ⟨far,budget,full,count⟩ := copy_data d rows fit sat
  let lift := liftRoute e red blue g col
  have counts (j : Fin (H).nE) :
      ((P.map lift).filter (fun p => p.uses (ι j))).length = (P.filter (fun p => p.uses j)).length := by
    simp [List.filter_map, Function.comp_def,lift,use_embed]
  apply bank e red blue g col _ (P.map lift)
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
    simpa only [j,d,Fin.addCases_right] using one
  · intro j
    have h := counts (j.castAdd 1)
    simp only [embed,Fin.addCases_left] at h
    rw [h]
    simpa only [d,Fin.addCases_left] using budget (j.castAdd 1)
  · simpa only [List.length_map] using count.trans ceiling

def fromCounts (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c)
    (side : Fin G.nV → Bool) (ow : CutParity.Ordinary G (gateVertex e g))
    (even : InnerEuler H (capacity c e side (gateVertex e g) (tagRoot red blue g col)))
    (center : SaturatedCenter.pin G ∈ minimizers G (shoreCapacity G c e side (side (gateVertex e g))))
    (free : ¬ ∃ f ∈ minimizers G (shoreCapacity G c e side (side (gateVertex e g))),
      f.val (gateVertex e g) = natural (tagRoot red blue g col)) (dual : PinnedDuality H)
    (ans : {ps : Counts H // Optimal H (capacity c e side (gateVertex e g) (tagRoot red blue g col)) (interpret 2 ps)}) :
    ShoreData G (shoreCapacity G c e side (side (gateVertex e g))) (gateVertex e g) (tagRoot red blue g col) := by
  let t := tagRoot red blue g col
  let w := gateVertex e g
  let d := capacity c e side w t
  have ceiling := one_arm_ceiling c e side w ow t
  have valueEq := tagged_value c nd e side w ow t even center free dual _ ans.property
  have sat := (ceiling_iff_saturated ans.property.1).mp (valueEq.trans ceiling.symm)
  let owned := BridgeRouting.bankCapacity c e side g
  have actual : owned=shoreCapacity G c e side (side w) := BridgeRouting.bankCapacity_eq c e side g
  have same : Fin.addCases owned (fun _ : Fin 1 => 1)=d := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simpa only [Fin.addCases_left,actual] using (old_capacity c e side w t a).symm
    · simp [d,capacity]
  rw [←actual]
  exact fromSaturatedCounts e red blue g col owned ans.val (same.symm ▸ ans.property.1)
    (same.symm ▸ sat) (by rw [same,actual];exact ceiling)

/-- Bridge-routing callback for any nontight root selected by the schedule.
The child table can be a result of a recursive sharp-grid solver. -/
def readChild (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (nd : NoSleeves.NoDirect c) (eu : InnerEuler G c) (single : minimizers G c = {SaturatedCenter.pin G})
    (e : Fin G.nE) (unit : c e=1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2)
    (g : Bool) (t : Terminal n m)
    (free : ¬ ∃ f ∈ minimizers G (shoreCapacity G c e side (side (gateVertex e g))),
      f.val (gateVertex e g) = natural t)
    (ans : {ps : Counts (child G (gateVertex e g) t) // Optimal _ (capacity c e side (gateVertex e g) t) (interpret 2 ps)}) :
    ShoreData G (shoreCapacity G c e side (side (gateVertex e g))) (gateVertex e g) t := by
  have even := (child_certificate hn hm c nd eu single e unit ord side across closed g t free).1
  have center := shore_center c nd eu single e unit ord side across closed (side (gateVertex e g))
  have ow : CutParity.Ordinary G (gateVertex e g) := by
    cases g <;> simp only [gateVertex,if_false,if_true,Bool.false_eq_true] <;> first | exact ord.1 | exact ord.2
  cases t with
  | inl a =>
    exact fromCounts e (fun _ => a) (fun _ => ⟨0,hm⟩) g false c nd side ow even center free
      (pinned_minmax _ hn hm) ans
  | inr b =>
    exact fromCounts e (fun _ => ⟨0,hn⟩) (fun _ => b) g true c nd side ow even center free
      (pinned_minmax _ hn hm) ans

end Multiflow.DoubleClique.Island.BridgeShoreRead
