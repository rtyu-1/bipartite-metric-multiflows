import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerColorPackets
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryPaid
import Multiflow.Existence.Splitting.DoubleCliqueSleeveTags

/-! Physical route recovery at an arbitrary real share of a positive unit sleeve. -/

namespace Multiflow.DoubleClique.Island.MixedTagLift

open CornerPackets
open private two_fees_le from Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity
open private real_tight from Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryPaid
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
open private indicator_hit from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets

variable {n m : ℕ} {G : Network n m}
variable (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned G)

private theorem tag_fee (g b : Bool) :
    lengthOf (G := tagNetwork e red blue) (tagPin e red blue f).val ((tagIndex g b).natAdd G.nE) =
      gateFee (f.val (gateVertex (G:=G) e g)) (tagRoot red blue g b) := by
  cases g <;> cases b <;>
    simp [lengthOf,tagPin,tagNetwork,tagIndex,tagPair,tagRoot,gateFee,gateVertex,f.property]

theorem tag_fee_lower
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (g b : Bool) :
    1 ≤ lengthOf (G := tagNetwork e red blue) (tagPin e red blue f).val ((tagIndex g b).natAdd G.nE) := by
  rw [tag_fee]
  cases g <;> cases b <;> dsimp only [gateVertex,tagRoot,if_false,if_true,Bool.false_eq_true]
  all_goals
    generalize hl : f.val (G.edge e).1 = L at banks ⊢
    generalize hh : f.val (G.edge e).2 = R at banks ⊢
    cases banks <;> simp_all [gateFee,natural,siteDist,leftPrice,rightPrice] <;> norm_num

theorem tag_exhaustive (j : Fin 4) : ∃ g b, tagIndex g b = j := by
  fin_cases j
  · exact ⟨false,false,rfl⟩
  · exact ⟨false,true,rfl⟩
  · exact ⟨true,false,rfl⟩
  · exact ⟨true,true,rfl⟩

private theorem opposite_score {H : Network n m} (p : Route H)
    {a b : Terminal n m} (ha : a=p.src ∨ a=p.dst) (hb : b=p.src ∨ b=p.dst)
    (ne : terminalBlue a ≠ terminalBlue b) : dist p.src p.dst = 1 := by
  rcases ha with h|h <;> rcases hb with k|k <;> rw [h,k] at ne
  all_goals first | exact (ne rfl).elim | cases hs : p.src <;> cases ht : p.dst <;>
    simp_all [dist,terminalBlue]

private theorem score_le_two {H : Network n m} (p : Route H) : dist p.src p.dst ≤ 2 := by
  cases p.src <;> cases p.dst <;> simp [dist] <;> split <;> decide

theorem tag_unique (c : Fin G.nE → ℕ) (unit : c e = 1)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (hp : 0 < lengthOf (G:=G) f.val e) {p : Route (tagNetwork e red blue)}
    (tight : pathLength (lengthOf (G:=tagNetwork e red blue) (tagPin e red blue f).val) p =
      (dist p.src p.dst : ℝ)) {i j : Fin 4}
    (hi : p.uses (i.natAdd G.nE)) (hj : p.uses (j.natAdd G.nE)) : i = j := by
  by_contra ne
  obtain ⟨g,a,rfl⟩ := tag_exhaustive i
  obtain ⟨h,b,rfl⟩ := tag_exhaustive j
  let l := lengthOf (G:=tagNetwork e red blue) (tagPin e red blue f).val
  have bound := two_fees_le (l:=l) (pinned_admissible _ (tagPin e red blue f).property).1
    p (fun eq => ne ((Fin.natAdd_inj _).mp eq)) hi hj
  change pathLength l p = _ at tight
  rw [tight] at bound
  by_cases col : a=b
  · subst b
    have exp := active_tags_expensive c e unit red blue (!a) f hp
      (TagRewards.bankShape_offset c e unit red blue f banks _)
    have maxScore : (dist p.src p.dst : ℝ) ≤ 2 := by exact_mod_cast score_le_two p
    change 2 < l _ + l _ at exp
    cases a <;> cases g <;> cases h <;>
      first | exact ne rfl | change l _ + l _ ≤ _ at bound
    all_goals simp only [Bool.not_false,Bool.not_true,leftActive,rightActive,tagIndex,
      Bool.false_eq_true,if_true,if_false] at exp bound
    all_goals linarith
  · have root (k b : Bool) : terminalBlue (tagRoot red blue k b) = b := by cases b <;> rfl
    have val := opposite_score p (end_of_used_arm p (joins_tag e red blue g a) hi)
      (end_of_used_arm p (joins_tag e red blue h b) hj) (by simpa only [root] using col)
    rw [val] at bound
    have left : 1 ≤ l ((tagIndex g a).natAdd G.nE) := tag_fee_lower e red blue f banks g a
    have right : 1 ≤ l ((tagIndex h b).natAdd G.nE) := tag_fee_lower e red blue f banks h b
    norm_num at bound
    linarith

/-- Two tight tagged routes remain tight under the integer capacities given by their
own incidences. This lets the endpoint geometry apply at every real capacity. -/
private theorem tight_pair {H : Network n m} (pin : Pinned H) (p : Bool → Route H)
    (tight : ∀ g, pathLength (lengthOf (G:=H) pin.val) (p g) =
      (dist (p g).src (p g).dst : ℝ)) :
    let C := fun j => hit (p false) j + hit (p true) j
    let S : Stock H := [(p false,1),(p true,1)]
    Feasible H C S ∧ value S = pinnedCost C pin := by
  dsimp only
  constructor
  · constructor
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl <;> norm_num
    · intro j
      cases ha : (p false).uses j <;> cases hb : (p true).uses j <;>
        norm_num [load,hit,ha,hb]
  · simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mul_one,
      ← tight,pinnedCost,dualCost,pathLength,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases ha : (p false).uses j <;> cases hb : (p true).uses j <;> (simp [hit,ha,hb]; try ring)

section Stock
variable (c : Fin G.nE → ℕ) (unit : c e = 1)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (hp : 0 < lengthOf (G:=G) f.val e) {x : ℝ} (S : Stock (tagNetwork e red blue))
    (nn : ∀ z ∈ S, 0 ≤ z.2) (cap : ∀ j, load S j ≤ tagCapacity c e x j)
    (attain : taggedPrice c e red blue (tagPin e red blue f) x ≤ value S)

include nn cap attain in
theorem route_tight {p} (sp : supported S p) :
    pathLength (lengthOf (G:=tagNetwork e red blue) (tagPin e red blue f).val) p =
      (dist p.src p.dst : ℝ) := by
  obtain ⟨w,mem,pos⟩ := sp
  exact real_tight _ (pinned_admissible _ (tagPin e red blue f).property)
    _ S nn cap attain mem pos

include nn cap attain banks in
theorem tag_saturated (g b : Bool) :
    load S ((tagIndex g b).natAdd G.nE) = if b then 1-x else x := by
  let l := lengthOf (G:=tagNetwork e red blue) (tagPin e red blue f).val
  have adm := pinned_admissible _ (tagPin e red blue f).property
  have eq := (realWeakDuality l adm S nn _ cap).antisymm attain
  have pos : 0 < l ((tagIndex g b).natAdd G.nE) := lt_of_lt_of_le zero_lt_one
    (tag_fee_lower e red blue f banks g b)
  have sat := (cap ((tagIndex g b).natAdd G.nE)).eq_of_not_lt fun slack =>
    pos.ne' (zero_price_of_slack l adm S nn _ cap eq slack)
  cases g <;> cases b <;> simpa [tagCapacity,tagIndex] using sat

include nn cap attain banks unit hp in
theorem restore_pair (ord : IsOrdinaryEdge G e) (color : Bool)
    (allowed : TagColorAllowed color (f.val (G.edge e).1) (f.val (G.edge e).2))
    (p : Bool → Route (tagNetwork e red blue)) (supp : ∀ g, supported S (p g))
    (used : ∀ g, (p g).uses ((tagIndex g color).natAdd G.nE)) :
    ∃ R : List (Route G), (∀ j, bill R j ≤ hit (p false) (j.castAdd 4) +
      hit (p true) (j.castAdd 4) + (if j=e then 1 else 0)) ∧
      score (p false) + score (p true) ≤ (R.map score).sum + 2 ∧
      ∀ q ∈ R, terminalBlue q.src=color := by
  have tight := fun g => route_tight e red blue f c S nn cap attain (supp g)
  obtain ⟨other,ends,w,prices⟩ := recover_corner_pair e red blue color p used
    (fun g _ h => tag_unique e red blue f c unit banks hp (tight g) h (used g))
  obtain ⟨valid,eq⟩ := tight_pair (tagPin e red blue f) p tight
  obtain ⟨strong,reward⟩ := recovered_pair_reward_of_allowed e f red blue banks color allowed
    valid eq p (fun _ => 1) (fun g => by cases g <;> simp) (fun _ => zero_lt_one) used other ends
  obtain ⟨R,budget,gain⟩ := packet_of_walk w
    (fun j => hit (p false) (j.castAdd 4) + hit (p true) (j.castAdd 4) + if j=e then 1 else 0) (by
      intro j
      rw [prices,indicator_hit,indicator_hit]
      by_cases h : e=j <;> simp [h,Ne.symm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc])
  exact ⟨R,budget,reward.le.trans (Nat.add_le_add_right gain 2),
    CornerColorPackets.paired_color ord color p
      (CornerColorPackets.paired_input_colors color p used (by simpa [score,strong] using reward)) R budget⟩

end Stock

/-- The tagged graph keeps capacity-zero records. Count precisely the
positive-capacity internal edges, including when other capacities exceed one. -/
noncomputable def internalEdgeCount (G : Network n m) (c : Fin G.nE → ℕ) : ℕ := by
  classical
  exact ∑ j, if IsOrdinaryEdge G j ∧ 0 < c j then 1 else 0

/-- Either pure cut preserves inner Eulerianity and removes exactly one
positive-capacity internal edge. -/
theorem corner_smaller (c : Fin G.nE → ℕ) (unit : c e=1) (ord : IsOrdinaryEdge G e)
    (eu : InnerEuler G c) (r : Bool) :
    InnerEuler (tagNetwork e red blue) (cornerCapacity c e r) ∧
      internalEdgeCount (tagNetwork e red blue) (cornerCapacity c e r) + 1 = internalEdgeCount G c := by
  classical
  constructor
  · intro v away
    rw [corner_degree c e unit red blue r v away]
    exact eu v away
  · have newArm (i : Fin 4) : ¬ IsOrdinaryEdge (tagNetwork e red blue) (i.natAdd G.nE) := by
      obtain ⟨g,b,rfl⟩ := tag_exhaustive i
      intro h
      exact h.2 (tagRoot red blue g b) (by
        cases g <;> cases b <;> simp [tagRoot,tagIndex,tagNetwork,tagPair])
    let count := fun j : Fin G.nE => if IsOrdinaryEdge G j ∧ 0 < c j then 1 else 0
    have old (j : Fin G.nE) :
        (if IsOrdinaryEdge (tagNetwork e red blue) (j.castAdd 4) ∧
            0 < cornerCapacity c e r (j.castAdd 4) then 1 else 0) =
          (if j=e then 0 else count j) := by
      by_cases h : j=e <;> simp [count,IsOrdinaryEdge,tagNetwork,cornerCapacity,h]
    unfold internalEdgeCount
    change (∑ j : Fin (G.nE+4), _) + 1 = ∑ j, count j
    rw [Fin.sum_univ_add]
    simp only [old,newArm,false_and,if_false,Finset.sum_const_zero,add_zero]
    have erased : (∑ i, if i=e then 0 else count i) + (∑ i, if i=e then count i else 0) = ∑ i, count i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=e <;> simp [h]
    simpa [count,ord,unit] using erased

end Multiflow.DoubleClique.Island.MixedTagLift
