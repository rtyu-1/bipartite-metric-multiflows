import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreData
import Multiflow.Algorithm.PathRecovery.DoubleCliqueTagRecovery

/-! Physical recovery on one bank of a tagged bridge instance. The two
tagged copies are kept as walks to the gate. Every untagged copy is
restored on its old physical records. -/
namespace Multiflow.DoubleClique.Island.BridgeSew
noncomputable section
open scoped Classical
open Sewing CornerPackets
open private singles hit_sum indicator_hit from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ} {G : Network n m}

private theorem symmetric (s t : Terminal n m) : dist s t = dist t s := by
  cases s <;> cases t <;> simp [dist,eq_comm]

private theorem split_sum {α} (Q : List α) (t : α → Bool) (f : α → ℕ) :
    ((Q.filter fun p => !t p).map f).sum + ((Q.filter t).map f).sum = (Q.map f).sum := by
  induction Q with
  | nil => simp
  | cons p Q ih => cases v : t p <;> simpa [v,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using congrArg (f p + ·) ih

private theorem const_score {H : Network n m} (L : List (Route H)) (scores : ∀ p∈L, score p = 2) :
    (L.map score).sum = 2 * L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,scores _ List.mem_cons_self,ih (fun q h => scores q (.tail _ h))]
    omega

theorem of_bank_copies (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (g col : Bool) (c : Fin G.nE → ℕ) (Q : List (Route (tagNetwork e red blue)))
    (scores : ∀ p∈Q, score p = 2)
    (exclusive : ∀ p∈Q, ∀ i : Fin 4, p.uses (i.natAdd G.nE) = true → i=tagIndex g col)
    (doubleTag : (Q.filter (fun p => p.uses ((tagIndex g col).natAdd G.nE))).length = 2)
    (budget : ∀ j : Fin G.nE, (Q.filter (fun p => p.uses (j.castAdd 4))).length ≤ 2*c j)
    (count : (Q.length : ℝ) = terminalCeiling G c + 1) :
    Nonempty (ShoreData G c (gateVertex e g) (tagRoot red blue g col)) := by
  let t (p : Route (tagNetwork e red blue)) := p.uses ((tagIndex g col).natAdd G.nE)
  let L := Q.filter fun p => !t p
  have localMem {p} (hp : p ∈ L) : p ∈ Q := (List.mem_filter.mp hp).1
  obtain ⟨R,rb,rs⟩ := singles (G := G) L (fun j => j.castAdd 4) (by
    intro p hp
    have no : ∀ i : Fin 4, i.natAdd G.nE ∉ p.steps.map Prod.fst := by
      intro i hi
      obtain rfl := exclusive p (localMem hp) i (List.contains_iff_mem.mpr hi)
      have off : t p=false := (Bool.not_eq_true' _).mp (List.mem_filter.mp hp).2
      have on : t p=true := List.contains_iff_mem.mpr hi
      simp [on] at off
    obtain ⟨w,price⟩ := recover_untagged_route p no
    apply packet_of_walk w
    intro j
    rw [price,indicator_hit])
  obtain ⟨p,q,pair⟩ := List.length_eq_two.mp doubleTag
  let picks : Bool → Route (tagNetwork e red blue) := fun b => if b then q else p
  have yes (b : Bool) : picks b ∈ Q ∧ t (picks b) = true := by
    apply (List.mem_filter (p := t)).mp
    have eq : Q.filter t = [p,q] := pair
    rw [eq]
    cases b <;> simp [picks]
  choose endpoint ends arm prices using fun b => strip_tag (picks b) (tagIndex g col) (gateVertex e g)
    (tagRoot red blue g col) (cornerTag_pair e red blue g col) (yes b).2 (exclusive _ (yes b).1)
  have far (b) : dist (tagRoot red blue g col) (endpoint b) = 2 := by
    have h := scores _ (yes b).1
    change dist (picks b).src (picks b).dst = 2 at h
    rcases ends b with ⟨s,d⟩|⟨s,d⟩
    · rw [s,d] at h
      exact (symmetric _ _).trans h
    · rwa [s,d] at h
  refine ⟨⟨R,endpoint,far,arm,?_,?_⟩⟩
  · intro j
    have total := split_sum Q t (fun p => hit p (j.castAdd 4))
    change (L.map _).sum + ((Q.filter t).map _).sum = _ at total
    have eq : Q.filter t = [p,q] := pair
    rw [eq,hit_sum Q] at total
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at total
    rw [prices,prices,indicator_hit,indicator_hit]
    change bill R j + hit p (j.castAdd 4) + hit q (j.castAdd 4) ≤ _
    have bound := budget j
    have localBound := rb j
    omega
  · have length := List.length_eq_length_filter_add (l := Q) t
    change Q.length = (Q.filter t).length + L.length at length
    have sz : (Q.filter t).length = 2 := doubleTag
    rw [sz] at length
    have lengthR : (Q.length : ℝ) = 2 + (L.length : ℝ) := by exact_mod_cast length
    rw [const_score L (fun p hp => scores _ (localMem hp))] at rs
    have scoreR : 2 * (L.length : ℝ) ≤ ((R.map score).sum : ℕ) := by exact_mod_cast rs
    linarith

end
end Multiflow.DoubleClique.Island.BridgeSew
