import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeTagCopies

/-! The number of half-paths lying in one bank of the completed
network equals that bank's original terminal ceiling plus one. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open Sewing
open private edge_account from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreSewing
open private far_sum from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeTagCopies
variable {n m : ℕ} {G : Network n m}

private def bankTags (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool) (b r : Bool) :
    Fin (G.nE+4) → ℕ := Fin.addCases (shoreCapacity G c e side b)
      ![if side (G.edge e).1=b ∧ r=true then 1 else 0, if side (G.edge e).1=b ∧ r=false then 1 else 0,
        if side (G.edge e).2=b ∧ r=true then 1 else 0, if side (G.edge e).2=b ∧ r=false then 1 else 0]

private theorem bank_ceiling (c : Fin G.nE → ℕ) (e : Fin G.nE) (oe : IsOrdinaryEdge G e)
    (side : Fin G.nV → Bool) (across : side (G.edge e).1≠side (G.edge e).2)
    (red : Bool → Fin n) (blue : Bool → Fin m) (b r : Bool) :
    terminalCeiling (tagNetwork e red blue) (bankTags c e side b r) = terminalCeiling G (shoreCapacity G c e side b)+1 := by
  classical
  let a := if side (G.edge e).1=b then false else true
  have degree_eq (t : Terminal n m) :
      degree (tagNetwork e red blue) (bankTags c e side b r) (G.terminal t) =
        degree G (shoreCapacity G c e side b) (G.terminal t) + (if tagRoot red blue a (!r)=t then 1 else 0) := by
    unfold degree
    simp only [tagNetwork]
    rw [Fin.sum_univ_add]
    simp only [bankTags,Fin.addCases_left,Fin.addCases_right]
    apply congrArg (_ + ·)
    cases x : side (G.edge e).1 <;> cases y : side (G.edge e).2 <;> cases b <;> cases r <;>
      simp_all [Fin.sum_univ_four,tagPair,tagRoot,oe.1 t,oe.2 t,G.terminal_injective.eq_iff,a]
  unfold terminalCeiling
  change (∑ t : Terminal n m, (degree (tagNetwork e red blue) (bankTags c e side b r) (G.terminal t) : ℝ)) = _
  simp_rw [degree_eq]
  simp [Finset.sum_add_distrib]

private theorem shore_sum_ceiling (B : UniqueCenterFailure n m) (e : Fin B.G.nE) (oe : IsOrdinaryEdge B.G e)
    (side : Fin B.G.nV → Bool) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j → side (B.G.edge j).1=side (B.G.edge j).2) :
    terminalCeiling B.G (shoreCapacity B.G B.c e side false) + terminalCeiling B.G (shoreCapacity B.G B.c e side true) = terminalCeiling B.G B.c := by
  classical
  let c := shoreCapacity B.G B.c e side
  have account (j) : c false j + c true j = if j=e then 0 else B.c j :=
    (edge_account B e side closed (SaturatedCenter.pin B.G) (SaturatedCenter.pin B.G) j).1
  have deg (t : Terminal n m) : degree B.G (c false) (B.G.terminal t) + degree B.G (c true) (B.G.terminal t) =
      degree B.G B.c (B.G.terminal t) := by
    unfold degree
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hit : j=e
    · simp [hit,oe.1 t,oe.2 t]
    have add := account j
    simp only [hit,if_false] at add
    split_ifs <;> omega
  unfold terminalCeiling
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun t _ => by exact_mod_cast deg t)

private theorem half_load {H : Network n m} (P : List (Route H)) (j : Fin H.nE) :
    2*load (unitStock 2 P) j=((P.filter (fun p => p.uses j)).length : ℝ) := by
  induction P with
  | nil => simp [unitStock,load]
  | cons p P ih =>
    have add : load (unitStock 2 (p::P)) j=(if p.uses j then (1:ℝ)/2 else 0) + load (unitStock 2 P) j := by
      simp [unitStock,load]
    rw [add,mul_add,ih]
    cases hp : p.uses j <;> simp [hp] <;> ring

private theorem tag_bound (c : Fin G.nE → ℕ) (e : Fin G.nE) (side : Fin G.nV → Bool) (b r : Bool)
    (i : Fin 4) (left : i=tagIndex false (!r) → b=side (G.edge e).1)
    (right : i=tagIndex true (!r) → b=side (G.edge e).2) :
    cornerCapacity c e r (i.natAdd G.nE) ≤ bankTags c e side b r (i.natAdd G.nE) := by
  fin_cases i <;> cases r <;> simp [cornerCapacity,bankTags,tagIndex,Fin.addCases_right] at left right ⊢ <;>
    simp_all [eq_comm]

theorem UniqueCenterFailure.bridge_tag_bank_count (B : UniqueCenterFailure n m) (e : Fin B.G.nE)
    (oe : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool) (across : side (B.G.edge e).1≠side (B.G.edge e).2)
    (closed : ∀j, j≠e → IsOrdinaryEdge B.G j → side (B.G.edge j).1=side (B.G.edge j).2)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool)
    (P : List (Route (tagNetwork e red blue))) (bank : Route (tagNetwork e red blue) → Bool)
    (far : ∀p∈P, dist p.src p.dst=2)
    (cap : ∀ j,(P.filter (fun p => p.uses j)).length ≤ 2*cornerCapacity B.c e r j)
    (size : (P.length : ℝ)=terminalCeiling B.G B.c+2)
    (old : ∀p∈P, ∀j, p.uses (j.castAdd 4)=true → 0<shoreCapacity B.G B.c e side (bank p) j)
    (tag : ∀p∈P, ∀a, p.uses ((tagIndex a (!r)).natAdd B.G.nE)=true → bank p=side (gateVertex e a))
    (b : Bool) : ((P.filter (fun p => bank p == b)).length : ℝ) =
      terminalCeiling B.G (shoreCapacity B.G B.c e side b) + 1 := by
  classical
  let R (b : Bool) := P.filter (fun p => bank p == b)
  let d (b : Bool) := bankTags B.c e side b r
  have lim (b : Bool) (j : Fin (B.G.nE+4)) : ((R b).filter (fun p => p.uses j)).length ≤ 2*d b j := by
    refine Fin.addCases (motive := fun k => ((R b).filter (fun p => p.uses k)).length ≤ 2*d b k) (fun i => ?_) (fun i => ?_) j
    · by_cases take : 0<shoreCapacity B.G B.c e side b i
      · have eq : shoreCapacity B.G B.c e side b i=B.c i := by unfold shoreCapacity at *; split_ifs at * <;> omega
        have h := (List.filter_sublist (p := fun p => bank p == b) (l := P)).filter (fun p => p.uses (i.castAdd 4))
        have up := h.length_le.trans (cap (i.castAdd 4))
        change ((R b).filter (fun p => p.uses (i.castAdd 4))).length ≤ 2*cornerCapacity B.c e r (i.castAdd 4) at up
        simp only [cornerCapacity,Fin.addCases_left] at up
        simp only [d,bankTags,Fin.addCases_left,eq]
        split at up <;> omega
      · have zero : (R b).filter (fun p => p.uses (i.castAdd 4))=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro p hp use
          have z := List.mem_filter.mp hp
          have which : bank p=b := by simpa using z.2
          exact take (which ▸ old p z.1 i use)
        simp [zero]
    · let j := i.natAdd B.G.nE
      have h := (List.filter_sublist (p := fun p => bank p == b) (l := P)).filter (fun p => p.uses j)
      have up := h.length_le.trans (cap j)
      by_cases has : ∃p∈R b, p.uses j=true
      · obtain ⟨p,hp,hit⟩ := has
        have pp := List.mem_filter.mp hp
        have which : bank p=b := by simpa using pp.2
        have active (a : Bool) (eq : i=tagIndex a (!r)) : b=side (gateVertex e a) := by
          apply which.symm.trans (tag p pp.1 a ?_)
          simpa only [j,eq] using hit
        have good := tag_bound B.c e side b r i (active false) (active true)
        exact up.trans (Nat.mul_le_mul_left 2 good)
      · have zero : (R b).filter (fun p => p.uses j)=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro p hp hit
          exact has ⟨p,hp,hit⟩
        change ((R b).filter (fun p => p.uses j)).length≤_
        simp [zero]
  have bound (b) : ((R b).length : ℝ) ≤ terminalCeiling B.G (shoreCapacity B.G B.c e side b)+1 := by
    have feas : Feasible (tagNetwork e red blue) (d b) (unitStock 2 (R b)) := by
      constructor
      · intro z hz
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
        norm_num
      · intro j
        have h : (((R b).filter (fun p => p.uses j)).length : ℝ) ≤ 2*(d b j : ℝ) := by exact_mod_cast lim b j
        linarith [half_load (R b) j]
    have hi := value_le_ceiling feas
    rw [unitStock_value,far_sum (R b) (fun p hp => far p (List.mem_filter.mp hp).1)] at hi
    dsimp only [d] at hi
    rw [bank_ceiling B.c e oe side across] at hi
    push_cast at hi
    linarith
  have partition (L : List (Route (tagNetwork e red blue))) :
      (L.filter (fun p => bank p == false)).length + (L.filter (fun p => bank p == true)).length=L.length := by
    induction L with
    | nil => simp
    | cons p L ih => cases which : bank p <;> simp [which] at * <;> omega
  have total : ((R false).length : ℝ)+(R true).length=P.length := by exact_mod_cast partition P
  have whole := shore_sum_ceiling B e oe side closed
  change ((R b).length : ℝ)=_
  cases b <;> linarith [bound false,bound true]

end
end Multiflow.DoubleClique.Island
