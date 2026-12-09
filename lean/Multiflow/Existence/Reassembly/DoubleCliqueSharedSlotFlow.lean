import Multiflow.Complexity.Arithmetic.DoubleCliqueChannelWork

/-! Signed class flow read from the turns of the residual-capacity packer. -/
namespace Multiflow.DoubleClique.GeneratorChannels

open GeneratorAssembly StockLanes SparseTurns
open private lots_mass chanIndex from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels

private def amount {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List (Turn (Option α) β)) (s : β) (c : α) : ℕ :=
  (xs.map fun r => if r.departure = s ∧ r.arrival = some c then r.units else 0).sum

private theorem amount_cons {α β : Type*} [DecidableEq α] [DecidableEq β]
    (r : Turn (Option α) β) (xs : List (Turn (Option α) β)) (s : β) (c : α) :
    amount (r::xs) s c = (if r.departure = s ∧ r.arrival = some c then r.units else 0) + amount xs s c := by
  simp [amount]

private theorem amount_capacity {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (xs : List (Turn (Option α) β)) (s : β) :
    (∑ c, amount xs s c) ≤ sent (fun i => decide (i = s)) xs := by
  induction xs with
  | nil => simp [amount,sent]
  | cons r xs ih =>
    simp only [amount_cons,sent,List.map_cons,List.sum_cons]
    change _ ≤ (if decide (r.departure=s) then r.units else 0) + sent (fun i => decide (i=s)) xs
    rw [Finset.sum_add_distrib]
    by_cases eq : r.departure = s
    · cases h : r.arrival with
      | none => simpa [eq,h] using (show (∑ c, amount xs s c) ≤ r.units + sent (fun i => decide (i=s)) xs by omega)
      | some a => simpa [eq,h,eq_comm] using Nat.add_le_add_left ih r.units
    · simpa [eq] using ih

private theorem amount_across {α β : Type*} [DecidableEq α] [DecidableEq β] {N : ℕ}
    (slots : Fin N → β) (inj : Function.Injective slots) (c : α) (xs : List (Turn (Option α) β))
    (mem : ∀ r ∈ xs, ∃ i, slots i = r.departure) :
    (∑ i, amount xs (slots i) c) = received (fun o => o.elim false (fun a => decide (a=c))) xs := by
  induction xs with
  | nil => simp [amount,received]
  | cons r xs ih =>
    obtain ⟨j,hj⟩ := mem r (by simp)
    simp only [amount_cons,received,List.map_cons,List.sum_cons]
    change _ = (if r.arrival.elim false (fun a => decide (a=c)) then r.units else 0) + received (fun o => o.elim false (fun a => decide (a=c))) xs
    rw [Finset.sum_add_distrib,ih (fun x hx => mem x (by simp [hx]))]
    congr 1
    cases h : r.arrival with
    | none => simp
    | some a => by_cases eq : a=c <;> simp [← hj,inj.eq_iff,eq]

variable {n m : ℕ} (G : Network n m)

/-- The two directions share a physical slot and contribute opposite signs. -/
def slotFlow (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2)
    (s : SharedSlot G D ps parity) (c : Class n m) : ℤ :=
  let turns := (edgeInput G D pos ps parity s.1).packing.turns
  (amount turns s (c,false) : ℤ) - amount turns s (c,true)

theorem slot_capacity (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2)
    (s : SharedSlot G D ps parity) : (∑ c, |slotFlow G D pos ps parity s c|) ≤ (D : ℤ) := by
  obtain ⟨e,j⟩ := s
  let s : SharedSlot G D ps parity := ⟨e,j⟩
  let input := edgeInput G D pos ps parity e
  let a := amount input.packing.turns s
  have packed := amount_capacity input.packing.turns s
  rw [input.packing.sends] at packed
  have slots : mass (fun i => decide (i=s)) input.lanes = D := by
    simp [mass,input,edgeInput,List.map_ofFn,Fin.sum_ofFn,s]
  rw [slots] at packed
  change (∑ c : Class n m, |(a (c,false) : ℤ) - a (c,true)|) ≤ _
  calc
    _ ≤ ∑ c : Class n m, ((a (c,false) : ℤ) + a (c,true)) := by
      apply Finset.sum_le_sum
      intro c _
      apply abs_le.mpr
      constructor <;> omega
    _ = ((∑ k : Channel n m, a k : ℕ) : ℤ) := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.sum_bool,add_comm]
    _ ≤ _ := by exact_mod_cast packed

private theorem slot_amount (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2)
    (e : Fin G.nE) (c : Channel n m) :
    (∑ j : Fin (shared G D ps parity e), amount (edgeInput G D pos ps parity e).packing.turns ⟨e,j⟩ c) =
      numerator G (ReserveCore.tails D ps) (e,c) % D := by
  let input := edgeInput G D pos ps parity e
  let slots := fun j : Fin (shared G D ps parity e) => (⟨e,j⟩ : SharedSlot G D ps parity)
  have inj : Function.Injective slots := by intro i j h; simpa [slots] using h
  have supported : ∀ r ∈ input.packing.turns, ∃ i, slots i = r.departure := by
    intro r hr
    obtain ⟨z,hz,eq⟩ := (input.packing.ports hr).2
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨i,eq⟩
  rw [amount_across slots inj c input.packing.turns supported,input.class_mass]
  simp only [input,edgeInput]
  rw [lots_mass]
  let f (a : Channel n m) := if a=c then numerator G (ReserveCore.tails D ps) (e,a) % D else 0
  change (∑ i, if decide (chanIndex.symm i=c) then _ else 0) = _
  simp only [decide_eq_true_eq]
  change (∑ i, f (chanIndex.symm i)) = _
  rw [chanIndex.symm.sum_comp f]
  simp [f]

theorem slot_total (D : ℕ) (pos : 0 < D) (ps : Counts G) (parity : Fin G.nE → Fin 2)
    (e : Fin G.nE) (c : Class n m) :
    (∑ j : Fin (shared G D ps parity e), slotFlow G D pos ps parity ⟨e,j⟩ c) = remainderNet G D ps e c := by
  simp only [slotFlow,Finset.sum_sub_distrib,← Nat.cast_sum,slot_amount,remainderNet]

end Multiflow.DoubleClique.GeneratorChannels
