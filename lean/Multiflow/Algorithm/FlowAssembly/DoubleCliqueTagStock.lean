import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-! Push an original path stock through physical route packets obtained by
cutting one sleeve and attaching the four tags. Each piece retains its
original weight and uses the actual tagged-network physical edge indices. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G H : Network n m}

def packetHits (R : List (Route H)) (j : Fin H.nE) : ℕ :=
  ((R.flatMap Route.steps).map Prod.fst).count j

def packetReward (R : List (Route H)) : ℕ := (R.map fun q => dist q.src q.dst).sum

/-- Per-route obligations after the physical cut, in integer units. -/
structure TagPacketBounds (e : Fin G.nE) (red : Bool → Fin n) (blue : Bool → Fin m)
    (isBlue : Route G → Bool) (p : Route G) (R : List (Route (tagNetwork e red blue))) : Prop where
  old : ∀ j : Fin G.nE, packetHits R (j.castAdd 4) ≤
    if j ≠ e ∧ p.uses j = true then 1 else 0
  tags : ∀ i : Fin 4, packetHits R (i.natAdd G.nE) ≤
    if p.uses e = true ∧ isBlue p = decide (i = 1 ∨ i = 3) then 1 else 0
  reward : dist p.src p.dst + (if p.uses e then 2 else 0) ≤ packetReward R

noncomputable def packetStock (F : Stock G) (packet : Route G → List (Route H)) : Stock H :=
  F.flatMap fun z => (packet z.1).map fun q => (q,z.2)

theorem packetStock_grid (F : Stock G) (packet : Route G → List (Route H))
    {k : ℕ} (grid : OnGrid k F) : OnGrid k (packetStock F packet) := by
  intro w hw
  obtain ⟨z,hz,mem⟩ := List.mem_flatMap.mp hw
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  exact grid z hz

private noncomputable def total (F : Stock G) (f : Route G → ℝ) : ℝ :=
  (F.map fun z => f z.1 * z.2).sum

noncomputable def tagColorLoad (F : Stock G) (e : Fin G.nE) (isBlue : Route G → Bool) (b : Bool) : ℝ :=
  total F (fun p => if p.uses e = true ∧ isBlue p = b then 1 else 0)

theorem tagColorLoad_nonneg (F : Stock G) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (e : Fin G.nE) (isBlue : Route G → Bool) (b : Bool) : 0 ≤ tagColorLoad F e isBlue b := by
  induction F with
  | nil => simp [tagColorLoad,total]
  | cons z F ih =>
    change 0 ≤ (if z.1.uses e = true ∧ isBlue z.1 = b then 1 else 0) * z.2 + tagColorLoad F e isBlue b
    exact add_nonneg (mul_nonneg (by split <;> norm_num) (nn z List.mem_cons_self))
      (ih (fun a ha => nn a (List.mem_cons_of_mem _ ha)))

theorem tagColorLoad_add (F : Stock G) (e : Fin G.nE) (isBlue : Route G → Bool) :
    tagColorLoad F e isBlue false + tagColorLoad F e isBlue true = load F e := by
  induction F with
  | nil => simp [tagColorLoad,total,load]
  | cons z F ih =>
    change (if z.1.uses e = true ∧ isBlue z.1 = false then 1 else 0) * z.2 +
      tagColorLoad F e isBlue false + ((if z.1.uses e = true ∧ isBlue z.1 = true then 1 else 0) *
      z.2 + tagColorLoad F e isBlue true) = (if z.1.uses e then z.2 else 0) + load F e
    cases h : z.1.uses e <;> cases b : isBlue z.1 <;> simp [h,b] <;> linarith

private theorem total_mono (F : Stock G) (nn : ∀ z ∈ F, 0 ≤ z.2) (f g : Route G → ℝ)
    (h : ∀ z ∈ F, 0 < z.2 → f z.1 ≤ g z.1) : total F f ≤ total F g := by
  induction F with
  | nil => simp [total]
  | cons z F ih =>
    change f z.1 * z.2 + total F f ≤ g z.1 * z.2 + total F g
    have hz := nn z List.mem_cons_self
    apply add_le_add _ (ih (fun a ha => nn a (List.mem_cons_of_mem _ ha))
      (fun a ha => h a (List.mem_cons_of_mem _ ha)))
    rcases hz.eq_or_lt with zero | pos
    · simp [← zero]
    · exact mul_le_mul_of_nonneg_right (h z List.mem_cons_self pos) hz

private theorem load_packet (R : List (Route H)) {w : ℝ} (nn : 0 ≤ w) (j : Fin H.nE) :
    load (R.map fun q => (q,w)) j ≤ (packetHits R j : ℝ) * w := by
  induction R with
  | nil => simp [load,packetHits]
  | cons q R ih =>
    have step : (if q.uses j then w else 0) ≤ (((q.steps.map Prod.fst).count j : ℕ) : ℝ) * w := by
      by_cases use : q.uses j = true
      · have hc : 1 ≤ (q.steps.map Prod.fst).count j := List.count_pos_iff.mpr (List.contains_iff_mem.mp use)
        simpa [use] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ _ by exact_mod_cast hc) nn
      · simp [use,mul_nonneg (Nat.cast_nonneg _) nn]
    simpa [load,packetHits,List.map_append,List.count_append,add_mul] using add_le_add step ih

private theorem load_packetStock (F : Stock G) (packet : Route G → List (Route H))
    (nn : ∀ z ∈ F, 0 ≤ z.2) (j : Fin H.nE) :
    load (packetStock F packet) j ≤ total F (fun p => packetHits (packet p) j) := by
  induction F with
  | nil => simp [load,packetStock,total]
  | cons z F ih =>
    have step := load_packet (packet z.1) (nn z List.mem_cons_self) j
    simpa [packetStock,load,total,List.map_append] using
      add_le_add step (ih (fun a ha => nn a (List.mem_cons_of_mem _ ha)))

private theorem value_packetStock (F : Stock G) (packet : Route G → List (Route H)) :
    value (packetStock F packet) = total F (fun p => packetReward (packet p)) := by
  have head (R : List (Route H)) (w : ℝ) :
      value (R.map fun q => (q,w)) = (packetReward R : ℝ) * w := by
    induction R with
    | nil => simp [value,packetReward]
    | cons q R ih => simpa [value,packetReward,add_mul] using congrArg ((dist q.src q.dst : ℝ) * w + ·) ih
  induction F with
  | nil => simp [value,total,packetStock]
  | cons z F ih =>
    simpa [value,total,packetStock,List.map_append] using congrArg₂ (· + ·) (head (packet z.1) z.2) ih

private theorem total_old (F : Stock G) (e j : Fin G.nE) :
    total F (fun p => if j ≠ e ∧ p.uses j = true then 1 else 0) =
      if j = e then 0 else load F j := by
  induction F with
  | nil => simp [total,load]
  | cons z F ih =>
    change (if j ≠ e ∧ z.1.uses j = true then 1 else 0) * z.2 +
      total F (fun p => if j ≠ e ∧ p.uses j = true then 1 else 0) = _
    rw [ih]
    by_cases eq : j = e <;> cases hu : z.1.uses j <;> simp [eq,hu,load]

private theorem total_gain (F : Stock G) (e : Fin G.nE) :
    total F (fun p => (dist p.src p.dst : ℝ) + (if p.uses e then 2 else 0)) =
      value F + 2 * load F e := by
  induction F with
  | nil => simp [total,value,load]
  | cons z F ih =>
    change ((dist z.1.src z.1.dst : ℝ) + (if z.1.uses e then 2 else 0)) * z.2 +
      total F (fun p => (dist p.src p.dst : ℝ) + (if p.uses e then 2 else 0)) =
      ((dist z.1.src z.1.dst : ℝ) * z.2 + value F) +
      2 * ((if z.1.uses e then z.2 else 0) + load F e)
    rw [ih]
    cases h : z.1.uses e <;> simp [h] <;> ring

/-- A full unit sleeve with an original feasible stock produces a real
stock at its actual red share and increases the attained target by two.
The weight-zero entries impose no cutting obligations. -/
theorem tagStock_of_packets (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e = 1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (isBlue : Route G → Bool)
    (F : Stock G) (feas : Feasible G c F) (full : load F e = (c e : ℝ))
    (packet : Route G → List (Route (tagNetwork e red blue)))
    (bounds : ∀ z ∈ F, 0 < z.2 → TagPacketBounds e red blue isBlue z.1 (packet z.1)) :
    Reaches (tagNetwork e red blue) (tagCapacity c e (tagColorLoad F e isBlue false)) (value F + 2) := by
  have one : load F e = 1 := by simpa [unit] using full
  have colors := tagColorLoad_add F e isBlue
  rw [one] at colors
  refine ⟨packetStock F packet,?_,?_,?_⟩
  · intro w hw
    obtain ⟨z,hz,mem⟩ := List.mem_flatMap.mp hw
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    exact feas.1 z hz
  · intro u
    refine Fin.addCases (fun j => ?_) (fun i => ?_) u
    · apply (load_packetStock F packet feas.1 _).trans
      apply (total_mono F feas.1 _ (fun p => if j ≠ e ∧ p.uses j = true then 1 else 0) ?_).trans
      · rw [total_old]
        by_cases eq : j = e <;> simp [tagCapacity,eq,feas.2 j]
      · intro z hz pos
        dsimp only
        exact_mod_cast (bounds z hz pos).old j
    · apply (load_packetStock F packet feas.1 _).trans
      apply (total_mono F feas.1 _ (fun p =>
        if p.uses e = true ∧ isBlue p = decide (i = 1 ∨ i = 3) then 1 else 0) ?_).trans
      · change tagColorLoad F e isBlue (decide (i = 1 ∨ i = 3)) ≤ _
        fin_cases i <;> simp [tagCapacity] <;> linarith
      · intro z hz pos
        dsimp only
        exact_mod_cast (bounds z hz pos).tags i
  · rw [value_packetStock]
    have bound := total_mono F feas.1
      (fun p => (dist p.src p.dst : ℝ) + (if p.uses e then 2 else 0))
      (fun p => (packetReward (packet p) : ℝ)) (by
        intro z hz pos
        dsimp only
        exact_mod_cast (bounds z hz pos).reward)
    simpa [total_gain,one] using bound

end Multiflow.DoubleClique.Island
