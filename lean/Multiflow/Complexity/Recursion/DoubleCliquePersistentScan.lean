import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkQueries
import Multiflow.Complexity.Recursion.DoubleCliquePersistentCost

/-! A failed physical fork test survives a value-preserving split elsewhere.
The query representation keeps the parent vertex IDs, so a cache can keep
the same keys. Only the four neighbors of the edited vertex may need to
be tested again. -/
namespace Multiflow.DoubleClique.Island.PersistentScan
open EdgePriceQuery ForkValueScan

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}

private def star (P : FourFork G c v) (f : Pinned G) :=
  ∑ i, siteDist (f.val v) (f.val (P.neighbor i))

private def chords (P : FourFork G c v) (f : Pinned G) :=
  ∑ j : Fin 2, siteDist (f.val (P.neighbor (j,false))) (f.val (P.neighbor (j,true)))

private theorem bill_split (P : FourFork G c v) (f : Pinned G) :
    bill (queryCapacity P) f + star P f = bill c f + chords P f := by
  have arm (i) : edgeLength f (P.arm i) = siteDist (f.val v) (f.val (P.neighbor i)) := by
    rcases P.joined i with h | h
    · simp [edgeLength,h]
    · simpa [edgeLength,h] using siteDist_symm (f.val (P.neighbor i)) (f.val v)
  have partition := P.asRows.sum_partition (edgeLength f)
  change (∑ e : Fin G.nE, if ForkRows.kept (v := v) e then c e * edgeLength f e else 0) +
    (∑ i, edgeLength f (P.arm i)) = bill c f at partition
  simp_rw [arm] at partition
  change (∑ e : Fin (G.nE + 2), queryCapacity P e * edgeLength (G := queryGraph P) f e) +
    star P f = bill c f + chords P f
  rw [Fin.sum_univ_add, ← partition]
  simp only [queryCapacity, edgeLength, queryGraph, Fin.addCases_left, Fin.addCases_right,
    ite_mul, zero_mul, one_mul, star, chords]
  ac_rfl

private theorem bill_split_le (P : FourFork G c v) (f : Pinned G) :
    bill (queryCapacity P) f ≤ bill c f := by
  have le : chords P f ≤ star P f := by
    unfold chords star
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro j _
    rw [Fintype.sum_bool]
    have h := siteDist_triangle (f.val (P.neighbor (j,false))) (f.val v)
      (f.val (P.neighbor (j,true)))
    rw [siteDist_symm (f.val (P.neighbor (j,false))) (f.val v)] at h
    omega
  have h := bill_split P f
  omega

/-- Physical vertex IDs whose old stars touch the edited star. Parallel arms
to the same vertex produce just one candidate. The removed center is omitted. -/
def neighbors (P : FourFork G c v) : Finset (Fin G.nV) := Finset.univ.image P.neighbor

theorem neighbors_card (P : FourFork G c v) : (neighbors P).card ≤ 4 := by
  calc
    _ ≤ (Finset.univ : Finset FourPorts).card := Finset.card_image_le
    _ = 4 := by decide

private theorem arm_kept (P : FourFork G c v) (Q : FourFork G c w)
    (distinct : w ≠ v) (far : w ∉ neighbors P) (i : FourPorts) :
    ForkRows.kept (v := v) (Q.arm i) := by
  by_contra bad
  have inc : (G.edge (Q.arm i)).1 = v ∨ (G.edge (Q.arm i)).2 = v := by
    unfold ForkRows.kept at bad
    tauto
  obtain ⟨j,eq⟩ := P.cover _ (by rw [Q.live]; decide) inc
  have joined := P.joined j
  rw [eq] at joined
  have away : P.neighbor j ≠ w := fun h =>
    far (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩)
  rcases joined with h | h <;> rcases Q.joined i with k | k <;>
    rw [h] at k <;> obtain ⟨l,r⟩ := Prod.mk.inj k <;> simp_all

/-- Carry the actual four edge IDs and their order across a remote split.
The two appended chords cannot enter this surviving star. -/
def carry (P : FourFork G c v) (Q : FourFork G c w) (distinct : w ≠ v)
    (far : w ∉ neighbors P) : FourFork (queryGraph P) (queryCapacity P) w where
  ordinary := Q.ordinary
  arm := ⟨fun i => (Q.arm i).castAdd 2, fun i j eq => Q.arm.injective (Fin.castAdd_inj.mp eq)⟩
  neighbor := Q.neighbor
  live i := by simp [queryCapacity,arm_kept P Q distinct far i,Q.live]
  away := Q.away
  joined i := by simpa [Network.Joins,queryGraph] using Q.joined i
  cover e := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) e
    · intro live inc
      have pos : 0 < c j := by
        by_cases h : ForkRows.kept (v := v) j
        · simpa [queryCapacity,h] using live
        · simp [queryCapacity,h] at live
      obtain ⟨i,hi⟩ := Q.cover j pos (by simpa [queryGraph] using inc)
      exact ⟨i,congrArg (Fin.castAdd 2) hi⟩
    · intro _ inc
      have away (i : FourPorts) : P.neighbor i ≠ w := fun h =>
        far (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
      simp [queryGraph,away] at inc

variable (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ) (exactW : ∀ H, ExactValue H (W H))

include exactW in
/-- A value-preserving edit keeps every old optimal labeling. A cached
positive price on a surviving edge therefore keeps its original witness. -/
theorem minimizer_after_split (P : FourFork G c v)
    (preserve : W (queryGraph P) (queryCapacity P) = W G c)
    {f : Pinned G} (old : f ∈ minimizers G c) :
    f ∈ minimizers (queryGraph P) (queryCapacity P) := by
  obtain ⟨g,_,gv⟩ := exactW G c
  obtain ⟨h,mh,hv⟩ := exactW (queryGraph P) (queryCapacity P)
  have oldLe := (minimum_iff c f).mp old g
  have shrink := bill_split_le P f
  apply (minimum_iff (queryCapacity P) f).mpr
  intro k
  have newLe := (minimum_iff (queryCapacity P) h).mp mh k
  omega

include exactW in
theorem positive_after_split (P : FourFork G c v)
    (preserve : W (queryGraph P) (queryCapacity P) = W G c) (e : Fin G.nE)
    (old : ∃ f ∈ minimizers G c, 0 < edgeLength f e) :
    ∃ f ∈ minimizers (queryGraph P) (queryCapacity P), 0 < edgeLength f (e.castAdd 2) := by
  obtain ⟨f,mf,pos⟩ := old
  exact ⟨f,minimizer_after_split W exactW P preserve mf,by simpa [edgeLength,queryGraph] using pos⟩

include exactW in
/-- On each of the three physical pairings, the new split value is bounded
by the old split value. The previous edit need not itself preserve value
for this inequality. -/
theorem carried_value_le (P : FourFork G c v) (Q : FourFork G c w)
    (distinct : w ≠ v) (far : w ∉ neighbors P) (σ : Equiv.Perm FourPorts) :
    let A := (carry P Q distinct far).permuted σ
    let B := Q.permuted σ
    W (queryGraph A) (queryCapacity A) ≤ W (queryGraph B) (queryCapacity B) := by
  let A := (carry P Q distinct far).permuted σ
  let B := Q.permuted σ
  obtain ⟨f,_,old⟩ := exactW (queryGraph B) (queryCapacity B)
  obtain ⟨g,mg,new⟩ := exactW (queryGraph A) (queryCapacity A)
  have gain := bill_split_le P f
  have first := bill_split B f
  have second := bill_split A f
  have s : star A f = star B f := rfl
  have t : chords A f = chords B f := rfl
  rw [s,t] at second
  have least := (minimum_iff (queryCapacity A) g).mp mg f
  change W (queryGraph A) (queryCapacity A) ≤ W (queryGraph B) (queryCapacity B)
  omega

include exactW in
/-- All three failures at a surviving non-neighbor remain valid at the
same base value after a successful local edit. -/
theorem queryScan_none_after_split (P : FourFork G c v) (Q : FourFork G c w)
    (distinct : w ≠ v) (far : w ∉ neighbors P)
    (preserve : W (queryGraph P) (queryCapacity P) = W G c)
    (miss : queryScan W (W G c) Q = none) :
    queryScan W (W (queryGraph P) (queryCapacity P)) (carry P Q distinct far) = none := by
  rw [queryScan_eq W exactW Q, scan_none_iff W exactW Q] at miss
  unfold queryScan
  rw [choose_none]
  intro i
  have strict := (queryGraph_value (Q.permuted (permutation i)) W exactW).trans_lt
    (miss (permutation i))
  rw [preserve]
  exact ((carried_value_le W exactW P Q distinct far (permutation i)).trans_lt strict).ne

/-- Delete the processed center and requeue its actual neighbor IDs. -/
def requeue (P : FourFork G c v) (pending : Finset (Fin G.nV)) :=
  pending.erase v ∪ neighbors P

theorem requeue_card (P : FourFork G c v) (pending : Finset (Fin G.nV)) :
    (requeue P pending).card ≤ pending.card + 4 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_le_card (Finset.erase_subset _ _))
    (neighbors_card P))

include exactW in
/-- A surviving vertex outside the updated queue is already certified if
the old queue contained every vertex still needing a probe. -/
theorem skip_of_not_requeued (P : FourFork G c v) (Q : FourFork G c w)
    (pending : Finset (Fin G.nV)) (distinct : w ≠ v) (skip : w ∉ requeue P pending)
    (preserve : W (queryGraph P) (queryCapacity P) = W G c)
    (cached : w ∉ pending → queryScan W (W G c) Q = none) :
    ∃ far : w ∉ neighbors P,
      queryScan W (W (queryGraph P) (queryCapacity P)) (carry P Q distinct far) = none := by
  have far : w ∉ neighbors P := fun h => skip (Finset.mem_union_right _ h)
  refine ⟨far, queryScan_none_after_split W exactW P Q distinct far preserve (cached ?_)⟩
  exact fun h => skip (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨distinct,h⟩))

/-- On a unit network the capacity sum counts the live physical edge IDs.
An isolated vertex left by the query representation still counts as a
vertex slot. -/
def liveSize (G : Network n m) (c : Fin G.nE → ℕ) := G.nV + ∑ e, c e

theorem liveSize_split (P : FourFork G c v) :
    liveSize (queryGraph P) (queryCapacity P) + 2 = liveSize G c := by
  have part := P.asRows.sum_partition (fun _ => 1)
  change (∑ e : Fin G.nE, if ForkRows.kept (v := v) e then c e * 1 else 0) +
    (∑ _ : Fin 2 × Bool, 1) = ∑ e, c e * 1 at part
  simp only [Nat.mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,smul_eq_mul] at part
  change G.nV + (∑ e : Fin (G.nE + 2), queryCapacity P e) + 2 = G.nV + ∑ e, c e
  rw [Fin.sum_univ_add]
  simp only [queryCapacity,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_two]
  omega

open PersistentCost

/-- Unused candidate credits can be carried through an existing schedule
without increasing its recorded work. -/
private theorem add_credit {C s u work} (run : Schedule C s u work) (extra : ℕ) :
    Schedule C s (u + extra) work := by
  induction run with
  | leaf cost => exact .leaf cost
  | probe _ ih => simpa [Nat.add_right_comm] using Schedule.probe ih
  | @edit s t d u e ops w fits charge _ ih =>
    apply Schedule.edit fits charge
    simpa [Nat.add_right_comm] using ih
  | @separate s a b ua ub wa wb fits _ right ih _ =>
    simpa [Nat.add_right_comm] using Schedule.separate fits ih right
  | @bridge s a b d u e r₁ r₂ ops w₁ w₂ wb small fits change init₁ init₂ one two _ _ _ ih =>
    apply Schedule.bridge small fits change init₁ init₂ one two
    simpa [Nat.add_right_comm] using ih

/-- Insert the concrete edit into the amortized recurrence. Each vertex
has three physical pairings, so the four neighbors need at most twelve new
query credits. The split releases two units of physical size. -/
theorem schedule_edit (P : FourFork G c v) (pending : Finset (Fin G.nV)) {C ops work : ℕ}
    (charge : ops + 12 ≤ C * 2)
    (child : Schedule C (liveSize (queryGraph P) (queryCapacity P))
      (3 * (requeue P pending).card) work) :
    Schedule C (liveSize G c) (3 * pending.card) (ops * query (liveSize G c) + work) := by
  have neighborsBound := requeue_card P pending
  have bound : 3 * (requeue P pending).card ≤ 3 * pending.card + 12 := by omega
  have relaxed := add_credit child (3 * pending.card + 12 - 3 * (requeue P pending).card)
  rw [Nat.add_sub_of_le bound] at relaxed
  exact Schedule.edit (liveSize_split P).le charge relaxed

/-- Vertex ID after the compact child deletes the split center. -/
noncomputable def survivorId (v x : Fin G.nV) (hx : x ≠ v) : Fin (Fintype.card (ForkRows.Survivor v)) :=
  Fintype.equivFin _ ⟨x,hx⟩

private theorem neighbor_survives (P : FourFork G c v) (Q : FourFork G c w) (distinct : w ≠ v)
    (far : w ∉ neighbors P) (i : FourPorts) : Q.neighbor i ≠ v := by
  have h := arm_kept P Q distinct far i
  rcases Q.joined i with eq | eq <;> simp [ForkRows.kept,eq] at h <;> tauto

/-- Reidentify the same four arms in the smaller recursive graph, which
deletes the split vertex and renumbers its surviving vertices. -/
noncomputable def compactCarry (P : FourFork G c v) (Q : FourFork G c w) (distinct : w ≠ v)
    (far : w ∉ neighbors P) : FourFork P.network P.capacity (survivorId (G := G) v w distinct) where
  ordinary t := by
    simpa [survivorId,FourFork.network,ForkRows.network,Subtype.ext_iff] using Q.ordinary t
  arm := ⟨fun i => (Q.arm i).castAdd 2, fun i j eq => Q.arm.injective (Fin.castAdd_inj.mp eq)⟩
  neighbor i := survivorId (G := G) v (Q.neighbor i) (neighbor_survives P Q distinct far i)
  live i := by
    simp [FourFork.capacity,ForkRows.capacity,arm_kept P Q distinct far i,Q.live]
  away i same := Q.away i (congrArg Subtype.val ((Fintype.equivFin (ForkRows.Survivor v)).injective same))
  joined i := by
    have h := arm_kept P Q distinct far i
    rcases Q.joined i with eq | eq
    · apply Or.inl
      simp [survivorId,FourFork.network,ForkRows.network,ForkRows.leg,ForkRows.oldLeg,h,Subtype.ext_iff,eq]
    · apply Or.inr
      simp [survivorId,FourFork.network,ForkRows.network,ForkRows.leg,ForkRows.oldLeg,h,Subtype.ext_iff,eq]
  cover e := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) e
    · intro live inc
      by_cases h : ForkRows.kept (v := v) j
      · have pos : 0 < c j := by simpa [FourFork.capacity,ForkRows.capacity,h] using live
        have old : (G.edge j).1 = w ∨ (G.edge j).2 = w := by
          simpa [survivorId,FourFork.network,ForkRows.network,ForkRows.leg,ForkRows.oldLeg,h,Subtype.ext_iff] using inc
        obtain ⟨i,hi⟩ := Q.cover j pos old
        exact ⟨i,congrArg (Fin.castAdd 2) hi⟩
      · simp [FourFork.capacity,ForkRows.capacity,h] at live
    · intro _ inc
      have away (i : FourPorts) : P.neighbor i ≠ w := fun h =>
        far (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
      simp [survivorId,FourFork.network,ForkRows.network,ForkRows.leg,ForkRows.chord,FourFork.asRows,
        Subtype.ext_iff,away] at inc

open private bill_same from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkQueries

include exactW in
theorem compact_value_le (P : FourFork G c v) (Q : FourFork G c w)
    (distinct : w ≠ v) (far : w ∉ neighbors P) (σ : Equiv.Perm FourPorts) :
    let A := (compactCarry P Q distinct far).permuted σ
    let B := Q.permuted σ
    W (queryGraph A) (queryCapacity A) ≤ W (queryGraph B) (queryCapacity B) := by
  let A := (compactCarry P Q distinct far).permuted σ
  let B := Q.permuted σ
  obtain ⟨f,_,old⟩ := exactW (queryGraph B) (queryCapacity B)
  obtain ⟨h,mh,new⟩ := exactW (queryGraph A) (queryCapacity A)
  let g : Pinned P.network := ⟨fun u => f.val (P.expansion.vertex u),
    fun t => (congrArg f.val (P.expansion.terminal t)).trans (f.property t)⟩
  have agrees (x : Fin G.nV) (hx : x ≠ v) :
      g.val (survivorId (G := G) v x hx) = f.val x := by
    simp [g,survivorId,FourFork.expansion,ForkRows.expansion]
  have same := bill_same P (f := f) (g := g) agrees
  have first := bill_split B f
  have second := bill_split A g
  have gain := bill_split_le P f
  have s : star A g = star B f := by
    apply Finset.sum_congr rfl
    intro i _
    change siteDist (g.val (survivorId (G := G) v w distinct)) (g.val (survivorId (G := G) v (Q.neighbor (σ i)) _)) = _
    rw [agrees,agrees]
    rfl
  have t : chords A g = chords B f := by
    apply Finset.sum_congr rfl
    intro j _
    change siteDist (g.val (survivorId (G := G) v (Q.neighbor (σ (j,false))) _))
      (g.val (survivorId (G := G) v (Q.neighbor (σ (j,true))) _)) = _
    rw [agrees,agrees]
    rfl
  rw [s,t] at second
  have least := (minimum_iff (queryCapacity A) h).mp mh g
  change W (queryGraph A) (queryCapacity A) ≤ W (queryGraph B) (queryCapacity B)
  omega

include exactW in
/-- The failed scan transfers to the vertex-deleting child used by recursion. -/
theorem compact_queryScan_none_after_split (P : FourFork G c v) (Q : FourFork G c w)
    (distinct : w ≠ v) (far : w ∉ neighbors P)
    (preserve : W P.network P.capacity = W G c)
    (miss : queryScan W (W G c) Q = none) :
    queryScan W (W P.network P.capacity) (compactCarry P Q distinct far) = none := by
  rw [queryScan_eq W exactW Q, scan_none_iff W exactW Q] at miss
  unfold queryScan
  rw [choose_none, preserve]
  intro i
  exact ((compact_value_le W exactW P Q distinct far (permutation i)).trans_lt
    ((queryGraph_value (Q.permuted (permutation i)) W exactW).trans_lt (miss _))).ne

private theorem center_not_requeued (P : FourFork G c v) (pending : Finset (Fin G.nV)) :
    v ∉ requeue P pending := by
  simp [requeue,neighbors,P.away]

/-- Reindex the updated queue with the same survivor map as the recursive graph. -/
noncomputable def compactQueue (P : FourFork G c v) (pending : Finset (Fin G.nV)) :
    Finset (Fin P.network.nV) :=
  (requeue P pending).attach.image (fun x =>
    survivorId (G := G) v x.val (fun eq => center_not_requeued P pending
      ((congrArg (fun z => z ∈ requeue P pending) eq).mp x.property)))

include exactW in
/-- Every omitted ordinary vertex of the compact queue carries a valid
three-pairing failure when the parent queue had this invariant. -/
theorem compact_skip_of_not_queued (P : FourFork G c v) (Q : FourFork G c w)
    (pending : Finset (Fin G.nV)) (distinct : w ≠ v)
    (skip : survivorId (G := G) v w distinct ∉ compactQueue P pending)
    (preserve : W P.network P.capacity = W G c)
    (cached : w ∉ pending → queryScan W (W G c) Q = none) :
    ∃ far : w ∉ neighbors P,
      queryScan W (W P.network P.capacity) (compactCarry P Q distinct far) = none := by
  have omitted : w ∉ requeue P pending := by
    intro hw
    exact skip (Finset.mem_image.mpr ⟨⟨w,hw⟩, Finset.mem_attach _ _, rfl⟩)
  have far : w ∉ neighbors P := fun h => omitted (Finset.mem_union_right _ h)
  refine ⟨far,compact_queryScan_none_after_split W exactW P Q distinct far preserve (cached ?_)⟩
  exact fun h => omitted (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨distinct,h⟩))

theorem compactQueue_card (P : FourFork G c v) (pending : Finset (Fin G.nV)) :
    (compactQueue P pending).card ≤ pending.card + 4 := by
  apply le_trans Finset.card_image_le
  simpa using requeue_card P pending

theorem compact_liveSize_split (P : FourFork G c v) :
    liveSize P.network P.capacity + 3 ≤ liveSize G c := by
  have h := liveSize_split P
  have vertices := P.fewer_vertices
  change G.nV + (∑ e, P.capacity e) + 2 = G.nV + ∑ e, c e at h
  unfold liveSize
  omega

/-- For the vertex-deleting child there are three freed size units and
at most twelve exposed pairing probes after renumbering. -/
theorem compact_schedule_edit (P : FourFork G c v) (pending : Finset (Fin G.nV)) {C ops work : ℕ}
    (charge : ops + 12 ≤ C * 3)
    (child : Schedule C (liveSize P.network P.capacity) (3 * (compactQueue P pending).card) work) :
    Schedule C (liveSize G c) (3 * pending.card) (ops * query (liveSize G c) + work) := by
  have neighborsBound := compactQueue_card P pending
  have bound : 3 * (compactQueue P pending).card ≤ 3 * pending.card + 12 := by omega
  have relaxed := add_credit child (3 * pending.card + 12 - 3 * (compactQueue P pending).card)
  rw [Nat.add_sub_of_le bound] at relaxed
  exact Schedule.edit (compact_liveSize_split P) charge relaxed

end Multiflow.DoubleClique.Island.PersistentScan
