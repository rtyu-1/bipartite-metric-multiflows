import Multiflow.Center.Matchings.DoubleCliquePhysicalBankExit

/-! The real branching system on all chosen bank records. A marked exit
has one choice for each strictly positive successor record. An unmarked
exit has just the step to its original terminal. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)
  (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

private abbrev State := D.BankState (D.chosenKind classify)

noncomputable def branchAmount (i : State D classify) (r : D.Record) : ℝ :=
  M.between (D.bankOwner (D.chosenKind classify) true) (D.bankOwner (D.chosenKind classify) false) i.val.1 r

theorem branchAmount_nonnegative (i : State D classify) (r : D.Record) :
    0 ≤ D.branchAmount M classify i r := M.between_nonnegative _ _ _ _

theorem bankMass_positive (i : State D classify) : 0 < D.recordMass i.val.1 := by
  have tag := i.property
  by_contra hp
  simp [chosenKind,hp] at tag

private theorem exit_edge (i : State D classify) :
    (D.port (D.endAt i.val.1 (!i.val.2.1))).edge = (D.bankSegment i).last.edge := by
  rw [← D.port_map (D.endAt i.val.1 (!i.val.2.1)) (fun _ u => u.edge)]
  cases h : i.val.2.1 <;> simp [bankSegment,Segment.orient,h,liftedPort,endAt,recordOf,Segment.arm,Segment.reverse]

private def allowed (i : State D classify) : Option D.Record → Prop
  | none => sleeve (D.bankSegment i).last.edge = false
  | some r => sleeve (D.bankSegment i).last.edge = true ∧ 0 < D.branchAmount M classify i r

abbrev BankChoice (i : State D classify) := {o : Option D.Record // allowed D M classify i o}

noncomputable instance bankChoiceFintype (i : State D classify) : Fintype (D.BankChoice M classify i) :=
  Fintype.ofFinite _

noncomputable def branchShare (i : State D classify) (a : D.BankChoice M classify i) : ℝ :=
  a.val.elim (D.recordMass i.val.1) (D.branchAmount M classify i)

theorem branchShare_positive (i : State D classify) (a : D.BankChoice M classify i) :
    0 < D.branchShare M classify i a := by
  obtain ⟨o,h⟩ := a
  cases o with
  | none => exact D.bankMass_positive classify i
  | some r => exact h.2

variable (crossings : D.HasCrossings sleeve)

include crossings in
theorem branchShare_sum (i : State D classify) :
    ∑ a, D.branchShare M classify i a = D.recordMass i.val.1 := by
  classical
  let p : Option D.Record → Prop := allowed D M classify i
  let f : Option D.Record → ℝ := fun a => a.elim (D.recordMass i.val.1) (D.branchAmount M classify i)
  change (∑ a : {o // p o}, f a.val) = _
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp [p]) f,Finset.sum_filter,Fintype.sum_option]
  cases h : sleeve (D.bankSegment i).last.edge with
  | false => simp [p,f,allowed,h]
  | true =>
    have full := D.exit_row M classify crossings i.val.1 i.property
      (by rwa [D.exit_edge classify i])
    change (∑ j, D.branchAmount M classify i j) = _ at full
    have each (r : D.Record) : (if 0 < D.branchAmount M classify i r then D.branchAmount M classify i r else 0) =
        D.branchAmount M classify i r := by
      split <;> first | rfl | exact le_antisymm (D.branchAmount_nonnegative M classify i r) (by linarith)
    simpa [p,f,allowed,h,each] using full

include crossings in
private noncomputable def successor (i : State D classify) (r : D.Record)
    (pos : 0 < D.branchAmount M classify i r) : {j : State D classify // j.val.1 = r} := by
  classical
  apply Classical.choice
  obtain ⟨a,b,send,recv,flow⟩ := M.between_witness D _ _ pos
  obtain ⟨f,tag,entry,_⟩ := D.enter_after_exit M classify crossings a b flow _ i.property send
  have rec := Option.some.inj (entry.symm.trans recv)
  rw [rec] at tag
  exact ⟨⟨⟨⟨r,f,i.val.2.2.1,i.val.2.2.2⟩,tag⟩,rfl⟩⟩

abbrev TerminalLinks := ∀ (i : State D classify), sleeve (D.bankSegment i).last.edge = false →
  {l : PortMatch D.bankBase D.bankSegment D.bankRoot D.bankHeight i //
    l.target D.bankBase D.bankSegment D.bankRoot D.bankHeight = none}

variable (terminal : D.TerminalLinks (sleeve := sleeve) classify)

include crossings in
/-- The selected physical step remembers the original successor record
number. The terminal choice has no successor. -/
noncomputable def branchLink (i : State D classify) (a : D.BankChoice M classify i) :
    {l : PortMatch D.bankBase D.bankSegment D.bankRoot D.bankHeight i //
      (l.target D.bankBase D.bankSegment D.bankRoot D.bankHeight).map (fun j => j.val.1) = a.val} := by
  obtain ⟨o,ok⟩ := a
  cases o with
  | none =>
    let step := terminal i ok
    exact ⟨step.val,by rw [step.property]; rfl⟩
  | some r =>
    let j := D.successor M classify crossings i r ok.2
    have flow : 0 < D.branchAmount M classify i j.val.val.1 := j.property.symm ▸ ok.2
    let step := D.positive_bank_step M classify crossings i j.val flow
    exact ⟨step.val,by rw [step.property]; exact congrArg some j.property⟩

noncomputable def physicalBankSystem :
    RealSewing.System G (State D classify) (D.BankChoice M classify) :=
  realSystemOfMatches D.bankBase D.bankSegment D.bankRoot D.bankHeight
    (fun i a => (D.branchLink M classify crossings terminal i a).val)
    (fun i => D.recordMass i.val.1) (D.bankMass_positive classify)
    (D.branchShare M classify) (fun i a => (D.branchShare_positive M classify i a).le)
    (D.branchShare_sum M classify crossings)

private theorem marked_of_amount (i : State D classify) (r : D.Record) (p : 0 < D.branchAmount M classify i r) :
    sleeve (D.bankSegment i).last.edge = true := by
  obtain ⟨a,_,send,_,_⟩ := M.between_witness D _ _ p
  have pos := (D.owner_at _ true a _ (!i.val.2.1) (by simp [i.property,selectedSide])).mp send
  have yes := a.property
  rwa [pos,D.exit_edge classify i] at yes

noncomputable def successorChoice (i : State D classify) (r : D.Record) (p : 0 < D.branchAmount M classify i r) :
    D.BankChoice M classify i := ⟨some r,D.marked_of_amount M classify i r p,p⟩

def terminalChoice (i : State D classify) (unmarked : sleeve (D.bankSegment i).last.edge = false) :
    D.BankChoice M classify i := ⟨none,unmarked⟩

theorem bankState_record_injective {kind : D.Record → Option (SegmentKind n m)} :
    Function.Injective (fun i : D.BankState kind => i.val.1) := by
  rintro ⟨⟨r,flip,b,s⟩,hr⟩ ⟨⟨q,flip',b',t⟩,hq⟩ eq
  change r = q at eq
  subst q
  cases Option.some.inj (hr.symm.trans hq)
  rfl

theorem system_next_record (i : State D classify) (a : D.BankChoice M classify i) :
    (RealSewing.next (D.physicalBankSystem M classify crossings terminal) i a).map
      (fun j => j.val.1) = a.val := by
  have h := (D.branchLink M classify crossings terminal i a).property
  simp only [RealSewing.next,physicalBankSystem,realSystemOfMatches]
  generalize (D.branchLink M classify crossings terminal i a).val = l at h ⊢
  cases l <;> simpa [PortMatch.target,PortMatch.toStep] using h

theorem system_step_mass (i : State D classify) (a : D.BankChoice M classify i) :
    D.recordMass i.val.1 * (D.physicalBankSystem M classify crossings terminal).prob i a =
      D.branchShare M classify i a := by
  change D.recordMass i.val.1 * (D.branchShare M classify i a / D.recordMass i.val.1) = _
  rw [mul_comm,div_mul_cancel₀ _ (D.bankMass_positive classify i).ne']

/-- The flow actually delivered to a specific native successor is exactly
the corresponding entry of the grouped sleeve matrix. -/
theorem system_successor_mass (i j : State D classify) :
    let S := D.physicalBankSystem M classify crossings terminal
    (∑ a, if RealSewing.next S i a = some j then D.recordMass i.val.1 * S.prob i a else 0) =
      D.branchAmount M classify i j.val.1 := by
  classical
  let S := D.physicalBankSystem M classify crossings terminal
  let w := D.branchAmount M classify i j.val.1
  have id (a : D.BankChoice M classify i) : RealSewing.next S i a = some j ↔ a.val = some j.val.1 := by
    rw [← D.system_next_record M classify crossings terminal i a]
    change RealSewing.next S i a = some j ↔ (RealSewing.next S i a).map _ = some j.val.1
    cases RealSewing.next S i a with
    | none => simp
    | some t =>
      change some t = some j ↔ some t.val.1 = some j.val.1
      simp only [Option.some.injEq]
      exact ⟨fun h => congrArg (fun s : State D classify => s.val.1) h,
        fun h => D.bankState_record_injective (kind := D.chosenKind classify) (a₁ := t) (a₂ := j) h⟩
  change (∑ a, if RealSewing.next S i a = some j then _ else _) = _
  simp_rw [id,D.system_step_mass M classify crossings terminal]
  by_cases hp : 0 < w
  · let b : D.BankChoice M classify i := ⟨some j.val.1,D.marked_of_amount M classify i _ hp,hp⟩
    have single (a : D.BankChoice M classify i) : a.val = some j.val.1 ↔ a = b :=
      ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    simp_rw [single]
    simp [b,branchShare]
  · have zero : w = 0 := le_antisymm (le_of_not_gt hp) (D.branchAmount_nonnegative M classify i _)
    change _ = w
    rw [zero]
    apply Finset.sum_eq_zero
    rintro ⟨o,ok⟩ _
    cases o with
    | none => simp
    | some r =>
      by_cases eq : r = j.val.1
      · subst r
        exact (hp ok.2).elim
      · simp [eq]

private theorem sending_state {r q : D.Record} (p : 0 < M.between
    (D.bankOwner (D.chosenKind classify) true) (D.bankOwner (D.chosenKind classify) false) r q) :
    ∃ i : State D classify, i.val.1 = r := by
  obtain ⟨a,_,send,_,_⟩ := M.between_witness D _ _ p
  unfold bankOwner at send
  split_ifs at send with selected
  have rec := Option.some.inj send
  rw [rec] at selected
  cases h : D.chosenKind classify r with
  | none => simp [h,selectedSide] at selected
  | some k =>
    cases k with
    | bank flip blue s => exact ⟨⟨⟨r,flip,blue,s⟩,h⟩,rfl⟩
    | neutral b s t => simp [h,selectedSide] at selected
    | cross a d => simp [h,selectedSide] at selected

/-- Aggregating the genuine probabilities over all predecessor states
recovers the full incoming column on the ungrouped local record indices. -/
theorem system_incoming (j : State D classify) :
    RealSewing.incoming (D.physicalBankSystem M classify crossings terminal) (fun i => D.recordMass i.val.1) j =
      ∑ r, M.between (D.bankOwner (D.chosenKind classify) true) (D.bankOwner (D.chosenKind classify) false) r j.val.1 := by
  classical
  let b (r : D.Record) := M.between (D.bankOwner (D.chosenKind classify) true)
    (D.bankOwner (D.chosenKind classify) false) r j.val.1
  let emb : State D classify ↪ D.Record := ⟨fun i => i.val.1,D.bankState_record_injective⟩
  unfold RealSewing.incoming
  simp_rw [D.system_successor_mass M classify crossings terminal]
  change (∑ i, b (emb i)) = ∑ r, b r
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ outside
  by_contra nz
  have pos := lt_of_le_of_ne (M.between_nonnegative _ _ r j.val.1) (Ne.symm nz)
  obtain ⟨i,hi⟩ := D.sending_state M classify pos
  exact outside (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)

/-- A true-terminal entrance is supplied entirely at a center. At a
marked entrance the center supplies exactly the portion of its sleeve
matrix column which was not sent by a predecessor bank. -/
noncomputable def bankSource (j : State D classify) : ℝ :=
  if sleeve (D.port (D.endAt j.val.1 j.val.2.1)).edge then
    M.centerInput (D.bankOwner (D.chosenKind classify) true) (D.bankOwner (D.chosenKind classify) false) j.val.1
  else D.recordMass j.val.1

theorem system_balance (j : State D classify) :
    D.bankSource M classify j + RealSewing.incoming (D.physicalBankSystem M classify crossings terminal)
      (fun i => D.recordMass i.val.1) j = D.recordMass j.val.1 := by
  rw [D.system_incoming]
  unfold bankSource
  split
  · rename_i marked
    exact D.physical_column (D.chosenKind classify) M j.val.1 j.property marked
  · rename_i absent
    suffices ∀ r, M.between (D.bankOwner (D.chosenKind classify) true)
        (D.bankOwner (D.chosenKind classify) false) r j.val.1 = 0 by simp [this]
    intro r
    by_contra nz
    have pos := lt_of_le_of_ne (M.between_nonnegative _ _ r j.val.1) (Ne.symm nz)
    obtain ⟨_,b,_,recv,_⟩ := M.between_witness D _ _ pos
    have atEntry := (D.owner_at _ false b _ j.val.2.1 (by simp [j.property,selectedSide])).mp recv
    exact absent ((congrArg (fun a : D.End => sleeve (D.port a).edge) atEntry).symm.trans b.property)

/-- For an obstruction the exit witnesses, crossings, and unmarked
terminal choices are all produced by the original-network theorems. -/
noncomputable def obstructionBankSystem {k : ℕ} (B : NormalizedObstruction n m k)
    (hk : 0 < k) (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (positive : ∀ e, 0 < B.c e)
    (core : ∀ u, Ordinary B.G u → ∀ f ∈ minimizers B.G B.c, CoreSite (f.val u))
    (stocks : LocalStocks B.G B.c)
    (classes : ∀ r : stocks.Record, 0 < stocks.recordMass r → SegmentClass B.c (stocks.islandSegment r))
    {profile : Fin B.G.nE → ℝ} {priced : ∀ e, pricedSleeve B.c e = true →
      IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e}
    (mat : stocks.SleeveMatching (pricedSleeve B.c) profile priced) :
    RealSewing.System B.G (stocks.BankState (stocks.chosenKind classes)) (stocks.BankChoice mat classes) :=
  stocks.physicalBankSystem mat classes
    (obstruction_crossings B hk hn hm dual positive core stocks _ (fun e h => (priced e h).1))
    (obstruction_unmarked_step B hk hn hm dual positive core stocks classes)

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
