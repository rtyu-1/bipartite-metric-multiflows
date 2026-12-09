import Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase

/-! Query and fork-read charges for the same recursion returning the physical
sharp-grid paths. Successful tag scans and the terminal failed scan are
included. Tag path lifting is charged by the physical corner reader volume. The final leaf is separate. -/
namespace Multiflow.DoubleClique.Island.TagGridPhase
open GeneratorAssembly PersistentForkLoop ForkValueScan ForkPhaseWork OptimizedPricing
open ForkTagPhases (Tag)
open EdgePriceQuery
open private F found child_unit base_eq attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private drive report output tag_unit tag_euler tag_base tagRead from Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase
open private scanWork scanWork_spec from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
open private size_fits from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases
open private scalar_le from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
variable {n m k : ℕ}

def readRate (n m k S : ℕ) := S*(n+m)+(S+15)*(k*(S+2))

def tagRate (n m k S : ℕ) := (S+2)*(k*S)+(4*S+n+m+16)*(k*S+k)+2*k

structure Bounds (S pot pending : ℕ) {G : Network n m} {c : Fin G.nE→ℕ} (r : Report G c k) : Prop where
  edits : 2*(r.forks+r.tags)≤pot
  calls : r.forkCalls≤3*pending+12*r.forks+6*r.tags
  forks : r.forkOps≤r.forkCalls*ForkTagPhases.rate S
  sweeps : r.selectorOps≤(r.tags+1)*PositiveTagSelector.scanBudget S
  reads : r.forkReadOps≤r.forks*readRate n m k S
  tagReads : r.tagReadOps≤r.tags*tagRate n m k S

private theorem scanBill (hn : 0<n) (hm : 0<m) {G : Network n m} {c : Fin G.nE→ℕ}
    (base : ℕ) (vs : List (Fin G.nV)) (u : ∀ e,c e≤1) {S : ℕ} (room : ForkTagPotential.size G c≤S) :
    let q := scanWork (F hn hm) base G c vs
    q.ops ≤ q.value.calls*ForkTagPhases.rate S ∧ q.value.calls+3*q.value.pending.length ≤ 3*vs.length := by
  have init : Within G.nV (G.nE+∑ e,c e) G c := ⟨le_rfl,le_rfl,u⟩
  have data := scanWork_spec (F hn hm) base vs init (B:=ForkTagPhases.rate S) (by
    intro H d h
    exact scalar_le hn hm H d h.unit ((size_fits (c:=c) h).trans room) le_rfl)
  exact ⟨data.2,by rw [data.1]; exact scan_count _ base vs⟩

private theorem fitSize {G : Network n m} {c : Fin G.nE→ℕ} {S : ℕ} (room : ForkTagPotential.size G c ≤ S) :
    1+G.nV+G.nE ≤ S := by
  unfold ForkTagPotential.size ForkPhaseSchedule.size at room; omega

private theorem forkReadBill {G : Network n m} {c : Fin G.nE→ℕ} {v} (P : FourFork G c v)
    (hk : 0<k) (u : ∀ e,c e≤1) (r : Report (queryGraph P) (queryCapacity P) k) {S : ℕ}
    (size : 1+G.nV+G.nE≤S) : (ForkCountRead.readWithWork P r.answer.val).2≤readRate n m k S := by
  have a := ForkCountRead.read_work P hk r.answer.val r.positive u r.answer.property.1
  have vs : G.nV≤S := by omega
  have es : G.nE+2≤S+2 := by omega
  exact a.trans (Nat.add_le_add (Nat.mul_le_mul_right _ vs)
    (Nat.mul_le_mul (Nat.add_le_add_right vs 15) (Nat.mul_le_mul_left k es)))

private theorem tagReadBill {hn : 0<n} {hm : 0<m} {o : Output n m} (a : Tag hn hm o)
    (hk : 0<k) (u : ∀e,o.capacity e≤1) (r : Report (tagNetwork a.edge a.red a.blue)
      (cornerCapacity o.capacity a.edge a.color) k) {S : ℕ}
    (size : 1+(tagNetwork a.edge a.red a.blue).nV+(tagNetwork a.edge a.red a.blue).nE≤S) :
    tagRead a r.answer.val ≤ tagRate n m k S := by
  apply (CornerReadWork.measureCounts_le hk r.answer.val _ _ r.positive (tag_unit a u) r.answer.property.1).trans
  unfold tagRate
  gcongr <;> omega

private theorem drive_bounds (hn : 2≤n) (hm : 2≤m) (hk : 0<k)
    (read : TagReader (by omega : 0<n) (by omega : 0<m) k) (leaf : Leaf hn hm k)
    (fuel S : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (vs : List (Fin G.nV))
    (u : ∀ e,c e≤1) (eu : InnerEuler G c) (base : ℕ)
    (parent : values (F (by omega : 0<n) (by omega : 0<m)) G c=base)
    (cache : Cached (values (F (by omega : 0<n) (by omega : 0<m))) G c vs)
    (room : ForkTagPotential.size G c ≤ fuel) (large : ForkTagPotential.size G c≤S) :
    Bounds S (ForkTagPotential.size G c) vs.length (drive hn hm read leaf fuel G c vs u eu base parent cache room) := by
  induction fuel generalizing G base with
  | zero => unfold ForkTagPotential.size ForkPhaseSchedule.size at room; omega
  | succ f ih =>
    let pn : 0<n := by omega
    let pm : 0<m := by omega
    let q := scanWork (F pn pm) base G c vs
    have scan := scanBill pn pm base vs u large
    change q.ops≤q.value.calls*ForkTagPhases.rate S ∧ q.value.calls+3*q.value.pending.length≤3*vs.length at scan
    have size := fitSize large
    simp only [drive]
    split
    · next h hit =>
      let p := h.split
      let pending := nextPending (G:=G) h q.value.pending
      have drop := ForkTagPotential.split_drop p
      let tail := drive hn hm read leaf f (queryGraph p) (queryCapacity p) pending (child_unit p u)
        (ForkCountRead.innerEuler p eu) base (found pn pm base vs u h hit)
        (ForkGridPhase.cache_of_hit pn pm vs u parent cache h hit) (by omega)
      have child : Bounds S (ForkTagPotential.size (queryGraph p) (queryCapacity p)) pending.length tail :=
        ih _ _ _ _ _ base _ _ _ (by omega)
      have requeue : pending.length ≤ q.value.pending.length+4 := nextPending_length _ _
      have recRead := forkReadBill p hk u tail size
      obtain ⟨edit,call,work,sweep,readWork,tagVolume⟩ := child
      constructor
      · change 2*(tail.forks+1+tail.tags)≤_; omega
      · change q.value.calls+tail.forkCalls≤3*vs.length+12*(tail.forks+1)+6*tail.tags; omega
      · change q.ops+tail.forkOps≤(q.value.calls+tail.forkCalls)*_
        exact (Nat.add_le_add scan.1 work).trans_eq (Nat.add_mul _ _ _).symm
      · exact sweep
      · change tail.forkReadOps+(ForkCountRead.readWithWork p tail.answer.val).2≤(tail.forks+1)*_
        exact (Nat.add_le_add readWork recRead).trans_eq (Nat.succ_mul _ _).symm
      · exact tagVolume
    · next miss =>
      let o := output G c q.value.calls
      let tag := PositiveTagSelector.sweep hn hm o
      have scanTag : tag.ops≤PositiveTagSelector.scanBudget S :=
        PositiveTagSelector.sweep_budget_of_size hn hm o u size
      split
      · constructor
        · exact Nat.zero_le _
        · change q.value.calls≤3*vs.length+12*0+6*0; omega
        · exact scan.1
        · simpa only [report,Nat.zero_add,Nat.one_mul] using scanTag
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      · next a mark =>
        let G' := tagNetwork a.edge a.red a.blue
        let c' := cornerCapacity o.capacity a.edge a.color
        let next := PureTagResume.queue o.graph a.edge []
        have drop := ForkTagPotential.tag_drop (c:=o.capacity) a.edge a.one a.ordinary a.red a.blue a.color
        change ForkTagPotential.size G' c'+2=ForkTagPotential.size G c at drop
        have ac : Cached (PureTagResume.prices pn pm) o.graph o.capacity [] := by
          intro v _ Q
          rw [show PureTagResume.prices pn pm o.graph o.capacity=base from parent]
          exact ForkGridPhase.closed_of_miss pn pm vs u parent cache miss v Q
        let tail := drive hn hm read leaf f G' c' next (tag_unit a u) (tag_euler a eu) (base+4)
          (tag_base pn pm parent a) (PureTagResume.cached pn pm o.capacity a.edge a.one a.red a.blue a.f
            a.priced a.banks a.color a.passed [] ac) (by omega)
        have child : Bounds S (ForkTagPotential.size G' c') next.length tail := ih _ _ _ _ _ _ _ _ _ (by omega)
        have childRoom : ForkTagPotential.size G' c' ≤ S := by omega
        have vol := tagReadBill a hk u tail (fitSize childRoom)
        have nextlen : next.length=2 := rfl
        obtain ⟨edit,call,work,sweep,readWork,tagVolume⟩ := child
        constructor
        · change 2*(tail.forks+(tail.tags+1))≤_; omega
        · change q.value.calls+tail.forkCalls≤3*vs.length+12*tail.forks+6*(tail.tags+1); omega
        · change q.ops+tail.forkOps≤(q.value.calls+tail.forkCalls)*_
          exact (Nat.add_le_add scan.1 work).trans_eq (Nat.add_mul _ _ _).symm
        · change tag.ops+tail.selectorOps≤((tail.tags+1)+1)*_
          exact (Nat.add_le_add scanTag sweep).trans_eq
            ((Nat.add_comm _ _).trans (Nat.succ_mul (tail.tags+1) _).symm)
        · exact readWork
        · change tail.tagReadOps+tagRead a tail.answer.val≤(tail.tags+1)*_
          exact (Nat.add_le_add tagVolume vol).trans_eq (Nat.succ_mul _ _).symm

theorem solveAtValue_bounds (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : Leaf hn hm k)
    (G : Network n m) (c : Fin G.nE → ℕ) (u : ∀ e,c e≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J, Optimal G c J → (base:ℝ)=2*value J) :
    Bounds (1+G.nV+11*G.nE) (ForkTagPotential.size G c) G.nV (solveAtValue hn hm hk leaf G c u eu base cost) := by
  let bound := ForkTagPotential.unit_bound G c u
  simpa only [List.length_finRange] using drive_bounds hn hm hk
    (CornerCountRead.recover (by omega) (by omega) hk) leaf _ _ G c (List.finRange G.nV) u eu base
    (base_eq (by omega) (by omega) cost) (fun v absent => (absent (List.mem_finRange v)).elim) bound bound

/-- Bound the charges recorded by the physical solver starting with no
cached value. Failed probes, stopping scans and both physical readers enter
their respective sums. -/
theorem solve_work (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : Leaf hn hm k)
    (G : Network n m) (c : Fin G.nE → ℕ) (u : ∀ e,c e≤1) (eu : InnerEuler G c) :
    let S := 1+G.nV+11*G.nE
    let r := solve hn hm hk leaf G c u eu
    2*(r.forks+r.tags)≤S ∧ r.forkCalls≤1+3*G.nV+12*r.forks+6*r.tags ∧
      r.forkOps+r.selectorOps≤r.forkCalls*ForkTagPhases.rate S+(r.tags+1)*PositiveTagSelector.scanBudget S ∧
      r.forkReadOps+r.tagReadOps≤r.forks*readRate n m k S+r.tags*tagRate n m k S := by
  let S := 1+G.nV+11*G.nE
  let first := F (by omega : 0<n) (by omega : 0<m) G c
  have cost := attained (G:=G) (c:=c) (by omega : 0<n) (by omega : 0<m) (base:=first.value) rfl
  let tail := solveAtValue hn hm hk leaf G c u eu first.value cost
  have b : Bounds S (ForkTagPotential.size G c) G.nV tail := solveAtValue_bounds hn hm hk leaf G c u eu _ cost
  have room := ForkTagPotential.unit_bound G c u
  have sp : first.ops≤ForkTagPhases.rate S := scalar_le (by omega) (by omega) G c u (s:=S)
    (fitSize room) le_rfl
  refine ⟨b.edits.trans room, ?_, ?_, Nat.add_le_add b.reads b.tagReads⟩
  · change 1+tail.forkCalls≤1+3*G.nV+12*tail.forks+6*tail.tags
    have := b.calls; omega
  · change first.ops+tail.forkOps+tail.selectorOps≤(1+tail.forkCalls)*_+_
    apply Nat.add_le_add _ b.sweeps
    exact (Nat.add_le_add sp b.forks).trans_eq (by rw [Nat.add_mul, Nat.one_mul])

end Multiflow.DoubleClique.Island.TagGridPhase
