import Multiflow.Algorithm.PathRecovery.DoubleCliqueDirectPeelFinish
import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork

/-! Count the direct-peel and compaction passes, the projected physical cut,
and the two physical row restorations around a supplied frozen solver. -/
namespace Multiflow.DoubleClique.Island.LiveCore.DirectWork
open GeneratorAssembly ForkGridPhase CornerReadWork AlgorithmArithmeticSparse
open private edge_cap from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

private def steps {H : Network n m} (ps : Counts H) := (ps.map fun a => a.1.steps.length).sum

/-- The path map reads both tables for each retained step. The row accounting
also includes traversal of the compact stock when appending the direct rows. -/
def restoreCharge (ps : Counts G) := 5*steps ps+6*ps.length+2

private theorem nonempty (q : Route G) : 0<q.steps.length := by
  apply List.length_pos_iff.mpr
  intro h
  have eq := q.walksTo
  rw [h] at eq
  exact q.distinct (G.terminal_injective eq)

theorem restoreCharge_le (hk : 0<k) (ps : Counts G) (positive : ∀ a∈ps,0<a.2)
    (unit : ∀ e,c e≤1) (fit : Feasible G c (interpret k ps)) : restoreCharge ps≤11*(k*G.nE)+2 := by
  have entry (qs : Counts G) (pos : ∀ a∈qs,0<a.2) :
      qs.length≤steps qs ∧ steps qs≤visits (CornerCopyRead.copies qs) := by
    induction qs with
    | nil => exact ⟨le_rfl,le_rfl⟩
    | cons a qs ih =>
      obtain ⟨u,v⟩ := ih (fun z h => pos z (.tail _ h))
      have p := nonempty a.1
      have w := pos a List.mem_cons_self
      change qs.length+1≤a.1.steps.length+steps qs ∧
        a.1.steps.length+steps qs≤visits (List.replicate a.2 a.1++CornerCopyRead.copies qs)
      simp only [visits,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,smul_eq_mul]
      exact ⟨by omega,Nat.add_le_add (Nat.le_mul_of_pos_left _ w) v⟩
  have mass : visits (CornerCopyRead.copies ps)≤k*G.nE := by
    rw [visits_eq_load hk]
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => edge_cap hk ps unit fit e)
  obtain ⟨rows,length⟩ := entry ps positive
  unfold restoreCharge
  omega

/-- Initialize one flag per old edge, mark each cut entry and read flags
on the compact edge table. Duplicates are allowed in the input list. -/
def cutCharge (T : View G c) (cut : List (Fin G.nE)) := G.nE+2*cut.length+4*T.graph.nE+1

theorem cutCharge_le (T : View G c) (cut : List (Fin G.nE)) :
    cutCharge T cut≤5*G.nE+2*cut.length+1 := by
  have h := Fintype.card_le_of_injective _ T.edge.injective
  simp only [Fintype.card_fin] at h
  unfold cutCharge
  omega

def setupBudget (G : Network n m) (cutLength : ℕ) :=
  (G.nV*(n+m)+20*G.nE+1)+(G.nV*(n+m)+2*G.nE+G.nV*(2+2*G.nE)+
    2*G.nE*(G.nV+1)+(n+m)*(G.nV+1))+(5*G.nE+2*cutLength+1)

theorem setupBudget_quadratic (G : Network n m) (cut : ℕ) :
    setupBudget G cut≤32*(G.nV+G.nE+1)^2+2*cut := by
  have ts : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have larger : setupBudget G cut ≤
      (G.nV*G.nV+20*G.nE+1)+(G.nV*G.nV+2*G.nE+G.nV*(2+2*G.nE)+
        2*G.nE*(G.nV+1)+G.nV*(G.nV+1))+(5*G.nE+2*cut+1) := by
    unfold setupBudget
    gcongr
  apply larger.trans
  nlinarith

abbrev MeteredFinish (n m k : ℕ) := (H : Network n m) → (d : Fin H.nE→ℕ) → (base : ℕ) →
  FrozenInput H d base → NoSleeves.NoDirect d → Work (Answer H d k)

structure Report (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) where
  answer : Answer G c k
  setupOps : ℕ
  childOps : ℕ
  restoreOps : ℕ

/-- Return counters alongside the call actually made to the compact solver. -/
def run (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : MeteredFinish n m k)
    (base : ℕ) (old : FrozenInput G c base) : Report G c k :=
  let first := DirectPeel.prepare G c k
  let a := first.value
  let second := prepare G a.capacity
  let T := second.value
  let child := T.transport hn hm (a.unit old.normal.1) (fun v ord =>
    Or.inr ((a.degrees v ord).trans (old.normal.2 v ord)))
    (fun p mp v ord _ => old.core p (a.minimizers_eq ▸ mp) v ord)
    (a.cost hn hm hk old.attained) old.cut (a.frozen hn hm hk old.correct)
      (fun v j p => old.loopless v j (p.trans_le (a.le j)))
      (FrozenForkClosure.direct hn hm a old.attained (old.closed hn hm))
  let solved := finish T.graph T.capacity (base-2*a.gain) child (T.retainedNoDirect a.noDirect)
  ⟨a.recover hn hm hk (T.recover hn hm solved.value),
    first.ops+second.ops+cutCharge T old.cut,solved.ops,restoreCharge solved.value.val⟩

theorem same_answer (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : MeteredFinish n m k)
    (base : ℕ) (old : FrozenInput G c base) :
    (run hn hm hk finish base old).answer=
      withNoDirect hn hm hk (fun H d q x nd => (finish H d q x nd).value) G c base old := rfl

theorem setup_bound (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : MeteredFinish n m k)
    (base : ℕ) (old : FrozenInput G c base) :
    (run hn hm hk finish base old).setupOps≤setupBudget G old.cut.length :=
  Nat.add_le_add (Nat.add_le_add (DirectPeel.prepare_ops G c k) (prepare_ops G _)) (cutCharge_le _ _)

theorem restore_bound (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : MeteredFinish n m k)
    (pos : ∀ H d q x nd,∀ z∈(finish H d q x nd).value.val,0<z.2)
    (base : ℕ) (old : FrozenInput G c base) :
    (run hn hm hk finish base old).restoreOps ≤ 11*(k*G.nE)+2 := by
  let a := (DirectPeel.prepare G c k).value
  let T := (prepare G a.capacity).value
  have h := Fintype.card_le_of_injective _ T.edge.injective
  simp only [Fintype.card_fin] at h
  have per (q) (x : FrozenInput T.graph T.capacity q) (nd : NoSleeves.NoDirect T.capacity) :
      restoreCharge (finish T.graph T.capacity q x nd).value.val≤11*(k*T.graph.nE)+2 :=
    restoreCharge_le hk _ (pos T.graph T.capacity q x nd) x.normal.1
      (finish T.graph T.capacity q x nd).value.property.1
  exact (per _ _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left k h)) 2)

end Multiflow.DoubleClique.Island.LiveCore.DirectWork
