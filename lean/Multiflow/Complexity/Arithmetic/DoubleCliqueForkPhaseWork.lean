import Multiflow.Complexity.Recursion.DoubleCliquePersistentForkLoop
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
import Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

/-! Carry each actual scalar-query charge through the short-circuit fork
phase. Old edge slots remain addressable; two new slots replace two units
of live capacity, bounding every query, including failed trials. -/
namespace Multiflow.DoubleClique.Island.ForkPhaseWork
open AlgorithmArithmeticSparse ForkValueScan PersistentForkLoop
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- A common envelope for every state and every trial graph. -/
structure Within (V M : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) : Prop where
  vertices : G.nV ≤ V
  slots : G.nE + (∑ e, c e) ≤ M
  unit : ∀ e, c e ≤ 1

private theorem within_split {V M : ℕ} (h : Within V M G c) {v} (P : FourFork G c v) :
    Within V M (queryGraph P) (queryCapacity P) := by
  have shrink := PersistentScan.liveSize_split P
  change G.nV + (∑ e, queryCapacity P e) + 2 = G.nV + ∑ e, c e at shrink
  refine ⟨h.vertices, ?_, ?_⟩
  · change (G.nE + 2) + (∑ e, queryCapacity P e) ≤ M
    have := h.slots
    omega
  · intro e
    refine Fin.addCases (fun a => ?_) (fun j => ?_) e
    · simp only [queryCapacity, Fin.addCases_left]
      split
      · exact h.unit a
      · decide
    · simp [queryCapacity]

/-- Each evaluated callback contributes exactly its own cost; a successful
pairing bypasses both later callbacks. -/
private def testWork (base : ℕ) (f : Fin 3 → Work ℕ) : Work (Option (Fin 3) × ℕ) :=
  let a := f 0
  if a.value = base then ⟨(some 0, 1), a.ops⟩ else
    let b := f 1
    if b.value = base then ⟨(some 1, 2), a.ops+b.ops⟩ else
      let d := f 2
      ⟨(if d.value = base then some 2 else none, 3), a.ops+b.ops+d.ops⟩

private theorem testWork_spec (base : ℕ) (f : Fin 3 → Work ℕ) {B : ℕ}
    (bound : ∀ i, (f i).ops ≤ B) : (testWork base f).value = test base (fun i => (f i).value) ∧
    (testWork base f).ops ≤ (testWork base f).value.2 * B := by
  have a := bound 0
  have b := bound 1
  have d := bound 2
  simp only [testWork, test]
  split_ifs <;> dsimp <;> constructor <;> first | rfl | omega

abbrev Backend (n m : ℕ) := (G : Network n m) → (Fin G.nE → ℕ) → Work ℕ

def values (F : Backend n m) (G : Network n m) (c : Fin G.nE → ℕ) := (F G c).value

variable (F : Backend n m)

private def probeWork (base : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) :
    Work (Option (Hit G c) × ℕ) :=
  match readFork G c v with
  | none => ⟨(none,0),0⟩
  | some D =>
    let t := testWork base fun i =>
      let P := D.permuted (permutation i)
      F (queryGraph P) (queryCapacity P)
    ⟨(t.value.1.map (fun i => ⟨v,D,i⟩), t.value.2), t.ops⟩

private def LocalBound (V M B : ℕ) : Prop :=
  ∀ (H : Network n m) (d : Fin H.nE → ℕ), Within V M H d → (F H d).ops ≤ B

private theorem probeWork_spec (base : ℕ) (v : Fin G.nV) {V M B : ℕ}
    (h : Within V M G c) (localBound : LocalBound F V M B) :
    (probeWork F base G c v).value = probe (values F) base G c v ∧
    (probeWork F base G c v).ops ≤ (probeWork F base G c v).value.2*B := by
  unfold probeWork probe
  cases readFork G c v with
  | none => simp
  | some D =>
    let f (i : Fin 3) :=
      let P := D.permuted (permutation i)
      F (queryGraph P) (queryCapacity P)
    obtain ⟨eq, cost⟩ := testWork_spec base f (B:=B) fun i =>
      localBound _ _ (within_split h (D.permuted (permutation i)))
    exact ⟨congrArg (fun q : Option (Fin 3) × ℕ =>
      (q.1.map (fun i => (⟨v,D,i⟩ : Hit G c)), q.2)) eq, cost⟩

private def scanWork (base : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) :
    List (Fin G.nV) → Work (Scan G c)
  | [] => ⟨⟨none,[],0⟩,0⟩
  | v :: vs =>
    let q := probeWork F base G c v
    match q.value.1 with
    | some hit => ⟨⟨some hit,vs,q.value.2⟩,q.ops⟩
    | none =>
      let tail := scanWork base G c vs
      ⟨⟨tail.value.hit,tail.value.pending,q.value.2+tail.value.calls⟩, q.ops+tail.ops⟩

private theorem scanWork_spec (base : ℕ) (vs : List (Fin G.nV)) {V M B : ℕ}
    (h : Within V M G c) (localBound : LocalBound F V M B) :
    (scanWork F base G c vs).value = PersistentForkLoop.scan (values F) base G c vs ∧
    (scanWork F base G c vs).ops ≤ (scanWork F base G c vs).value.calls*B := by
  induction vs with
  | nil => simp [scanWork,PersistentForkLoop.scan]
  | cons v vs ih =>
    obtain ⟨eq, cost⟩ := probeWork_spec F base v h localBound
    simp only [scanWork, PersistentForkLoop.scan, ← eq]
    cases (probeWork F base G c v).value.1 with
    | some hit => exact ⟨rfl, cost⟩
    | none =>
      refine ⟨by dsimp; rw [ih.1], ?_⟩
      exact (Nat.add_le_add cost ih.2).trans_eq (Nat.add_mul _ _ _).symm

private def runWork (base : ℕ) : ℕ → (G : Network n m) → (c : Fin G.nE → ℕ) →
    List (Fin G.nV) → Work (Output n m)
  | 0,G,c,vs => ⟨⟨G,c,vs,[],0⟩, 0⟩
  | fuel+1,G,c,vs =>
    let q := scanWork F base G c vs
    match q.value.hit with
    | none => ⟨⟨G,c,[],[],q.value.calls⟩, q.ops⟩
    | some hit =>
      let tail := runWork base fuel (queryGraph hit.split) (queryCapacity hit.split)
        (nextPending (G:=G) hit q.value.pending)
      ⟨{tail.value with edits := (hit.vertex.val,hit.pairing)::tail.value.edits,
                        calls := q.value.calls+tail.value.calls}, q.ops+tail.ops⟩

private theorem runWork_spec (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ)
    (vs : List (Fin G.nV)) {V M B : ℕ} (h : Within V M G c) (localBound : LocalBound F V M B) :
    (runWork F base fuel G c vs).value = run (values F) base fuel G c vs ∧
    (runWork F base fuel G c vs).ops ≤ (runWork F base fuel G c vs).value.calls * B := by
  induction fuel generalizing G with
  | zero => simp [runWork,run]
  | succ fuel ih =>
    obtain ⟨eq, cost⟩ := scanWork_spec F base vs h localBound
    simp only [runWork,run, ← eq]
    cases (scanWork F base G c vs).value.hit with
    | none => exact ⟨rfl, cost⟩
    | some hit =>
      obtain ⟨eq',cost'⟩ := ih (queryGraph hit.split) (queryCapacity hit.split) (nextPending (G:=G) hit (scanWork F base G c vs).value.pending)
        (within_split h hit.split)
      refine ⟨by dsimp; rw [eq',eq], ?_⟩
      exact (Nat.add_le_add cost cost').trans_eq (Nat.add_mul _ _ _).symm

/-- Evaluate the initial value once and retain its operation count, then
add the operation count of every physical fork probe that actually runs. -/
def phaseWork (G : Network n m) (c : Fin G.nE → ℕ) : Work (Output n m) :=
  let initial := F G c
  let out := runWork F initial.value ((∑ e, c e)+1) G c (List.finRange G.nV)
  ⟨{out.value with calls := 1+out.value.calls}, initial.ops+out.ops⟩

theorem phaseWork_spec (G : Network n m) (c : Fin G.nE → ℕ) (unit : ∀ e, c e ≤ 1) (B : ℕ)
    (localBound : ∀ (H : Network n m) (d : Fin H.nE → ℕ),
      Within G.nV (2*G.nE) H d → (F H d).ops ≤ B) :
    (phaseWork F G c).value = phase (values F) G c ∧
    (phaseWork F G c).ops ≤ (1+3*G.nV+6*G.nE)*B := by
  have edges : ∑ e, c e ≤ G.nE :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => unit e)).trans_eq (by simp)
  have init : Within G.nV (2*G.nE) G c := ⟨le_rfl, by omega, unit⟩
  have a := localBound G c init
  obtain ⟨eq, bound⟩ := runWork_spec F (values F G c) ((∑ e, c e)+1) G c
    (List.finRange G.nV) init localBound
  refine ⟨by unfold phaseWork phase; dsimp only; rw [show (F G c).value = values F G c from rfl,eq], ?_⟩
  apply (Nat.add_le_add a bound).trans
  rw [eq]
  have count := Nat.mul_le_mul_right B (phase_calls_unit (values F) G c unit)
  simpa [phase,Nat.add_mul] using count

open OptimizedPricing SparseNewton.QueryBudget

/-- The compact dimension allowance on the largest physical trial graph. -/
def phaseDimension (G : Network n m) : ℕ := (1+SparseNewton.k n m)*(1+G.nV+2*G.nE)

private theorem lift_local_bound {H : Network n m} {d : Fin H.nE → ℕ}
    (h : Within G.nV (2*G.nE) H d) {ops : ℕ}
    (bound : ops ≤ 4000000*(graphSize H)^2*((graphSize H).sqrt+1)*
      logFactor (graphSize H) (BoundedQuery.upper d)) :
    ops ≤ 4000000*(phaseDimension G)^2*((phaseDimension G).sqrt+1)*
      (2 + Nat.clog 2 (phaseDimension G)) := by
  have edges : H.nE ≤ 2*G.nE := (Nat.le_add_right _ _).trans h.slots
  have grow : graphSize H ≤ phaseDimension G :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left h.vertices 1) edges)
  have u := BoundedQuery.upper_le d 1 h.unit
  have stop := Nat.clog_mono_right 2 (Nat.add_le_add_right u 1)
  have base : Nat.clog 2 (1+1) = 1 := Nat.clog_eq_one le_rfl le_rfl
  rw [base] at stop
  have log : logFactor (graphSize H) (BoundedQuery.upper d) ≤ 2 + Nat.clog 2 (phaseDimension G) := by
    have := Nat.clog_mono_right 2 grow
    unfold logFactor
    omega
  exact bound.trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 4000000 (Nat.pow_le_pow_left grow 2))
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt grow) 1)) log)

/-- The scalar backend, the initial query, all successful and failed
pairings, and the stopping scan are fixed by the input graph. -/
def boundedPhase (hn : 0 < n) (hm : 0 < m) (G : Network n m) (c : Fin G.nE → ℕ) :=
  phaseWork (fun H => BoundedQuery.scalarReport (G:=H) hn hm) G c

/-- Original-input bound on the sum of all reported scalar operations for
the entire physical split phase. D includes the logarithmic encoding of the
terminal names. The final topology, paths of edits, and calls agree with
the unmetered phase. This statement counts the scalar evaluations. -/
theorem boundedPhase_spec (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) (unit : ∀ e, c e ≤ 1) :
    let D := phaseDimension G
    let W := fun H : Network n m => BoundedQuery.value (G:=H) hn hm
    let out := boundedPhase hn hm G c
    out.value = phase W G c ∧ W out.value.graph out.value.capacity = W G c ∧
    (∀ v, ∀ P : FourFork out.value.graph out.value.capacity v,
      queryScan W (W out.value.graph out.value.capacity) P = none) ∧
    out.ops ≤ (1+3*G.nV+6*G.nE)*(4000000*D^2*(D.sqrt+1)*(2+Nat.clog 2 D)) := by
  let F := fun H : Network n m => BoundedQuery.scalarReport (G:=H) hn hm
  let W := fun H : Network n m => BoundedQuery.value (G:=H) hn hm
  let D := phaseDimension G
  obtain ⟨same, work⟩ := phaseWork_spec F G c unit
    (4000000*D^2*(D.sqrt+1)*(2+Nat.clog 2 D))
    (fun H d h => lift_local_bound h (BoundedQuery.scalarReport_bound hn hm d))
  change (boundedPhase hn hm G c).value = phase W G c at same
  refine ⟨same, ?_, ?_, work⟩
  · dsimp only
    rw [same]
    exact phase_value W G c
  · dsimp only
    rw [same]
    exact phase_no_split W (fun H => BoundedQuery.exact_value (G:=H) hn hm) G c

/-- All scalar evaluations in the phase cost Õ(s^(7/2)) on the original
physical input, including terminal encoding, with s = 1 + V + 2E. -/
theorem boundedPhase_physical (hn : 0 < n) (hm : 0 < m) (G : Network n m)
    (c : Fin G.nE → ℕ) (unit : ∀ e, c e ≤ 1) :
    let s := 1 + G.nV + 2*G.nE
    (boundedPhase hn hm G c).ops ≤ 3840000000*s^3*(s.sqrt+1)*(1+Nat.clog 2 s)^4 := by
  let s := 1 + G.nV + 2*G.nE
  let B := 1280000000*s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4
  have localBound (H : Network n m) (d : Fin H.nE → ℕ) (h : Within G.nV (2*G.nE) H d) :
      (BoundedQuery.scalarReport hn hm d).ops ≤ B := by
    have edges : H.nE ≤ 2*G.nE := (Nat.le_add_right _ _).trans h.slots
    have size : 1 + H.nV + H.nE ≤ s := Nat.add_le_add (Nat.add_le_add_left h.vertices 1) edges
    have cap (e) : d e ≤ 4*H.nE+1 := (h.unit e).trans (by omega)
    apply (BoundedQuery.scalarReport_physical hn hm d cap).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 2))
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt size) 1))
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 size) 1) 4)
  have cost := (phaseWork_spec (fun H => BoundedQuery.scalarReport (G:=H) hn hm)
    G c unit B localBound).2
  have count : 1+3*G.nV+6*G.nE ≤ 3*s := by dsimp [s]; omega
  exact (cost.trans (Nat.mul_le_mul_right B count)).trans_eq (by dsimp [B,s]; ring)

end Multiflow.DoubleClique.Island.ForkPhaseWork
