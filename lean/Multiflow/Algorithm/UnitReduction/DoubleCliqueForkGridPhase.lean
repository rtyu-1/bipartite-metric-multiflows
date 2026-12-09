import Multiflow.Algorithm.PathRecovery.DoubleCliqueForkCountRead
import Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! An executable half-grid recursion on stable-ID fork splits. The leaf is
called once, after the last scan, and its actual rows are lifted through the
successful pairings in reverse order. Reconstructing a split needs no LP
query. The reported scalar cost is that of the physical persistent phase. -/
namespace Multiflow.DoubleClique.Island.ForkGridPhase
open GeneratorAssembly PersistentForkLoop ForkValueScan ForkPhaseWork EdgePriceQuery OptimizedPricing
open private optimal_value from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkValueScan
open private runWork scanWork scanWork_spec lift_local_bound within_split from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
variable {n m k : ℕ}

abbrev Answer (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) :=
  {rows : Counts G // Optimal G c (interpret k rows)}

abbrev Leaf (n m k : ℕ) := (G : Network n m) → (c : Fin G.nE → ℕ) →
  (∀ e,c e≤1) → InnerEuler G c → (base : ℕ) →
  (∀ F, Optimal G c F → (base:ℝ)=2*value F) → Answer G c k

structure Report (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) where
  answer : Answer G c k
  positive : ∀ a∈answer.val,0<a.2
  scalarOps : ℕ
  readOps : ℕ

private def finished {G : Network n m} {c : Fin G.nE → ℕ} (a : Answer G c k) (q : ℕ) : Report G c k :=
  ⟨⟨RawPaths.positiveCounts a.val,RawPaths.positiveCounts_optimal a.property⟩,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,q,0⟩

private abbrev F (hn : 0<n) (hm : 0<m) : Backend n m :=
  fun G => BoundedQuery.scalarReport (G:=G) hn hm

private theorem attained (hn : 0<n) (hm : 0<m) {G : Network n m} {c : Fin G.nE → ℕ}
    {base : ℕ} (h : values (F hn hm) G c=base) (stock : Stock G) (opt : Optimal G c stock) :
    (base:ℝ)=2*value stock := by
  rw [←h]
  exact optimal_value (values (F hn hm)) (fun H => BoundedQuery.exact_value (G:=H) hn hm)
    (pinned_minmax G hn hm) opt

/-- The metered sweep returns exactly the same hit and queue as the physical
persistent scanner. The bound on its local graph supplies no runtime input. -/
theorem scan_eq (hn : 0<n) (hm : 0<m) (base : ℕ) (G : Network n m) (c : Fin G.nE → ℕ)
    (vs : List (Fin G.nV)) (unit : ∀e,c e≤1) :
    (scanWork (F hn hm) base G c vs).value=PersistentForkLoop.scan (values (F hn hm)) base G c vs := by
  have edges : ∑ e,c e ≤ G.nE :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => unit e)).trans_eq (by simp)
  have init : Within G.nV (2*G.nE) G c := ⟨le_rfl,by omega,unit⟩
  exact (scanWork_spec (F hn hm) base vs init
    (fun H d h => lift_local_bound h (BoundedQuery.scalarReport_bound hn hm d))).1

private theorem found (hn : 0<n) (hm : 0<m) {G : Network n m} {c : Fin G.nE → ℕ}
    (base : ℕ) (pending : List (Fin G.nV)) (unit : ∀ e,c e≤1) (hit : Hit G c)
    (eq : (scanWork (F hn hm) base G c pending).value.hit=some hit) :
    values (F hn hm) (queryGraph hit.split) (queryCapacity hit.split) = base :=
  scan_hit _ base pending hit (by simpa only [scan_eq hn hm base G c pending unit] using eq)

open private scan_stop_pending scan_skipped cache_next from Multiflow.Complexity.Recursion.DoubleCliquePersistentForkLoop

theorem closed_of_miss (hn : 0<n) (hm : 0<m) {G : Network n m} {c : Fin G.nE → ℕ}
    {base : ℕ} (vs : List (Fin G.nV)) (unit : ∀e,c e≤1) (initial : values (F hn hm) G c=base)
    (cache : Cached (values (F hn hm)) G c vs)
    (miss : (scanWork (F hn hm) base G c vs).value.hit=none) :
    ∀ v,∀ D : FourFork G c v, queryScan (values (F hn hm)) base D=none := by
  rw [scan_eq hn hm base G c vs unit] at miss
  have empty := scan_stop_pending (values (F hn hm)) base vs miss
  have done := scan_skipped (values (F hn hm)) (fun H => BoundedQuery.exact_value (G:=H) hn hm)
    base vs initial cache
  intro v D
  rw [←initial]
  exact done v (by rw [empty];simp) (by intro h hit; rw [miss] at hit; contradiction) D

theorem cache_of_hit (hn : 0<n) (hm : 0<m) {G : Network n m} {c : Fin G.nE → ℕ}
    {base : ℕ} (vs : List (Fin G.nV)) (unit : ∀e,c e≤1) (initial : values (F hn hm) G c=base)
    (cache : Cached (values (F hn hm)) G c vs) (h : Hit G c)
    (hit : (scanWork (F hn hm) base G c vs).value.hit=some h) :
    Cached (values (F hn hm)) (queryGraph h.split) (queryCapacity h.split)
      (nextPending (G:=G) h (scanWork (F hn hm) base G c vs).value.pending) := by
  rw [scan_eq hn hm base G c vs unit] at hit ⊢
  exact cache_next (values (F hn hm)) (fun H => BoundedQuery.exact_value (G:=H) hn hm)
    base vs h initial cache hit

private theorem child_unit {G : Network n m} {c : Fin G.nE → ℕ} {v}
    (P : FourFork G c v) (unit : ∀ e,c e≤1) : ∀ j,queryCapacity P j ≤ 1 := by
  intro j
  refine Fin.addCases (fun e => ?_) (fun i => ?_) j
  · simp only [queryCapacity,Fin.addCases_left]
    split <;> first | exact unit _ | decide
  · simp [queryCapacity]

private def drive (hn : 0<n) (hm : 0<m) (leaf : Leaf n m k) (base : ℕ) :
    ℕ → (G : Network n m) → (c : Fin G.nE → ℕ) → List (Fin G.nV) →
      (∀ e,c e≤1) → InnerEuler G c → values (F hn hm) G c=base → Report G c k
  | 0,G,c,_,u,eu,parent => finished (leaf G c u eu base (attained hn hm parent)) 0
  | fuel+1,G,c,vs,u,eu,parent =>
    let q := scanWork (F hn hm) base G c vs
    match hit : q.value.hit with
    | none => finished (leaf G c u eu base (attained hn hm parent)) q.ops
    | some h =>
      let child := found hn hm base vs u h hit
      let tail := drive hn hm leaf base fuel (queryGraph h.split) (queryCapacity h.split)
        (nextPending (G:=G) h q.value.pending) (child_unit h.split u)
        (ForkCountRead.innerEuler h.split eu) child
      let answer := ForkCountRead.recover h.split (values (F hn hm))
        (fun H => BoundedQuery.exact_value (G:=H) hn hm) (fun H => pinned_minmax H hn hm)
        (child.trans parent.symm) tail.answer.val tail.answer.property
      let physical := ForkCountRead.readWithWork h.split tail.answer.val
      ⟨⟨physical.1,answer.property⟩,ForkCountRead.read_positive h.split _ tail.positive,
        q.ops+tail.scalarOps,tail.readOps+physical.2⟩

private theorem drive_ops (hn : 0<n) (hm : 0<m) (leaf : Leaf n m k)
    (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (vs : List (Fin G.nV))
    (u : ∀ e,c e≤1) (eu : InnerEuler G c) (parent : values (F hn hm) G c=base) :
    (drive hn hm leaf base fuel G c vs u eu parent).scalarOps =
      (runWork (F hn hm) base fuel G c vs).ops := by
  induction fuel generalizing G with
  | zero => rfl
  | succ fuel ih =>
    simp only [drive,runWork]
    split
    · next hit => simp [hit,finished]
    · next h hit =>
      dsimp only
      rw [ih]
      simp [hit]

private theorem base_eq (hn : 0<n) (hm : 0<m) {G : Network n m} {c : Fin G.nE → ℕ}
    {base : ℕ} (cert : ∀ J, Optimal G c J → (base:ℝ)=2*value J) : values (F hn hm) G c=base := by
  obtain ⟨J,opt,valueEq⟩ := (BoundedQuery.physical_optimum hn hm c).1
  have eq : (BoundedQuery.value hn hm c:ℝ)=(base:ℝ) := valueEq.trans (cert J opt).symm
  exact_mod_cast eq

/-- Reuse the initiating certificate's doubled objective; only the actual
pairing probes execute, and the terminal leaf gets this same value. -/
def solveAtValue (hn : 0<n) (hm : 0<m) (leaf : Leaf n m k) (G : Network n m) (c : Fin G.nE → ℕ)
    (u : ∀ e,c e≤1) (eu : InnerEuler G c) (base : ℕ)
    (cert : ∀ J, Optimal G c J → (base:ℝ)=2*value J) : Report G c k :=
  drive hn hm leaf base ((∑ e,c e)+1) G c (List.finRange G.nV) u eu (base_eq hn hm cert)

def solve (hn : 0<n) (hm : 0<m) (leaf : Leaf n m k) (G : Network n m) (c : Fin G.nE → ℕ)
    (u : ∀ e,c e≤1) (eu : InnerEuler G c) : Report G c k :=
  let first := F hn hm G c
  let out := drive hn hm leaf first.value ((∑ e,c e)+1) G c (List.finRange G.nV) u eu rfl
  {out with scalarOps := first.ops+out.scalarOps}

theorem solve_scalar_eq (hn : 0<n) (hm : 0<m) (leaf : Leaf n m k) (G : Network n m)
    (c : Fin G.nE → ℕ) (u : ∀ e,c e≤1) (eu : InnerEuler G c) :
    (solve hn hm leaf G c u eu).scalarOps=(boundedPhase hn hm G c).ops := by
  unfold solve boundedPhase phaseWork
  dsimp only
  rw [drive_ops]

theorem solve_scalarOps (hn : 0<n) (hm : 0<m) (leaf : Leaf n m k) (G : Network n m)
    (c : Fin G.nE → ℕ) (u : ∀ e,c e≤1) (eu : InnerEuler G c) :
    let s := 1+G.nV+2*G.nE
    (solve hn hm leaf G c u eu).scalarOps ≤ 3840000000*s^3*(s.sqrt+1)*(1+Nat.clog 2 s)^4 := by
  rw [solve_scalar_eq]
  exact boundedPhase_physical hn hm G c u

private theorem drive_read {V M : ℕ} (hn : 0<n) (hm : 0<m) (hk : 0<k) (leaf : Leaf n m k)
    (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (vs : List (Fin G.nV))
    (u : ∀ e,c e≤1) (eu : InnerEuler G c) (parent : values (F hn hm) G c=base)
    (room : Within V M G c) :
    (drive hn hm leaf base fuel G c vs u eu parent).readOps ≤ fuel*(V*(n+m)+(V+15)*(k*M)) := by
  induction fuel generalizing G with
  | zero => simp [drive,finished]
  | succ fuel ih =>
    simp only [drive]
    split
    · exact Nat.zero_le _
    · next h hit =>
      let p := h.split
      let q := scanWork (F hn hm) base G c vs
      let t := drive hn hm leaf base fuel (queryGraph p) (queryCapacity p)
        (nextPending (G:=G) h q.value.pending) (child_unit p u) (ForkCountRead.innerEuler p eu)
        (found hn hm base vs u h hit)
      have child := within_split room p
      have tail := ih (queryGraph p) (queryCapacity p) (nextPending (G:=G) h q.value.pending) (child_unit p u) (ForkCountRead.innerEuler p eu)
        (found hn hm base vs u h hit) child
      have read := ForkCountRead.read_work p hk t.answer.val t.positive u t.answer.property.1
      have vertices := room.vertices
      have edges : G.nE+2 ≤ M := (Nat.le_add_right _ _).trans child.slots
      have oneStep :=  read.trans (Nat.add_le_add (Nat.mul_le_mul_right _ vertices)
        (Nat.mul_le_mul (Nat.add_le_add_right vertices 15) (Nat.mul_le_mul_left k edges)))
      change t.readOps+(ForkCountRead.readWithWork p t.answer.val).2≤_
      rw [Nat.succ_mul]
      exact Nat.add_le_add tail oneStep

/-- All loop-erasure and packet-read charges at all successful splits are
cubic in the original unit graph size at fixed grid, independent of the
leaf query and of the number of grid solutions. -/
theorem solve_readOps (hn : 0<n) (hm : 0<m) (hk : 0<k) (leaf : Leaf n m k) (G : Network n m)
    (c : Fin G.nE → ℕ) (u : ∀ e,c e≤1) (eu : InnerEuler G c) :
    (solve hn hm leaf G c u eu).readOps ≤
      (G.nE+1)*(G.nV*(n+m)+(G.nV+15)*(k*(2*G.nE))) := by
  have edges : ∑ e,c e ≤ G.nE :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => u e)).trans_eq (by simp)
  have init : Within G.nV (2*G.nE) G c := ⟨le_rfl,by omega,u⟩
  exact (drive_read hn hm hk leaf _ _ G c (List.finRange G.nV) u eu rfl init).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right edges 1))

theorem solveAtValue_work (hn : 0<n) (hm : 0<m) (hk : 0<k) (leaf : Leaf n m k)
    (G : Network n m) (c : Fin G.nE → ℕ) (u : ∀e,c e≤1) (eu : InnerEuler G c) (base : ℕ)
    (cert : ∀ J, Optimal G c J → (base:ℝ)=2*value J) :
    let s := 1+G.nV+2*G.nE
    let out := solveAtValue hn hm leaf G c u eu base cert
    out.scalarOps ≤ 3840000000*s^3*(s.sqrt+1)*(1+Nat.clog 2 s)^4 ∧
    out.readOps ≤ (G.nE+1)*(G.nV*(n+m)+(G.nV+15)*(k*(2*G.nE))) := by
  obtain rfl : values (F hn hm) G c=base := base_eq hn hm cert
  exact ⟨(Nat.le_add_left _ _).trans (solve_scalarOps hn hm leaf G c u eu),
    solve_readOps hn hm hk leaf G c u eu⟩

end Multiflow.DoubleClique.Island.ForkGridPhase
