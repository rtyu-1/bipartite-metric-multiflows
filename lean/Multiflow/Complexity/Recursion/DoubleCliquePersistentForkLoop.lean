import Mathlib.Data.Finset.Sort
import Multiflow.Algorithm.UnitReduction.DoubleCliquePhysicalForks
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkCoreScan
import Multiflow.Complexity.Recursion.DoubleCliquePersistentScan

/-! The running fork worklist on stable physical IDs. A successful vertex
pays only for the pairings tested up to the first equality and exposes its
four neighbors. Failed vertices disappear from the pending suffix. -/
namespace Multiflow.DoubleClique.Island.PersistentForkLoop
open EdgePriceQuery ForkValueScan PersistentScan
open private incident mem_incident distinct portIndex portIndex_bijective from
  Multiflow.Algorithm.UnitReduction.DoubleCliquePhysicalForks

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- Read a fork at a single vertex. Local tests allow isolated vertices and
dead edge records from earlier splits to stay in the physical ID space. -/
def readFork (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) : Option (FourFork G c v) := by
  let L := incident G c v
  if ord : ∀ t, v ≠ G.terminal t then
    if size : L.length = 4 then
      if valid : ∀ e ∈ L, c e = 1 ∧ G.edge e ≠ (v,v) then
        let index (p : FourPorts) : Fin L.length := Fin.cast size.symm (portIndex p)
        let arm (p : FourPorts) := L.get (index p)
        have mem (p) := (mem_incident G c v (arm p)).mp (List.get_mem L (index p))
        let next (p) := if (G.edge (arm p)).1 = v then (G.edge (arm p)).2 else (G.edge (arm p)).1
        exact some {
          ordinary := ord
          arm := ⟨arm, fun i j h => portIndex_bijective.1
            (Fin.ext (congrArg (fun x : Fin L.length => x.val) ((distinct G c v).get_inj_iff.mp h)))⟩
          neighbor := next
          live := fun i => (valid _ (List.get_mem L (index i))).1
          away := by
            intro i h
            have no := (valid _ (List.get_mem L (index i))).2
            by_cases l : (G.edge (arm i)).1 = v
            · exact no (Prod.ext l (by simpa [next,l] using h))
            · exact l ((if_neg l).symm.trans h)
          joined := by
            intro i
            by_cases l : (G.edge (arm i)).1 = v
            · exact Or.inl (Prod.ext l (by simp [next,l]))
            · exact Or.inr (Prod.ext (by simp [next,l]) ((mem i).2.resolve_left l))
          cover := by
            intro e he inc
            obtain ⟨j,eq⟩ := List.mem_iff_get.mp ((mem_incident G c v e).mpr ⟨he,inc⟩)
            obtain ⟨i,hi⟩ := portIndex_bijective.2 (Fin.cast size j)
            have same : index i = j := Fin.ext (congrArg (fun x : Fin 4 => x.val) hi)
            exact ⟨i,by change L.get (index i) = e; simpa [same] using eq⟩ }
      else exact none
    else exact none
  else exact none

theorem readFork_some {v : Fin G.nV} (D : FourFork G c v) :
    ∃ Q, readFork G c v = some Q := by
  let L := incident G c v
  have mem (e) : e ∈ L ↔ ∃ i, D.arm i = e := by
    constructor
    · intro h
      exact D.cover _ ((mem_incident G c v e).mp h).1 ((mem_incident G c v e).mp h).2
    · rintro ⟨i,rfl⟩
      apply (mem_incident G c v _).mpr
      refine ⟨by rw [D.live]; decide,?_⟩
      rcases D.joined i with h | h <;> simp [h]
  have eq : L.toFinset = Finset.univ.map D.arm := by ext e; simp [mem]
  have four : L.length = 4 := by
    rw [← List.toFinset_card_of_nodup (distinct G c v),eq]
    simp
  have good : ∀ e ∈ L, c e = 1 ∧ G.edge e ≠ (v,v) := by
    intro e he
    obtain ⟨i,rfl⟩ := (mem _).mp he
    refine ⟨D.live i,?_⟩
    rcases D.joined i with h | h <;> simp [h,D.away i]
  dsimp only [L] at four good
  simp only [readFork,dif_pos D.ordinary,dif_pos four,dif_pos good]
  exact ⟨_,rfl⟩

/-- Only the queries evaluated by the short-circuit test are charged. -/
def test (base : ℕ) (eval : Fin 3 → ℕ) : Option (Fin 3) × ℕ :=
  if eval 0 = base then (some 0,1) else
  if eval 1 = base then (some 1,2) else
  if eval 2 = base then (some 2,3) else (none,3)

theorem test_spec (base : ℕ) (eval : Fin 3 → ℕ) :
    (test base eval).1 = choose base eval ∧ (test base eval).2 ≤ 3 := by
  unfold test choose
  split_ifs <;> decide

variable (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ)

structure Hit (G : Network n m) (c : Fin G.nE → ℕ) where
  vertex : Fin G.nV
  fork : FourFork G c vertex
  pairing : Fin 3

def Hit.split (hit : Hit G c) := hit.fork.permuted (permutation hit.pairing)

def probe (base : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) :
    Option (Hit G c) × ℕ :=
  match readFork G c v with
  | none => (none,0)
  | some D =>
    let q := test base fun i =>
      let P := D.permuted (permutation i)
      W (queryGraph P) (queryCapacity P)
    (q.1.map (fun i => ⟨v,D,i⟩),q.2)

private theorem probe_count (base : ℕ) (v : Fin G.nV) : (probe W base G c v).2 ≤ 3 := by
  unfold probe
  split
  · exact Nat.zero_le _
  · exact (test_spec _ _).2

private theorem probe_hit (base : ℕ) (v : Fin G.nV) (hit : Hit G c)
    (found : (probe W base G c v).1 = some hit) :
    W (queryGraph hit.split) (queryCapacity hit.split) = base := by
  unfold probe at found
  split at found
  · contradiction
  · next D _ =>
      obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp found
      rw [(test_spec _ _).1] at hi
      exact choose_sound hi

structure Scan (G : Network n m) (c : Fin G.nE → ℕ) where
  hit : Option (Hit G c)
  pending : List (Fin G.nV)
  calls : ℕ

def scan (base : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) :
    List (Fin G.nV) → Scan G c
  | [] => ⟨none,[],0⟩
  | v :: vs =>
    let p := probe W base G c v
    match p.1 with
    | some hit => ⟨some hit,vs,p.2⟩
    | none =>
      let tail :=  scan base G c vs
      ⟨tail.hit,tail.pending,p.2 + tail.calls⟩

theorem scan_count (base : ℕ) (vs : List (Fin G.nV)) :
    let out := scan W base G c vs
    out.calls + 3*out.pending.length ≤ 3*vs.length := by
  induction vs with
  | nil => simp [scan]
  | cons v vs ih =>
    have h := probe_count W (G := G) (c := c) base v
    simp only [scan,List.length_cons]
    split <;> dsimp at * <;> omega

theorem scan_hit (base : ℕ) (vs : List (Fin G.nV)) (hit : Hit G c)
    (found : (scan W base G c vs).hit = some hit) :
    W (queryGraph hit.split) (queryCapacity hit.split) = base := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    simp only [scan] at found
    split at found
    · next foundNow => exact probe_hit W base v hit (foundNow.trans found)
    · exact ih found

/-- The next queue contains the unconsumed suffix and the affected
neighbors, each at most once, in physical vertex order. -/
def nextPending (hit : Hit G c) (rest : List (Fin G.nV)) :=
  (requeue hit.split rest.toFinset).sort (· ≤ ·)

theorem nextPending_length (hit : Hit G c) (rest : List (Fin G.nV)) :
    (nextPending (G := G) hit rest).length ≤ rest.length+4 := by
  unfold nextPending
  rw [Finset.length_sort]
  exact (requeue_card hit.split rest.toFinset).trans (Nat.add_le_add_right (List.toFinset_card_le _) 4)

structure Output (n m : ℕ) where
  graph : Network n m
  capacity : Fin graph.nE → ℕ
  pending : List (Fin graph.nV)
  edits : List (ℕ × Fin 3)
  calls : ℕ

/-- Resume after each success using the new physical graph, the previous
base value and only the updated queue. Fuel bounds the number of edits. -/
def run (base : ℕ) : ℕ → (G : Network n m) → (c : Fin G.nE → ℕ) →
    List (Fin G.nV) → Output n m
  | 0,G,c,vs => ⟨G,c,vs,[],0⟩
  | fuel+1,G,c,vs =>
    let out := scan W base G c vs
    match out.hit with
    | none => ⟨G,c,[],[],out.calls⟩
    | some hit =>
      let tail :=  run base fuel (queryGraph hit.split) (queryCapacity hit.split) (nextPending (G := G) hit out.pending)
      {tail with edits := (hit.vertex.val,hit.pairing) :: tail.edits, calls := out.calls + tail.calls}

/-- For the whole run (including the terminal unsuccessful scan), each
initial vertex costs three scalar calls, each actual split costs at most twelve more. -/
theorem run_count (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (vs : List (Fin G.nV)) :
    let out := run W base fuel G c vs
    out.calls + 3*out.pending.length ≤ 3*vs.length + 12*out.edits.length := by
  induction fuel generalizing G with
  | zero => simp [run]
  | succ fuel ih =>
    have h := scan_count W (c := c) base vs
    simp only [run]
    split
    · dsimp at *; omega
    · next hit _ =>
      have next := nextPending_length hit (scan W base G c vs).pending
      have tail := ih (queryGraph hit.split) (queryCapacity hit.split) (nextPending (G := G) hit (scan W base G c vs).pending)
      simp only [List.length_cons]
      dsimp at *
      omega

theorem run_value (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (vs : List (Fin G.nV))
    (initial : W G c = base) :
    let out := run W base fuel G c vs
    W out.graph out.capacity = base := by
  induction fuel generalizing G with
  | zero => exact initial
  | succ fuel ih =>
    simp only [run]
    split
    · exact initial
    · next hit found => exact ih _ _ _ (scan_hit W base vs hit found)

private theorem capacity_drop (hit : Hit G c) :
    (∑ e, queryCapacity hit.split e) + 2 = ∑ e, c e := by
  have h := liveSize_split hit.split
  change G.nV + (∑ e, queryCapacity hit.split e) + 2 = G.nV + ∑ e, c e at h
  omega

theorem run_capacity (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (vs : List (Fin G.nV)) :
    let out := run W base fuel G c vs
    (∑ e, out.capacity e) + 2*out.edits.length = ∑ e, c e := by
  induction fuel generalizing G with
  | zero => simp [run]
  | succ fuel ih =>
    simp only [run]
    split
    · simp
    · next hit _ =>
      have h := ih (queryGraph hit.split) (queryCapacity hit.split)
        (nextPending (G := G) hit (scan W base G c vs).pending)
      have drop := capacity_drop hit
      simp only [List.length_cons]
      dsimp at *
      omega

/-- Initialize once from the input; charge the base value query as well. -/
def phase (G : Network n m) (c : Fin G.nE → ℕ) : Output n m :=
  let out := run W (W G c) ((∑ e, c e) + 1) G c (List.finRange G.nV)
  {out with calls := 1 + out.calls}

/-- Every tested query in the entire lossless-split phase, including
initialization and the last unsuccessful scan, is counted. -/
theorem phase_calls (G : Network n m) (c : Fin G.nE → ℕ) :
    (phase W G c).calls ≤ 1 + 3*G.nV + 6*(∑ e, c e) := by
  have count := run_count W (W G c) ((∑ e, c e) + 1) G c (List.finRange G.nV)
  have size := run_capacity W (W G c) ((∑ e, c e) + 1) G c (List.finRange G.nV)
  dsimp at count size
  simp only [List.length_finRange] at count
  dsimp [phase]
  omega

theorem phase_calls_unit (G : Network n m) (c : Fin G.nE → ℕ) (unit : ∀ e, c e ≤ 1) :
    (phase W G c).calls ≤ 1 + 3*G.nV + 6*G.nE := by
  have size : ∑ e, c e ≤ G.nE := calc
    _ ≤ ∑ _e : Fin G.nE, 1 := Finset.sum_le_sum (fun e _ => unit e)
    _ = _ := by simp
  have h := phase_calls W G c
  omega

theorem phase_value (G : Network n m) (c : Fin G.nE → ℕ) :
    W (phase W G c).graph (phase W G c).capacity = W G c :=
  run_value W _ _ _ _ _ rfl

variable (exactW : ∀ H, ExactValue H (W H))

include exactW in
private theorem same_fail {v : Fin G.nV} (D Q : FourFork G c v)
    (fail : queryScan W (W G c) D = none) : queryScan W (W G c) Q = none := by
  rw [queryScan_eq W exactW _,scan_none_iff W exactW] at fail ⊢
  intro σ
  obtain ⟨τ,eq⟩ := ForkCoreScan.reorders D (Q.permuted σ)
  rw [← eq]
  exact fail τ

include exactW in
private theorem probe_miss (v : Fin G.nV) (Q : FourFork G c v)
    (miss : (probe W (W G c) G c v).1 = none) : queryScan W (W G c) Q = none := by
  obtain ⟨D,hd⟩ := readFork_some Q
  apply same_fail W exactW D Q
  simp only [probe,hd,Option.map_eq_none_iff] at miss
  simpa only [queryScan, (test_spec _ _).1] using miss

private theorem probe_vertex (base : ℕ) (v : Fin G.nV) (hit : Hit G c)
    (found : (probe W base G c v).1 = some hit) : hit.vertex = v := by
  unfold probe at found
  split at found
  · contradiction
  · obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp found
    rfl

private theorem probe_pairing (base : ℕ) (v : Fin G.nV) (hit : Hit G c)
    (found : (probe W base G c v).1 = some hit) :
    queryScan W base hit.fork = some hit.pairing := by
  unfold probe at found
  split at found
  · contradiction
  · obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp found
    simpa only [queryScan,(test_spec _ _).1] using hi

theorem scan_pairing (base : ℕ) (vs : List (Fin G.nV)) (hit : Hit G c)
    (found : (scan W base G c vs).hit = some hit) :
    queryScan W base hit.fork = some hit.pairing := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    simp only [scan] at found
    split at found
    · next localHit => exact probe_pairing W base v hit (localHit.trans found)
    · exact ih found

include exactW in
/-- The compact, vertex-deleting graph of the returned edit is the child
from which the existing reconstruction theorem lifts a grid optimum. -/
theorem scan_compact_step (dual : ∀ H : Network n m, PinnedDuality H) {k : ℕ} (hk : 0 < k)
    (vs : List (Fin G.nV)) (hit : Hit G c) (found : (scan W (W G c) G c vs).hit = some hit) :
    hit.split.network.nV < G.nV ∧ (GridOpt hit.split.network hit.split.capacity k → GridOpt G c k) := by
  have foundPair := scan_pairing W (W G c) vs hit found
  rw [queryScan_eq W exactW] at foundPair
  exact ForkValueScan.recursive_step W exactW hit.fork dual hk foundPair

/-- Every vertex omitted by the queue has already failed, in any ordering
of its four physical edge IDs. -/
def Cached (G : Network n m) (c : Fin G.nE → ℕ) (vs : List (Fin G.nV)) : Prop :=
  ∀ v, v ∉ vs → ∀ D : FourFork G c v, queryScan W (W G c) D = none

include exactW in
private theorem scan_skipped (base : ℕ) (vs : List (Fin G.nV)) (initial : W G c = base)
    (old : Cached W G c vs) :
    let out := scan W base G c vs
    ∀ w, w ∉ out.pending → (∀ hit, out.hit = some hit → w ≠ hit.vertex) →
      ∀ D : FourFork G c w, queryScan W (W G c) D = none := by
  subst base
  induction vs with
  | nil => exact fun w hw _ => old w hw
  | cons v vs ih =>
    cases p : (probe W (W G c) G c v).1 with
    | none =>
      have next : Cached W G c vs := by
        intro w hw D
        by_cases eq : w = v
        · subst w; exact probe_miss W exactW v D p
        · exact old w (by simp [eq,hw]) D
      simpa only [scan,p] using ih next
    | some hit =>
      simp only [scan,p]
      intro w hw different D
      have ne : w ≠ v := (probe_vertex W _ v hit p) ▸ different hit rfl
      exact old w (by simp [ne,hw]) D

private theorem scan_stop_pending (base : ℕ) (vs : List (Fin G.nV))
    (miss : (scan W base G c vs).hit = none) : (scan W base G c vs).pending = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases p : (probe W base G c v).1 with
    | some hit => simp [scan,p] at miss
    | none => exact (by simpa [scan,p] using ih (by simpa [scan,p] using miss))

/-- Every live arm of a surviving remote vertex already occurred on the
parent with the same physical ID and endpoints. -/
theorem remote_parent_fork (P : FourFork G c v) (w : Fin G.nV)
    (distinct : w ≠ v) (far : w ∉ neighbors P)
    (Q : FourFork (queryGraph P) (queryCapacity P) w) : Nonempty (FourFork G c w) := by
  classical
  have away (i : FourPorts) : P.neighbor i ≠ w := fun h =>
    far (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have old (i : FourPorts) : ∃ e : Fin G.nE, e.castAdd 2 = Q.arm i := by
    have id (j : Fin (G.nE + 2)) :
        (queryGraph P).Joins j w (Q.neighbor i) → ∃ e : Fin G.nE, e.castAdd 2 = j := by
      refine Fin.addCases (fun e _ => ⟨e, rfl⟩) (fun k joins => ?_) j
      rcases joins with h | h
      · exact (away (k,false) (by simpa [queryGraph] using congrArg Prod.fst h)).elim
      · exact (away (k,true) (by simpa [queryGraph] using congrArg Prod.snd h)).elim
    exact id _ (Q.joined i)
  choose arm key using old
  have kept (e : Fin G.nE) (hc : 0 < c e)
      (hw : (G.edge e).1 = w ∨ (G.edge e).2 = w) : ForkRows.kept (v := v) e := by
    by_contra h
    have hv : (G.edge e).1 = v ∨ (G.edge e).2 = v := by unfold ForkRows.kept at h; tauto
    obtain ⟨i,rfl⟩ := P.cover e hc hv
    rcases P.joined i with h | h <;> simp [h, Ne.symm distinct, away] at hw
  refine ⟨{
    ordinary := Q.ordinary
    arm := ⟨arm, ?_⟩
    neighbor := Q.neighbor
    live := ?_
    away := Q.away
    joined := ?_
    cover := ?_
  }⟩
  · intro i j h
    exact Q.arm.injective ((key i).symm.trans ((congrArg (Fin.castAdd 2) h).trans (key j)))
  · intro i
    have h := Q.live i
    rw [← key i] at h
    by_cases keep : ForkRows.kept (v := v) (arm i)
    · simpa [queryCapacity,keep] using h
    · simp [queryCapacity,keep] at h
  · intro i
    have h := Q.joined i
    rw [← key i] at h
    simpa [Network.Joins,queryGraph] using h
  · intro e hc hw
    have keep := kept e hc hw
    obtain ⟨i, atEdge⟩ := Q.cover (e.castAdd 2) (by simpa [queryCapacity,keep] using hc)
      (by simpa [queryGraph] using hw)
    exact ⟨i, Fin.castAdd_inj.mp ((key i).trans atEdge)⟩

/-- The erased center has no live incidence in the split graph. -/
theorem no_fork_at_center (P : FourFork G c v) :
    ¬ Nonempty (FourFork (queryGraph P) (queryCapacity P) v) := by
  rintro ⟨Q⟩
  let i : FourPorts := (0,false)
  have impossible (j : Fin (G.nE+2)) :
      0 < queryCapacity P j → (queryGraph P).Joins j v (Q.neighbor i) → False := by
    refine Fin.addCases (fun e hc hj => ?_) (fun k _ hj => ?_) j
    · by_cases keep : ForkRows.kept (v := v) e
      · have old : G.Joins e v (Q.neighbor i) := by simpa [Network.Joins,queryGraph] using hj
        rcases old with h | h
        · exact keep.1 (congrArg Prod.fst h)
        · exact keep.2 (congrArg Prod.snd h)
      · simp [queryCapacity,keep] at hc
    · rcases hj with h | h
      · exact P.away (k,false) (by simpa [queryGraph] using congrArg Prod.fst h)
      · exact P.away (k,true) (by simpa [queryGraph] using congrArg Prod.snd h)
  exact impossible (Q.arm i) (by rw [Q.live]; decide) (Q.joined i)

include exactW in
private theorem cache_next (base : ℕ) (vs : List (Fin G.nV)) (hit : Hit G c)
    (initial : W G c = base) (old : Cached W G c vs)
    (found : (scan W base G c vs).hit = some hit) :
    Cached W (queryGraph hit.split) (queryCapacity hit.split)
      (nextPending (G := G) hit (scan W base G c vs).pending) := by
  intro w absent Q
  have missing : w ∉ requeue hit.split (scan W base G c vs).pending.toFinset := by
    simpa only [nextPending,Finset.mem_sort] using absent
  by_cases eq : w = hit.vertex
  · subst w; exact (no_fork_at_center hit.split ⟨Q⟩).elim
  have far : w ∉ neighbors hit.split := fun h => missing (Finset.mem_union_right _ h)
  obtain ⟨D⟩ := remote_parent_fork hit.split w eq far Q
  have suffix : w ∉ (scan W base G c vs).pending := fun h =>
    missing (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,List.mem_toFinset.mpr h⟩))
  have inherited := scan_skipped W exactW base vs initial old w suffix
    (fun other same => by obtain rfl := Option.some.inj (found.symm.trans same); exact eq) D
  have preserve := (scan_hit W base vs hit found).trans initial.symm
  exact same_fail W exactW _ Q (queryScan_none_after_split W exactW hit.split D eq far preserve inherited)

private def NoSplit (out : Output n m) : Prop :=
  ∀ w, ∀ Q : FourFork out.graph out.capacity w, queryScan W (W out.graph out.capacity) Q = none

include exactW in
/-- With more fuel than the remaining capacity, exhaustion cannot interrupt
the worklist. At termination all physical forks fail in every ordering. -/
theorem run_no_split (base fuel : ℕ) (G : Network n m) (c : Fin G.nE → ℕ)
    (vs : List (Fin G.nV)) (initial : W G c = base) (old : Cached W G c vs)
    (enough : (∑ e, c e) < fuel) :
    let out := run W base fuel G c vs
    ∀ w, ∀ Q : FourFork out.graph out.capacity w, queryScan W (W out.graph out.capacity) Q = none := by
  change NoSplit W (run W base fuel G c vs)
  induction fuel generalizing G with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    dsimp only
    cases found : (scan W base G c vs).hit with
    | none =>
      intro w Q
      apply scan_skipped W exactW base vs initial old w _ _ Q
      · simp [scan_stop_pending W base vs found]
      · simp [found]
    | some hit =>
      apply ih _ _ _ (scan_hit W base vs hit found) (cache_next W exactW base vs hit initial old found)
      have drop := capacity_drop hit
      omega

include exactW in
theorem phase_no_split (G : Network n m) (c : Fin G.nE → ℕ) :
    let out := phase W G c
    ∀ w, ∀ Q : FourFork out.graph out.capacity w, queryScan W (W out.graph out.capacity) Q = none := by
  apply run_no_split W exactW
  · rfl
  · intro v absent
    exact (absent (List.mem_finRange v)).elim
  · omega

end Multiflow.DoubleClique.Island.PersistentForkLoop
