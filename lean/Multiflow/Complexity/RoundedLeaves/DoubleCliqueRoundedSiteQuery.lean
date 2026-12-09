import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSiteCandidates

/-! A frozen physical vertex is classified by inspecting only its
candidate red roots. The actual rounded optimizer on the augmented graph
provides both the midpoint coordinates and their optimality witness. -/
namespace Multiflow.DoubleClique.Island.RoundedSiteQuery
open OptimizedPricing EdgePriceQuery LabelQuery AnchorQuery
open Multiflow.AlgorithmArithmeticSparse (Work)
open FrozenSiteQuery (Result)
open private bill_one from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSiteQuery
variable {n m : ℕ} {G : Network n m}

/-- Additional charge assigned at each physical scalar query. -/
abbrev Fee (n m : ℕ) := (H : Network n m) → (Fin H.nE → ℕ) → ℕ

def labels (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (fee : Fee n m) : Work (Pinned G) :=
  let out := RoundedPositiveCalls.labels hn hm c
  ⟨out.value,out.ops+fee G c⟩

private abbrev Hit (c : Fin G.nE → ℕ) (v : Fin G.nV) :=
  {z : Fin n × Fin m // ∃ f ∈ minimizers G c, f.val v = .midpoint z.1 z.2}

private def priced (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV) (a : Fin n) : Work (Pinned G) :=
  RoundedPositiveCalls.labels (G:=AnchorQuery.network G [(v,.inl a)]) hn hm (AnchorQuery.capacity c [(v,.inl a)])

private theorem priced_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV) (a : Fin n) :
    let f := (priced hn hm c v a).value
    f ∈ minimizers G c ∧ ∀ h ∈ minimizers G c, leftPrice a (f.val v) ≤ leftPrice a (h.val v) := by
  let f := (priced hn hm c v a).value
  have minAug := RoundedPositiveCalls.labels_minimize (G:=AnchorQuery.network G [(v,.inl a)]) hn hm (AnchorQuery.capacity c [(v,.inl a)])
  have cmp (h : Pinned G) : 5*bill c f+leftPrice a (f.val v) ≤ 5*bill c h+leftPrice a (h.val v) := by
    simpa only [bill_one] using (minimum_iff _ _).mp minAug h
  have four (s : Site n m) : leftPrice a s ≤ 4 := by
    cases s <;> simp [leftPrice] <;> split <;> decide
  have original : f ∈ minimizers G c := (minimum_iff c f).mpr fun h => by
    have := cmp h
    have := four (h.val v)
    omega
  change f ∈ minimizers G c ∧ ∀ h ∈ minimizers G c, leftPrice a (f.val v) ≤ leftPrice a (h.val v)
  exact ⟨original,fun h mh => by
    have same := ((minimum_iff c f).mp original h).antisymm ((minimum_iff c h).mp mh f)
    have := cmp h
    omega⟩

private def probe (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV) (a : Fin n)
    (fee : Fee n m := fun _ _ => 0) : Work (Option (Hit c v)) :=
  let p := priced hn hm c v a
  let charge := p.ops+1+fee (AnchorQuery.network G [(v,.inl a)]) (AnchorQuery.capacity c [(v,.inl a)])
  match site : p.value.val v with
  | .midpoint i j => ⟨some ⟨(i,j),p.value,(priced_spec hn hm c v a).1,site⟩,charge⟩
  | _ => ⟨none,charge⟩

private theorem probe_value (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (v : Fin G.nV) (a : Fin n)
    (fee : Fee n m) : (probe hn hm c v a fee).value=(probe hn hm c v a).value := by
  unfold probe
  dsimp only
  split <;> rfl

private theorem probe_miss (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV) (a : Fin n)
    (core : ∀ f ∈ minimizers G c,CoreSite (f.val v)) (miss : (probe hn hm c v a).value=none) :
    ∀ f ∈ minimizers G c, ∀ b, f.val v ≠ .midpoint a b := by
  let p := priced hn hm c v a
  obtain ⟨min,near⟩ := priced_spec hn hm c v a
  have kind := core p.value min
  intro f mf b mid
  have dist := near f mf
  change leftPrice a (p.value.val v) ≤ leftPrice a (f.val v) at dist
  rw [mid] at dist
  cases site : p.value.val v with
  | center => simp [site,leftPrice] at dist
  | midpoint i j =>
    change (priced hn hm c v a).value.val v = .midpoint i j at site
    unfold probe at miss
    dsimp only at miss
    split at miss <;> simp_all
  | left i => rw [site] at kind; cases kind
  | right j => rw [site] at kind; cases kind

private def scan (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV) :
    (xs : List (Fin n)) → (fee : Fee n m := fun _ _ => 0) → Work (Option (Hit c v))
  | [], _ => ⟨none,0⟩
  | a::as, fee =>
    let first := probe hn hm c v a fee
    match first.value with
    | some h => ⟨some h,first.ops⟩
    | none => let rest := scan hn hm c v as fee; ⟨rest.value,first.ops+rest.ops⟩

private theorem scan_value (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV)
    (as : List (Fin n)) (fee : Fee n m) : (scan hn hm c v as fee).value=(scan hn hm c v as).value := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have same := probe_value hn hm c v a fee
    cases hit : (probe hn hm c v a).value <;> simp [scan,same,hit,ih]

private theorem missed (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV)
    (core : ∀ f ∈ minimizers G c,CoreSite (f.val v)) (as : List (Fin n))
    (stop : (scan hn hm c v as).value=none) : ∀ a∈as, ∀ f∈minimizers G c, ∀ b,f.val v≠.midpoint a b := by
  induction as with
  | nil => simp
  | cons a as ih =>
    cases h : (probe hn hm c v a).value with
    | some k => simp [scan,h] at stop
    | none =>
      simp only [scan,h] at stop
      simpa only [List.forall_mem_cons] using And.intro (probe_miss hn hm c v a core h) (ih stop)

private theorem probe_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (unit : ∀ e,c e≤1) (v : Fin G.nV) (a : Fin n) :
    (probe hn hm c v a).ops ≤ RoundedPositiveCalls.allowance n m (2+G.nV+G.nE)+1 := by
  let as : List (Anchor G) := [(v,.inl a)]
  let H := AnchorQuery.network G as
  let cap := AnchorQuery.capacity c as
  have bound (e : Fin H.nE) : cap e ≤ 4*H.nE+1 := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) e
    · have u := unit i
      simp [cap,H,as,AnchorQuery.capacity,AnchorQuery.network] at *
      omega
    · change Fin 1 at i
      fin_cases i
      simp [cap,H,as,AnchorQuery.capacity,AnchorQuery.network,place]
  have line := RoundedPositiveCalls.labels_cost hn hm cap bound
  have size : 1+H.nV+H.nE=2+G.nV+G.nE := by dsimp [H,as,AnchorQuery.network]; omega
  rw [size] at line
  unfold probe
  dsimp only
  split <;> change (RoundedPositiveCalls.labels (G:=H) hn hm cap).ops+1≤_
  all_goals exact Nat.add_le_add_right line 1

def among (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV)
    (as : List (Fin n)) (cover : ∀ f∈minimizers G c, ∀ a b,f.val v=.midpoint a b → a∈as)
    (core : ∀ f ∈ minimizers G c,CoreSite (f.val v))
    (fee : Fee n m := fun _ _ => 0) : Work (Result c v) :=
  let found := scan hn hm c v as fee
  match hit : found.value with
  | some r => ⟨.midpoint r.val.1 r.val.2 r.property,found.ops⟩
  | none => ⟨.center (by
      intro f mf
      cases site : f.val v with
      | center => rfl
      | left i => have k := core f mf; rw [site] at k; cases k
      | right i => have k := core f mf; rw [site] at k; cases k
      | midpoint a b => exact False.elim (missed hn hm c v core _ ((scan_value hn hm c v as fee).symm.trans hit) a (cover f mf a b site) f mf b site)),found.ops⟩

theorem among_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (v : Fin G.nV) (as : List (Fin n))
    (cover : ∀ f∈minimizers G c, ∀ a b,f.val v=.midpoint a b → a∈as)
    (core : ∀ f ∈ minimizers G c,CoreSite (f.val v)) :
    (among hn hm c v as cover core).ops ≤ as.length*(RoundedPositiveCalls.allowance n m (2+G.nV+G.nE)+1) := by
  let cost := RoundedPositiveCalls.allowance n m (2+G.nV+G.nE)+1
  have bounds (as : List (Fin n)) : (scan hn hm c v as).ops≤as.length*cost := by
    induction as with
    | nil => simp [scan]
    | cons a as ih =>
      have one := probe_work hn hm c unit v a
      simp only [scan,List.length_cons]
      rw [Nat.succ_mul]
      split
      · exact (show (probe hn hm c v a).ops≤cost from one).trans (by omega)
      · exact (Nat.add_le_add one ih).trans_eq (Nat.add_comm ..)
  have result := bounds as
  unfold among
  dsimp only
  split <;> exact result

end Multiflow.DoubleClique.Island.RoundedSiteQuery
