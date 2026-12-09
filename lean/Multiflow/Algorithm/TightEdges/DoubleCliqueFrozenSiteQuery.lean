import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
import Multiflow.Complexity.Pricing.DoubleCliqueAnchorQuery

/-! Determine the site used to form a physical frozen block. One auxiliary
edge breaks ties among original minimizers in favor of a chosen red root.
If that red root occurs at a midpoint, it is at distance one; the center is
at distance two. The returned optimal label gives the blue coordinate too. -/
namespace Multiflow.DoubleClique.Island.FrozenSiteQuery
open OptimizedPricing EdgePriceQuery PositiveSweepWork LabelQuery AnchorQuery
open Multiflow.AlgorithmArithmeticSparse (Work)
open private labelsReport labels_cost from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ} {G : Network n m}

inductive Result (c : Fin G.nE → ℕ) (v : Fin G.nV) where
  | center (h : ∀ f ∈ minimizers G c, f.val v = .center)
  | midpoint (a : Fin n) (b : Fin m) (h : ∃ f ∈ minimizers G c, f.val v = .midpoint a b)

private abbrev Hit (c : Fin G.nE → ℕ) (v : Fin G.nV) :=
  {z : Fin n × Fin m // ∃ f ∈ minimizers G c, f.val v = .midpoint z.1 z.2}

private def priced (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV) (a : Fin n) : Work (Pinned G) :=
  labelsReport (G:=AnchorQuery.network G [(v,.inl a)]) hn hm (AnchorQuery.capacity c [(v,.inl a)])

private theorem bill_one (c : Fin G.nE → ℕ) (v : Fin G.nV) (a : Fin n) (f : Pinned G) :
    bill (G:=AnchorQuery.network G [(v,.inl a)]) (AnchorQuery.capacity c [(v,.inl a)]) f =
      5*bill c f + leftPrice a (f.val v) := by
  rw [bill_network]
  simp [augmented,digits,encode,rootDistanceDigit,natural,siteDist,Nat.mul_comm]

private theorem priced_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV) (a : Fin n) :
    let f := (priced hn hm c v a).value
    f ∈ minimizers G c ∧ ∀ h ∈ minimizers G c, leftPrice a (f.val v) ≤ leftPrice a (h.val v) := by
  let f := (priced hn hm c v a).value
  have minAug := BoundedQuery.labels_minimize (G:=AnchorQuery.network G [(v,.inl a)]) hn hm (AnchorQuery.capacity c [(v,.inl a)])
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

private def probe (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV) (a : Fin n) : Work (Option (Hit c v)) :=
  let p := priced hn hm c v a
  match site : p.value.val v with
  | .midpoint i j => ⟨some ⟨(i,j),p.value,(priced_spec hn hm c v a).1,site⟩,p.ops+1⟩
  | _ => ⟨none,p.ops+1⟩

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

private def scan (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV) : List (Fin n) → Work (Option (Hit c v))
  | [] => ⟨none,0⟩
  | a::as =>
    let first := probe hn hm c v a
    match first.value with
    | some h => ⟨some h,first.ops⟩
    | none => let rest := scan hn hm c v as; ⟨rest.value,first.ops+rest.ops⟩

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

def measured (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV)
    (core : ∀ f ∈ minimizers G c,CoreSite (f.val v)) : Work (Result c v) :=
  let found := scan hn hm c v (List.finRange n)
  match hit : found.value with
  | some r => ⟨.midpoint r.val.1 r.val.2 r.property,found.ops⟩
  | none => ⟨.center (by
      intro f mf
      cases site : f.val v with
      | center => rfl
      | left i => have k := core f mf; rw [site] at k; cases k
      | right i => have k := core f mf; rw [site] at k; cases k
      | midpoint a b => exact False.elim (missed hn hm c v core _ hit a (List.mem_finRange a) f mf b site)),found.ops⟩

def classify (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (v : Fin G.nV)
    (core : ∀ f ∈ minimizers G c,CoreSite (f.val v)) : Result c v := (measured hn hm c v core).value

private theorem probe_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (unit : ∀ e,c e≤1) (v : Fin G.nV) (a : Fin n) :
    (probe hn hm c v a).ops ≤ allowance (2+G.nV+G.nE)+1 := by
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
  have line := labels_cost hn hm cap bound
  have size : 1+H.nV+H.nE=2+G.nV+G.nE := by dsimp [H,as,AnchorQuery.network]; omega
  rw [size] at line
  unfold probe
  dsimp only
  split <;> exact Nat.add_le_add_right line 1

/-- Each component queries at most the number of red roots. Each bounded LP
adds just one physical edge and multiplies old capacities by five. -/
theorem measured_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (v : Fin G.nV) (core : ∀ f ∈ minimizers G c,CoreSite (f.val v)) :
    (measured hn hm c v core).ops ≤ n*(allowance (2+G.nV+G.nE)+1) := by
  let cost := allowance (2+G.nV+G.nE)+1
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
  have result := bounds (List.finRange n)
  rw [List.length_finRange] at result
  unfold measured
  dsimp only
  split <;> exact result

end Multiflow.DoubleClique.Island.FrozenSiteQuery
