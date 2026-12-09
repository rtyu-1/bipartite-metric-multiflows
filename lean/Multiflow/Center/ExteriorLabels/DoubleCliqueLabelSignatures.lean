import Multiflow.Complexity.Registers.DoubleCliqueLabelDigits
import Multiflow.Model.Duality.DoubleCliquePotentials

/-! A pinned Γ site is determined by its distances to the natural roots.
Two scans for zero distance identify a root. At a midpoint, the two roots
at distance one identify its two owners. -/
namespace Multiflow.DoubleClique.LabelQuery

open Island
variable {n m : ℕ}

def rootDistanceDigit (t : Terminal n m) (s : Site n m) : Digit :=
  ⟨siteDist (natural t) s, by
    cases t <;> cases s <;> simp [natural, siteDist, leftPrice, rightPrice] <;>
      split <;> decide⟩

private def scan {k : ℕ} (f : Fin k → Nat) (value : Nat) : Option (Fin k) :=
  (List.finRange k).find? fun i => f i == value

private theorem scan_none {k : ℕ} (f : Fin k → Nat) {value : Nat}
    (miss : ∀ i, f i ≠ value) : scan f value = none := by
  simp [scan, List.find?_eq_none, miss]

private theorem scan_owner {k hit miss : ℕ} (a : Fin k) (different : miss ≠ hit) :
    scan (fun i => if i = a then hit else miss) hit = some a := by
  have mem : a ∈ List.finRange k := by simp [List.finRange]
  cases h : scan (fun i => if i = a then hit else miss) hit with
  | none =>
    unfold scan at h
    have absent := List.find?_eq_none.mp h a mem
    simp at absent
  | some b =>
    have marked := List.find?_some h
    have same : b = a := by
      by_contra hba
      simp [hba, different] at marked
    rw [same]

/-- Recover a site from its root-distance signature. On an inconsistent
sequence of distances this total function may return an arbitrary site. -/
def lookupSite (f : Terminal n m → Digit) : Site n m :=
  let left := fun i => (f (.inl i)).val
  let right := fun j => (f (.inr j)).val
  match scan left 0 with
  | some i => .left i
  | none => match scan right 0 with
    | some j => .right j
    | none => match scan left 1, scan right 1 with
      | some i, some j => .midpoint i j
      | _, _ => .center

theorem lookupSite_rootDistance (s : Site n m) :
    lookupSite (fun t => rootDistanceDigit t s) = s := by
  cases s with
  | center =>
    simp [lookupSite, rootDistanceDigit, natural, siteDist, leftPrice, rightPrice,
      scan_none (fun _ => 2) (by intro; decide : ∀ _ : Fin n, 2 ≠ 0),
      scan_none (fun _ => 2) (by intro; decide : ∀ _ : Fin m, 2 ≠ 0),
      scan_none (fun _ => 2) (by intro; decide : ∀ _ : Fin n, 2 ≠ 1)]
  | left a =>
    simp [lookupSite, rootDistanceDigit, natural, siteDist, leftPrice, rightPrice,
      scan_owner a (by decide : 4 ≠ 0)]
  | right b =>
    simp [lookupSite, rootDistanceDigit, natural, siteDist, leftPrice, rightPrice,
      scan_none (fun _ => 2) (by intro; decide : ∀ _ : Fin n, 2 ≠ 0),
      scan_owner b (by decide : 4 ≠ 0)]
  | midpoint a b =>
    have miss {k} (a : Fin k) :
        scan (fun i => if i = a then 1 else 3) 0 = none := by
      apply scan_none; intro i; split <;> decide
    simp [lookupSite, rootDistanceDigit, natural, siteDist, leftPrice, rightPrice,
      miss a, miss b, scan_owner a (by decide : 3 ≠ 1), scan_owner b (by decide : 3 ≠ 1)]

theorem rootDistance_injective : Function.Injective
    (fun s : Site n m => fun t => rootDistanceDigit t s) := by
  intro a b h
  simpa only [lookupSite_rootDistance] using congrArg lookupSite h

private def atKey {ι α : Type} [DecidableEq ι] (i : ι) : List (ι × α) → Option α
  | [] => none
  | (j,x) :: rest => if i = j then some x else atKey i rest

private theorem lookup_zipped_map {ι α : Type} [DecidableEq ι] (keys : List ι)
    (f : ι → α) {i : ι} (member : i ∈ keys) :
    atKey i (keys.zip (keys.map f)) = some (f i) := by
  induction keys with
  | nil => simp at member
  | cons j js ih =>
    by_cases same : i = j
    · subst j; simp [atKey]
    · have later : i ∈ js := (List.mem_cons.mp member).resolve_left same
      simp [atKey, same, ih later]

/-- Read a physical vertex's site from the decoded list of anchor-edge
distances. Every root must occur among that vertex's anchors for recovery. -/
def recoverSite {ι : Type} [DecidableEq ι] (anchors : List (ι × Terminal n m))
    (digits : List Digit) (v : ι) : Site n m :=
  lookupSite fun t => (atKey (v,t) (anchors.zip digits)).getD 0

theorem recoverSite_exact {ι : Type} [DecidableEq ι] (anchors : List (ι × Terminal n m))
    (f : ι → Site n m) (v : ι) (covered : ∀ t, (v,t) ∈ anchors) :
    recoverSite anchors (anchors.map (fun a => rootDistanceDigit a.2 (f a.1))) v = f v := by
  unfold recoverSite
  have dist (t : Terminal n m) :
      (atKey (v,t) (anchors.zip (anchors.map (fun a => rootDistanceDigit a.2 (f a.1))))).getD 0 =
      rootDistanceDigit t (f v) := by
    rw [lookup_zipped_map _ _ (covered t)]
    rfl
  simpa only [dist] using (lookupSite_rootDistance (f v))

theorem recoverSite_readValue {ι : Type} [DecidableEq ι] (anchors : List (ι × Terminal n m))
    (f : ι → Site n m) (v : ι) (covered : ∀ t, (v,t) ∈ anchors)
    {cost bits : ℕ} (bound : cost < 2^bits) :
    let ds := anchors.map fun a => rootDistanceDigit a.2 (f a.1)
    recoverSite anchors (readValue bits anchors.length (augmented cost ds)).2 v = f v := by
  dsimp only
  rw [← List.length_map (f := fun a : ι × Terminal n m => rootDistanceDigit a.2 (f a.1))
    (as := anchors), readValue_augmented _ bound]
  exact recoverSite_exact anchors f v covered

end Multiflow.DoubleClique.LabelQuery
