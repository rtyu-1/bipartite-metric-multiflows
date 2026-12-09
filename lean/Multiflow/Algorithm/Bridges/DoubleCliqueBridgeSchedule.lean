import Multiflow.Existence.Bridges.DoubleCliqueBridgeTwoPins

/-! The small-shore retry schedule. A first arm is chosen in a color
absent from the other tight list; the second arm of a repeated pair
is tagged at that pair's actual terminal. -/
namespace Multiflow.DoubleClique.Island.BridgeRouting
open BridgeSew
variable {n m : ℕ} {G : Network n m}
abbrev T (n m : ℕ) := Terminal n m

def chooseTag (localT other : List (T n m)) : Option (T n m) :=
  let all : List (T n m) := (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr
  all.find? fun t => (!localT.any (fun r => decide (r = t))) && other.all (fun j => j.isLeft != t.isLeft)

theorem chooseTag_spec {localT other : List (T n m)} {t : T n m} (h : chooseTag localT other = some t) :
    t ∉ localT ∧ ∀ j, j.isLeft = t.isLeft → j ∉ other := by
  have f := List.find?_some h
  change (((!localT.any (fun r => decide (r = t)))) && other.all (fun j => j.isLeft != t.isLeft)) = true at f
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp f
  refine ⟨fun ht => ?_, ?_⟩
  · have mem : localT.any (fun r => decide (r = t)) = true :=
      List.any_eq_true.mpr ⟨t,ht,by simp⟩
    simp [mem] at a
  intro j color mem
  have ck := List.all_eq_true.mp b j mem
  simp [color] at ck

/-- A sparse shore can always choose such an arm when the opposite tight
list is monochromatic and both terminal parts have at least two roots. -/
theorem chooseTag_some (hn : 2≤n) (hm : 2≤m) (l r : List (T n m))
    (sparse : ∀ x∈l, ∀ y∈l, x=y)
    (mono : (∀ i : Fin n, Sum.inl i ∉ r) ∨ (∀ j : Fin m, Sum.inr j ∉ r)) :
    ∃ t, chooseTag l r = some t := by
  cases h : chooseTag l r with
  | some t => exact ⟨t,rfl⟩
  | none =>
    have zero := List.find?_eq_none.mp h
    have choice (x y : T n m) (diff : x≠y) (hc : ∀ k∈r, k.isLeft ≠ x.isLeft)
        (eq : y.isLeft=x.isLeft) : False := by
      have owned (t : T n m) (same : t.isLeft=x.isLeft) : t ∈ l := by
        by_contra miss
        have mem : t ∈ ((List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr : List (T n m)) := by
          cases t <;> simp
        have blocked := zero t mem
        have pass : r.all (fun k => k.isLeft != t.isLeft) = true := by
          apply List.all_eq_true.mpr
          intro i hi
          simp [same,hc i hi]
        have absent : l.any (fun j => decide (j = t)) = false := by
          apply Bool.eq_false_iff.mpr
          intro has
          obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp has
          exact miss (of_decide_eq_true eq ▸ hj)
        simp [absent,pass] at blocked
      exact diff (sparse x (owned x rfl) y (owned y eq))
    rcases mono with no|no
    · apply False.elim
      apply choice (.inl ⟨0,by omega⟩) (.inl ⟨1,by omega⟩) (by simp) _ rfl
      rintro (i|j) h
      · exact (no i h).elim
      · simp
    · apply False.elim
      apply choice (.inr ⟨0,by omega⟩) (.inr ⟨1,by omega⟩) (by simp) _ rfl
      rintro (i|j) h
      · simp
      · exact (no j h).elim

private theorem sameColor {s t : T n m} (h : dist s t=2) : t.isLeft=s.isLeft := by
  cases s <;> cases t <;> simp_all [dist]

private theorem far_symm {s t : T n m} (h : dist s t=2) : dist t s=2 := by
  cases s <;> cases t <;> simp only [dist] at * <;> first | assumption | rfl | (split_ifs at * <;> simp_all)

/-- Returned packets for either closing both shores or matching their two
arms across the bridge. Either case can be consumed by the parent. -/
inductive Result (G : Network n m) (cl cr : Fin G.nE → ℕ) (x y : Fin G.nV) : Type where
  | link {s t : T n m} (L : ShoreData G cl x s) (R : ShoreData G cr y t)
      (far : ∀ i, dist (L.root i) (R.root i)=2)
  | close (left : GridOpt G cl 2) (right : GridOpt G cr 2)

/-- Each callback returns the physical fragments of a recursive tagged
call on its own shore. If both initial pairs repeat, only the first
shore is retried. -/
def runSparse {cl cr : Fin G.nE → ℕ} {x y : Fin G.nV} (lt rt : List (T n m))
    (left : ∀ t, t ∉ lt → ShoreData G cl x t) (right : ∀ t, t ∉ rt → ShoreData G cr y t)
    (s t : T n m) (hs : chooseTag lt rt = some s) (ht : chooseTag rt lt = some t) :
    Result G cl cr x y :=
  let L := left s (chooseTag_spec hs).1
  if eq : L.root false = L.root true then
    let z := L.root false
    let R := right z ((chooseTag_spec hs).2 _ (sameColor (L.far false)))
    .link L R (by intro i; cases i; exact R.far false; simpa only [← eq] using R.far true)
  else
    let R := right t (chooseTag_spec ht).1
    if duplicate : R.root false = R.root true then
      let z := R.root false
      let L' := left z ((chooseTag_spec ht).2 _ (sameColor (R.far false)))
      .link L' R (by
        intro i
        cases i
        · exact far_symm (L'.far false)
        · simpa only [← duplicate] using far_symm (L'.far true))
    else
      .close (L.close eq) (R.close duplicate)

/-- When the second shore has at least two tight roots, defer its
independent solve until it is needed. -/
def runSparseRich {cl cr : Fin G.nE → ℕ} {x y : Fin G.nV} (lt rt : List (T n m))
    (left : ∀ t, t ∉ lt → ShoreData G cl x t) (right : ∀ t, t ∉ rt → ShoreData G cr y t)
    (independent : Unit → GridOpt G cr 2) (s : T n m) (hs : chooseTag lt rt = some s) :
    Result G cl cr x y :=
  let L := left s (chooseTag_spec hs).1
  if eq : L.root false = L.root true then
    let R := right (L.root false) ((chooseTag_spec hs).2 _ (sameColor (L.far false)))
    .link L R (by intro i; cases i; exact R.far false; simpa only [← eq] using R.far true)
  else
    .close (L.close eq) (independent ())

theorem Result.sound (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (even : InnerEuler G stock)
    (single : minimizers G stock = {SaturatedCenter.pin G}) (dual : PinnedDuality G)
    (e : Fin G.nE) (unit : stock e = 1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (sep : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j≠e → IsOrdinaryEdge G j → side (G.edge j).1=side (G.edge j).2) (b : Bool)
    (result : Result G (shoreCapacity G stock e side (side (gateVertex e b)))
      (shoreCapacity G stock e side (side (gateVertex e (!b)))) (gateVertex e b) (gateVertex e (!b))) :
    GridOpt G stock 2 := by
  cases result with
  | link L R far => exact BridgeRouting.link stock nd e unit ord side sep closed b L R far
  | close left right =>
    have opposite : side (gateVertex (G:=G) e (!b)) = !(side (gateVertex e b)) := by
      cases b <;> cases h : side (G.edge e).1 <;> cases j : side (G.edge e).2 <;> simp_all [gateVertex]
    rw [opposite] at right
    obtain ⟨L,hl,gl⟩ := left
    obtain ⟨R,hr,gr⟩ := right
    cases d : side (gateVertex (G:=G) e b)
    · rw [d] at hl hr
      exact ⟨_,close_both stock nd e ord side closed even unit single sep dual 2 L R hl gl hr gr⟩
    · rw [d] at hl hr
      exact ⟨_,close_both stock nd e ord side closed even unit single sep dual 2 R L hr gr hl gl⟩

end Multiflow.DoubleClique.Island.BridgeRouting
