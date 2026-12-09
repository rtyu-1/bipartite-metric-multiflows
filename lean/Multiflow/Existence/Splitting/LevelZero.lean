import Multiflow.Model.Duality.Gamma

/-!
# Excluding AAA and AAB at a live neighbor

The minimum exterior price at an ordered triple of pins obeys the lower
bounds and the inequality for meets and joins recorded in `Exterior`.
All prices below are measured relative to the original target. The
distinguished labels in the repository's convention are s = 1, c = 2,
and b = 5. The graph supplies the inequalities in `Exterior`; the finite
contradiction is proved here for *every* function satisfying them.
-/
namespace Multiflow.LevelZero

open Multiflow.Gamma (Label dist meet join)

structure Pins where
  fst : Label
  snd : Label
  thd : Label
  deriving DecidableEq

def onPins (op : Label → Label → Label) (a b : Pins) : Pins :=
  ⟨op a.fst b.fst, op a.snd b.snd, op a.thd b.thd⟩

def d (a b : Label) : Int := (dist a b : Nat)

def starLower (u : Pins) (z : Label) : Int :=
  (if z = 0 ∧ u = ⟨0, 0, 0⟩ then 0 else 2)
    - d z 2 - d z u.fst - d z u.snd - d z u.thd

def splitLower (single other last : Label) : Int :=
  -2 - d 2 single - d other last

/-- Bounds from extending the exterior map at the deleted vertex,
its three full splits, and the three-term inequality on a common exterior. -/
structure Exterior (F : Pins → Int) : Prop where
  original (u : Pins) (z : Label) : starLower u z ≤ F u
  split₁ (u : Pins) : splitLower u.fst u.snd u.thd ≤ F u
  split₂ (u : Pins) : splitLower u.snd u.thd u.fst ≤ F u
  split₃ (u : Pins) : splitLower u.thd u.fst u.snd ≤ F u
  combine (a b : Pins) :
    2 * F (onPins meet a b) + F (onPins join a b) + F (onPins join b a)
      ≤ 2 * (F a + F b)

/-- Five original extensions and three splits suffice for these certificates. -/
private def lower (u : Pins) : Int :=
  max (max (max (starLower u 0) (starLower u 2))
           (max (starLower u u.fst) (starLower u u.snd)))
      (max (max (starLower u u.thd) (splitLower u.fst u.snd u.thd))
           (max (splitLower u.snd u.thd u.fst) (splitLower u.thd u.fst u.snd)))

private theorem lower_valid {F} (h : Exterior F) (u : Pins) : lower u ≤ F u := by
  unfold lower
  simp only [Int.max_le]
  exact ⟨⟨⟨h.original u 0, h.original u 2⟩, ⟨h.original u _, h.original u _⟩⟩,
         ⟨⟨h.original u _, h.split₁ u⟩, ⟨h.split₂ u, h.split₃ u⟩⟩⟩

private structure Bound where
  pins : Pins
  cost : Int

private def Valid (F : Pins → Int) (v : Bound) : Prop := F v.pins ≤ v.cost

/-- Use the three-term inequality to bound its meet term. -/
private def meetBound (a b : Bound) : Bound :=
  ⟨onPins meet a.pins b.pins,
    (2 * (a.cost + b.cost) - lower (onPins join a.pins b.pins) -
      lower (onPins join b.pins a.pins)) / 2⟩

/-- Use the three-term inequality to bound its left directional join term. -/
private def joinBound (a b : Bound) : Bound :=
  ⟨onPins join a.pins b.pins,
    2 * (a.cost + b.cost) - 2 * lower (onPins meet a.pins b.pins) -
      lower (onPins join b.pins a.pins)⟩

private theorem meetBound_valid {F} (h : Exterior F) {a b} (ha : Valid F a)
    (hb : Valid F b) : Valid F (meetBound a b) := by
  have hc := h.combine a.pins b.pins
  have hj := lower_valid h (onPins join a.pins b.pins)
  have hk := lower_valid h (onPins join b.pins a.pins)
  unfold Valid at *
  unfold meetBound
  dsimp only
  omega

private theorem joinBound_valid {F} (h : Exterior F) {a b} (ha : Valid F a)
    (hb : Valid F b) : Valid F (joinBound a b) := by
  have hc := h.combine a.pins b.pins
  have hm := lower_valid h (onPins meet a.pins b.pins)
  have hk := lower_valid h (onPins join b.pins a.pins)
  unfold Valid at *
  unfold joinBound
  dsimp only
  omega

private def clash (a b : Bound) : Bool :=
  decide (2 * (a.cost + b.cost) <
    2 * lower (onPins meet a.pins b.pins) + lower (onPins join a.pins b.pins) +
       lower (onPins join b.pins a.pins))

private theorem noClash {F} (h : Exterior F) {a b} (ha : Valid F a)
    (hb : Valid F b) : clash a b = false := by
  have hc := h.combine a.pins b.pins
  have hm := lower_valid h (onPins meet a.pins b.pins)
  have hj := lower_valid h (onPins join a.pins b.pins)
  have hk := lower_valid h (onPins join b.pins a.pins)
  unfold Valid at *
  unfold clash
  apply decide_eq_false
  omega

private def refutes (p q r w : Bound) : Bool :=
  decide (w.cost < lower w.pins) || clash p w ||
  clash p (meetBound q w) || clash p (meetBound r w) || clash r w ||
  clash p (joinBound (meetBound r w) q) || clash q w ||
  clash q (joinBound (meetBound p r) (meetBound p w))

private theorem refutes_false {F} (h : Exterior F) {p q r w}
    (hp : Valid F p) (hq : Valid F q) (hr : Valid F r) (hw : Valid F w) :
    refutes p q r w = false := by
  have h₀ : ¬ w.cost < lower w.pins := by
    have := lower_valid h w.pins
    unfold Valid at hw
    omega
  simp only [refutes, decide_eq_false h₀, noClash h hp hw,
    noClash h hp (meetBound_valid h hq hw), noClash h hp (meetBound_valid h hr hw),
    noClash h hr hw, noClash h hp (joinBound_valid h (meetBound_valid h hr hw) hq),
    noClash h hq hw, noClash h hq (joinBound_valid h (meetBound_valid h hp hr)
                                      (meetBound_valid h hp hw)), Bool.false_or]

/-- AAA or either order of an AAB neighbor. For AAB all three opposite
nominations are tested. The first port is the specified live edge. -/
inductive Neighbor where
  | aaa
  | aabLast (i : Fin 3)
  | aabMiddle (i : Fin 3)
  deriving DecidableEq

private def nomination : Fin 3 → Label := fun i => ⟨4+i.val, by omega⟩

def types : Neighbor → Pins
  | .aaa => ⟨1, 1, 1⟩
  | .aabLast i => ⟨1, 1, nomination i⟩
  | .aabMiddle i => ⟨1, nomination i, 1⟩

private def firstSeed (u : Pins) : Bound := ⟨⟨2, u.fst, u.fst⟩, -2⟩
private def secondSeed (u : Pins) : Bound := ⟨⟨u.snd, 2, u.snd⟩, -2⟩
private def thirdSeed (u : Pins) : Bound := ⟨⟨u.thd, u.thd, 2⟩, -2⟩
private def transported (x y : Label) : Bound := ⟨⟨1, x, y⟩, -2 - d 5 x - d 5 y⟩

private def tableRow (t : Neighbor) (x y : Label) : Bool :=
  let u := types t
  refutes (firstSeed u) (secondSeed u) (thirdSeed u) (transported x y)

-- The first seed has the same pins in all seven cases. It leaves only
-- these five possible pairs of transported labels.
private def exception : Fin 5 → Label × Label
  | 0 => (1, 5)
  | 1 => (5, 1)
  | 2 => (5, 5)
  | 3 => (5, 8)
  | _ => (8, 5)

private def easy (x y : Label) : Bool :=
  let w := transported x y
  decide (w.cost < lower w.pins) || clash ⟨⟨2, 1, 1⟩, -2⟩ w

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def exceptionIndex (x y : Label) : Fin 5 :=
  if x = 1 then 0 else if x = 8 then 4 else if y = 1 then 1 else if y = 5 then 2 else 3

private theorem easy_or_exception : ∀ (x y : Label), easy x y = true ∨
    (x, y) = exception (exceptionIndex x y) := by decide

private theorem remaining : ∀ (t : Neighbor) (i : Fin 5),
    tableRow t (exception i).1 (exception i).2 = true := by
  intro t
  cases t with
  | aaa => decide
  | aabLast i => revert i; decide
  | aabMiddle i => revert i; decide

private theorem table_complete (t : Neighbor) (x y : Label) : tableRow t x y = true := by
  rcases easy_or_exception x y with h | h
  · have hfst : (types t).fst = 1 := by cases t <;> rfl
    unfold tableRow refutes firstSeed
    simp only [hfst]
    unfold easy at h
    simp only [h, Bool.true_or]
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simpa only [← h₁, ← h₂] using remaining t (exceptionIndex x y)

/-- The three actual seed prices, and the transported upper witness, cannot
hold on one physical exterior of the indicated type. `x` and `y` are
arbitrary labels at the two remaining ports. -/
theorem no_live_aaa_or_aab (F : Pins → Int) (h : Exterior F)
    (t : Neighbor) (x y : Label)
    (hp : F ⟨2, (types t).fst, (types t).fst⟩ ≤ -2)
    (hq : F ⟨(types t).snd, 2, (types t).snd⟩ ≤ -2)
    (hr : F ⟨(types t).thd, (types t).thd, 2⟩ ≤ -2)
    (hw : F ⟨1, x, y⟩ ≤ -2 - d 5 x - d 5 y) : False := by
  have hfalse : tableRow t x y = false :=
    refutes_false h (p := firstSeed (types t)) (q := secondSeed (types t))
      (r := thirdSeed (types t)) (w := transported x y) hp hq hr hw
  simp [table_complete t x y] at hfalse

/-- The ordered pair of distinct opposite nominations at an ABB neighbor.
Here `t=4`, `d=5` is the transported nomination, and the third root is 6. -/
inductive ABBOrder where
  | td | dt | tThird | thirdT | dThird | thirdD
  deriving DecidableEq

def ABBOrder.types : ABBOrder → Pins
  | .td => ⟨1,4,5⟩
  | .dt => ⟨1,5,4⟩
  | .tThird => ⟨1,4,6⟩
  | .thirdT => ⟨1,6,4⟩
  | .dThird => ⟨1,5,6⟩
  | .thirdD => ⟨1,6,5⟩

/-- All six nominations are checked on the five exceptional pin pairs.
Precisely the two orders omitting the transported label need a turn bound. -/
private theorem abb_table (k : ABBOrder) : ∀ i : Fin 5,
    let u := k.types; let xy := exception i
    refutes (firstSeed u) (secondSeed u) (thirdSeed u) (transported xy.1 xy.2) = true ∨
      ((k = .tThird ∨ k = .thirdT) ∧ xy.1 = 5 ∧ xy.2 = 5) := by
  cases k <;> decide +kernel

theorem surviving_abb (F : Pins → Int) (h : Exterior F) (k : ABBOrder) (x y : Label)
    (hp : F ⟨2, k.types.fst, k.types.fst⟩ ≤ -2)
    (hq : F ⟨k.types.snd, 2, k.types.snd⟩ ≤ -2)
    (hr : F ⟨k.types.thd, k.types.thd, 2⟩ ≤ -2)
    (hw : F ⟨1, x, y⟩ ≤ -2 - d 5 x - d 5 y) :
    (k = .tThird ∨ k = .thirdT) ∧ x = 5 ∧ y = 5 := by
  have invalid := refutes_false h (p := firstSeed k.types) (q := secondSeed k.types)
    (r := thirdSeed k.types) (w := transported x y) hp hq hr hw
  have hfst : k.types.fst = 1 := by cases k <;> rfl
  rcases easy_or_exception x y with he | he
  · unfold refutes firstSeed at invalid
    simp only [hfst] at invalid
    unfold easy at he
    simp only [he, Bool.true_or] at invalid
    contradiction
  · have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    have ht := abb_table k (exceptionIndex x y)
    simp only [← hx, ← hy] at ht
    rcases ht with bad | survives
    · simp [invalid] at bad
    · exact survives

/-- The three normalized arm profiles. The positional refinements in
`Neighbor` refer to the order of the ports in an actual exterior. -/
inductive Profile where
  | aaa | aab | abb
  deriving DecidableEq

def Neighbor.profile : Neighbor → Profile
  | .aaa => .aaa
  | .aabLast _ | .aabMiddle _ => .aab

/-- Data to be obtained from the physical blockers at a live neighbor.
The equality ties the ordered pins to the profile of that vertex. -/
structure LiveExterior (kind : Profile) where
  neighbor : Neighbor
  profile_eq : neighbor.profile = kind
  price : Pins → Int
  exterior : Exterior price
  x : Label
  y : Label
  first : price ⟨2, (types neighbor).fst, (types neighbor).fst⟩ ≤ -2
  second : price ⟨(types neighbor).snd, 2, (types neighbor).snd⟩ ≤ -2
  third : price ⟨(types neighbor).thd, (types neighbor).thd, 2⟩ ≤ -2
  transported : price ⟨1, x, y⟩ ≤ -2 - d 5 x - d 5 y

/-- Composition at the normalized core. It suffices to supply a live
neighbor for each AAB vertex, the skew exclusion for ABB, and the exterior
data for each remaining neighbor. -/
theorem excludes_aab_sites {V : Type} (kind : V → Profile) (live : V → V → Prop)
    (hasLive : ∀ v, kind v = .aab → ∃ w, live v w)
    (skew : ∀ v w, kind v = .aab → live v w → kind w ≠ .abb)
    (physical : ∀ v w, kind v = .aab → live v w → kind w ≠ .abb →
      Nonempty (LiveExterior (kind w))) : ∀ v, kind v ≠ .aab := by
  intro v hv
  obtain ⟨w, hw⟩ := hasLive v hv
  obtain ⟨e⟩ := physical v w hv hw (skew v w hv hw)
  exact no_live_aaa_or_aab e.price e.exterior e.neighbor e.x e.y
    e.first e.second e.third e.transported

end Multiflow.LevelZero
