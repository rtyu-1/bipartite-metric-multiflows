import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Logic.Relation

/-! Physical sewing at a seam or a neutral island. Each index records one
already matched unit of local routing, including the identity of its sleeve.
Following the root-facing end either reaches a terminal or crosses a positive
sleeve to the next unit. No path simplicity or acyclicity of these links is
assumed. Distances and edge prices use doubled integer metric units. -/

namespace Multiflow.DoubleClique.Sewing

variable {n m : Nat} {G : Network n m}

/-- Edge identifiers are retained even when the supply graph has parallel edges. -/
inductive Walk (G : Network n m) : Fin G.nV → Fin G.nV → Type where
  | nil (v) : Walk G v v
  | cons {u v w} (e : Fin G.nE) (atEdge : G.Joins e u v) (tail : Walk G v w) :
      Walk G u w

namespace Walk

variable {u v w : Fin G.nV}

def append : {u v w : Fin G.nV} → Walk G u v → Walk G v w → Walk G u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (append p q)

def reverse : {u v : Fin G.nV} → Walk G u v → Walk G v u
  | _, _, .nil _ => .nil _
  | _, _, .cons e h p =>
    (reverse p).append (.cons e (Or.symm h) (.nil _))

def price (l : Fin G.nE → Nat) : {u v : Fin G.nV} → Walk G u v → Nat
  | _, _, .nil _ => 0
  | _, _, .cons e _ p => l e + price l p

@[simp] theorem price_append (l : Fin G.nE → Nat) (p : Walk G u v) (q : Walk G v w) :
    (p.append q).price l = p.price l + q.price l := by
  induction p with
  | nil => simp [append, price]
  | cons _ _ _ ih => simp [append, price, ih, Nat.add_assoc]

@[simp] theorem price_reverse (l : Fin G.nE → Nat) (p : Walk G u v) :
    p.reverse.price l = p.price l := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [reverse, price, ih, Nat.add_comm]

def steps : {u v : Fin G.nV} → Walk G u v → List (Fin G.nE × Fin G.nV)
  | _, _, .nil _ => []
  | _, _, .cons (v := x) e _ p => (e,x) :: steps p

theorem validSteps (p : Walk G u v) : G.WalksTo u p.steps v := by
  induction p with
  | nil => rfl
  | cons _ h _ ih => exact ⟨h,ih⟩

def castEnd (p : Walk G u v) (h : v = w) : Walk G u w := h ▸ p

@[simp] theorem price_castEnd (l : Fin G.nE → Nat) (p : Walk G u v) (h : v = w) :
    (p.castEnd h).price l = p.price l := by subst w; rfl

end Walk

/-- A unit contains its physical walk through the island to the next matched
gate (including the positive sleeve), or the last walk to its actual root. -/
inductive BankStep {I : Type} (G : Network n m) (l : Fin G.nE → Nat)
    (gate : I → Fin G.nV) (root : I → Terminal n m) (d : I → Nat) (i : I) where
  | terminal (p : Walk G (gate i) (G.terminal (root i))) (length : p.price l = d i)
  | sleeve (j : I) (p : Walk G (gate i) (gate j)) (sameRoot : root j = root i)
      (positive : 0 < p.price l) (length : p.price l + d j = d i)

structure MatchedBanks (G : Network n m) (I : Type) where
  length : Fin G.nE → Nat
  gate : I → Fin G.nV
  root : I → Terminal n m
  distance : I → Nat
  step (i : I) : BankStep G length gate root distance i

variable {I : Type} (S : MatchedBanks G I)

def MatchedBanks.next (i : I) : Option I :=
  match S.step i with
  | .terminal .. => none
  | .sleeve j .. => some j

theorem MatchedBanks.next_decreases {i j : I} (h : S.next i = some j) :
    S.distance j < S.distance i := by
  unfold MatchedBanks.next at h
  cases hs : S.step i with
  | terminal p len => simp [hs] at h
  | sleeve k p same pos len =>
    simp [hs] at h
    subst j
    omega

/-- A supposed nonempty closed trajectory of root-facing matches would
strictly lower its starting distance. This also covers parallel sleeves. -/
theorem MatchedBanks.no_closed_chain (i : I) :
    ¬ Relation.TransGen (fun a b => S.next a = some b) i i := by
  have decreases {a b : I} (h : Relation.TransGen (fun x y => S.next x = some y) a b) :
      S.distance b < S.distance a := by
    induction h with
    | single h => exact S.next_decreases h
    | tail _ h ih => exact lt_trans (S.next_decreases h) ih
  exact fun h => (lt_irrefl _) (decreases h)

/-- Following matched units to the root constructs a physical walk, and the
sum of its sleeve and stub prices telescopes to the assigned root distance. -/
def MatchedBanks.rootWalk (S : MatchedBanks G I) (i : I) :
    Walk G (S.gate i) (G.terminal (S.root i)) :=
  match S.step i with
  | .terminal p _ => p
  | .sleeve j p same pos len => by
    have closer : S.distance j < S.distance i := by omega
    exact p.append ((rootWalk S j).castEnd (congrArg G.terminal same))
termination_by S.distance i

theorem MatchedBanks.rootWalk_length (S : MatchedBanks G I) (i : I) :
    (S.rootWalk i).price S.length = S.distance i := by
  rw [rootWalk]
  cases hs : S.step i with
  | terminal p len => exact len
  | sleeve j p same pos len =>
    have closer : S.distance j < S.distance i := by omega
    simpa only [Walk.price_append, Walk.price_castEnd, rootWalk_length S j] using len
termination_by S.distance i

def MatchedBanks.toRoot (i : I) :
    { p : Walk G (S.gate i) (G.terminal (S.root i)) // p.price S.length = S.distance i } :=
  ⟨S.rootWalk i, S.rootWalk_length i⟩

/-- A seam joins two different balls. A neutral join has two physical legs
to the same neutral gate, ending at the half-distance from their roots. -/
inductive Middle (S : MatchedBanks G I) (L : Nat) (a b : I) where
  | seam (p : Walk G (S.gate a) (S.gate b))
      (length : S.distance a + p.price S.length + S.distance b = L)
  | neutral (v : Fin G.nV) (p : Walk G (S.gate a) v) (q : Walk G (S.gate b) v)
      (half : Nat) (left : S.distance a + p.price S.length = half)
      (right : S.distance b + q.price S.length = half) (whole : half + half = L)

/-- Both kinds of central join construct terminal-to-terminal walks on the
original supply graph. Only actual matched unit copies enter the construction. -/
def sew {L : Nat} {a b : I} (join : Middle S L a b) :
    { p : Walk G (G.terminal (S.root a)) (G.terminal (S.root b)) // p.price S.length = L } := by
  obtain ⟨left,hl⟩ := S.toRoot a
  obtain ⟨right,hr⟩ := S.toRoot b
  cases join with
  | seam p len =>
    exact ⟨(left.reverse.append p).append right, by simpa [hl,hr] using len⟩
  | neutral v p q half h₁ h₂ eq =>
    refine ⟨((left.reverse.append p).append q.reverse).append right, ?_⟩
    simp only [Walk.price_append, Walk.price_reverse, hl, hr]
    omega

end Multiflow.DoubleClique.Sewing
