import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartScan
import Multiflow.Algorithm.PathRecovery.DoubleCliqueEraseRoute

/-! Original-ID implementation of the integral small-part elimination.
An edge of the current graph records its physical realization as a binary
tree of joins at deleted ordinary vertices. Four live ports give three
candidate pairings, two give one, and an isolated vertex requires no query.
The final typed stock is checked against the original LP value. -/
namespace Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver

open EdgePriceQuery GeneratorAssembly
open private terminalAt from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
variable {r : Nat} {G : Network 2 r}

abbrev Ordinary (G : Network 2 r) (v : Fin G.nV) := ∀ t, v ≠ G.terminal t

private theorem walks_append {u v w : Fin G.nV} (xs ys : List (Fin G.nE × Fin G.nV))
    (h : G.WalksTo u xs v) (k : G.WalksTo v ys w) : G.WalksTo u (xs++ys) w := by
  induction xs generalizing u with
  | nil => change u=v at h; subst u; exact k
  | cons x xs ih => exact ⟨h.1,ih h.2⟩

structure Segment (G : Network 2 r) (u v : Fin G.nV) where
  middle : List (Fin G.nE × Fin G.nV)
  last : Fin G.nE
  walks : G.WalksTo u (middle++[(last,v)]) v
  ordinary : ∀ p ∈ middle, Ordinary G p.2

def Segment.join {u v w} (a : Segment G u v) (b : Segment G v w) (ord : Ordinary G v) :
    Segment G u w where
  middle := a.middle ++ (a.last,v) :: b.middle
  last := b.last
  walks := by
    have h := walks_append _ _ a.walks b.walks
    simpa only [List.append_assoc, List.cons_append,List.nil_append] using h
  ordinary := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact a.ordinary p h
    rcases List.mem_cons.mp h with h|h
    · rw [h]; exact ord
    exact b.ordinary p h

inductive Trail (G : Network 2 r) : Fin G.nV → Fin G.nV → Type
  | edge {u v} (e : Fin G.nE) (joins : G.Joins e u v) : Trail G u v
  | join {u v w} (a : Trail G u v) (b : Trail G v w) (ordinary : Ordinary G v) : Trail G u w

def Trail.reverse {u v} : Trail G u v → Trail G v u
  | .edge e h => .edge e h.symm
  | .join a b ord => .join b.reverse a.reverse ord

def Trail.segment {u v} : Trail G u v → Segment G u v
  | .edge e h => ⟨[],e,⟨h,rfl⟩,by simp⟩
  | .join a b ord => a.segment.join b.segment ord

structure Road (G : Network 2 r) where
  left : Fin G.nV
  right : Fin G.nV
  path : Trail G left right

def Road.atLeft (p : Road G) (v : Fin G.nV) : Option (Σ u, Trail G v u) :=
  if h : p.left = v then some ⟨p.right,h ▸ p.path⟩
  else if h : p.right = v then some ⟨p.left,h ▸ p.path.reverse⟩ else none

def connect {v : Fin G.nV} (ord : Ordinary G v) (a b : Σ u, Trail G v u) : List (Road G) :=
  if a.1=b.1 then [] else [⟨a.1,b.1,.join a.2.reverse b.2 ord⟩]

/-- The graph fed to the LP keeps the old vertex numbers and assigns one
successive edge ID per live trail. -/
def topology (G : Network 2 r) (roads : List (Road G)) : Network 2 r where
  nV := G.nV
  nE := roads.length
  edge i := let p := roads.get i; (p.left,p.right)
  terminal := G.terminal
  terminal_injective := G.terminal_injective

def initial (G : Network 2 r) (c : Fin G.nE → Nat) : List (Road G) :=
  (List.finRange G.nE).filterMap fun e =>
    let ends := G.edge e
    if c e = 0 ∨ ends.1=ends.2 then none else some ⟨ends.1,ends.2,.edge e (.inl rfl)⟩

def options (roads : List (Road G)) (v : Fin G.nV) (ord : Ordinary G v) : List (List (Road G)) :=
  let outside := roads.filter fun p => p.left != v && p.right != v
  match roads.filterMap (fun p => p.atLeft v) with
  | [] => [outside]
  | [a,b] => [outside ++ connect ord a b]
  | [a,b,c,d] =>
    [outside ++ connect ord a b ++ connect ord c d,
     outside ++ connect ord a c ++ connect ord b d,
     outside ++ connect ord a d ++ connect ord b c]
  | _ => []

theorem options_le (roads : List (Road G)) (v : Fin G.nV) (ord : Ordinary G v) :
    (options roads v ord).length ≤ 3 := by
  unfold options
  split <;> simp

def route (p : Road G) : Option (Route G × Nat) := do
  let a ← terminalAt G p.left.val
  let b ← terminalAt G p.right.val
  if ne : a.val ≠ b.val then
    let s := p.path.segment
    let h₁ : G.terminal a.val = p.left := Fin.ext a.property
    let h₂ : G.terminal b.val = p.right := Fin.ext b.property
    let q := Sewing.eraseRoute (G := G) ne (s.middle ++ [(s.last,p.right)])
      (by rw [h₁,h₂]; exact s.walks) (by
        intro v hv
        simp only [List.map_append,List.map_cons,List.map_nil,List.dropLast_concat] at hv
        obtain ⟨x,h,e⟩ := List.mem_map.mp hv
        exact e ▸ s.ordinary x h)
    return (q.val,1)
  else none

def reduce (query : (H : Network 2 r) → (Fin H.nE → Nat) → Nat) (base : Nat) :
    List (Fin G.nV) → List (Road G) → Option (Counts G)
  | [], roads => roads.mapM route
  | v :: vs, roads =>
    if ord : Ordinary G v then
      let alternatives := options roads v ord
      match alternatives with
      | [only] => reduce query base vs only
      | _ => do
        let chosen ← alternatives.find? fun ps => query (topology G ps) (fun _ => 1) == base
        reduce query base vs chosen
    else reduce query base vs roads

/-- Final integer checks compare the rewards with a primal-dual certificate
for the original input. No LP-returned routes are used to build the result. -/
def solve (B : (H : Network 2 r) → (Fin H.nE → Nat) → Answer H)
    (G : Network 2 r) (c : Fin G.nE → Nat) : Option (Counts G) := do
  let ans := B G c
  if !ans.check c then none else
  let ps ← reduce (SmallPartScan.read B) ans.doubled (List.finRange G.nV) (initial G c)
  if RawPaths.checkCapacity c 1 ps && decide (2*RawPaths.rewardUnits ps = ans.doubled) then
    some ps else none

theorem solve_sound (hr : 0 < r) (B : (H : Network 2 r) → (Fin H.nE → Nat) → Answer H)
    (G : Network 2 r) (c : Fin G.nE → Nat) {ps : Counts G} (found : solve B G c = some ps) :
    Optimal G c (interpret 1 ps) ∧ OnGrid 1 (interpret 1 ps) := by
  unfold solve at found
  dsimp only at found
  split at found <;> rename_i checked
  · contradiction
  have ok : (B G c).check c = true := by simpa using checked
  cases reduced : reduce (SmallPartScan.read B) (B G c).doubled (List.finRange G.nV) (initial G c) with
  | none => simp [reduced] at found
  | some data =>
    simp only [reduced,bind,Option.bind] at found
    split at found <;> rename_i valid
    · obtain rfl := Option.some.inj found
      obtain ⟨cap,eq⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨feasible,grid⟩ := RawPaths.checkCapacity_sound c 1 data cap
      obtain ⟨F,f,nonneg,limits,tight⟩ := pinned_minmax G (by decide) hr
        (fun e => (c e : ℝ)) (fun _ => Nat.cast_nonneg _)
      have best : Optimal G c F := optimal_of_dual (pinned_admissible f.val f.property)
        ⟨nonneg,limits⟩ tight
      have actual := (B G c).value_eq c ok F best
      have eq' : (2:ℝ)*(RawPaths.rewardUnits data : ℝ) = (B G c).doubled := by
        exact_mod_cast (of_decide_eq_true eq)
      have score : value (interpret 1 data) = value F := by
        rw [RawPaths.value_interpret]; push_cast; linarith
      exact ⟨⟨feasible,fun H h => (best.2 _ h).trans_eq score.symm⟩,grid⟩
    · contradiction

private def starTerm : Terminal 2 2 → Fin 5
  | .inl i => ⟨i.val,by omega⟩
  | .inr i => ⟨2+i.val,by omega⟩

private def star : Network 2 2 where
  nV := 5
  nE := 4
  edge := ([(0,4),(2,4),(1,4),(3,4)] : List (Fin 5 × Fin 5)).get
  terminal := starTerm
  terminal_injective := by decide +kernel

private def starRows : List RawPaths.Record := [⟨0,1,1,[0,2]⟩,⟨2,3,1,[1,3]⟩]

/-- Once the single ordinary vertex is suppressed, both remaining edges
are terminal links. Their endpoint colors give the LP answer directly. -/
private def starAnswer (H : Network 2 2) (_ : Fin H.nE → Nat) : Answer H :=
  if H.nE=4 then ⟨8,1,starRows,1,fun _ => 1⟩ else
  let gain (e : Fin H.nE) := if ((H.edge e).1.val < 2 ↔ (H.edge e).2.val < 2) then 2 else 1
  ⟨2*∑ e, gain e,1,[],1,fun _ => 0⟩

set_option maxRecDepth 4096 in
/-- The first four-port pairing loses value. The second one returns the
two original same-color physical paths in the correct edge orientation. -/
example : ((solve starAnswer star (fun _ => 1)).map (List.map RawPaths.render)) =
    some starRows := by decide +kernel

end Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver
