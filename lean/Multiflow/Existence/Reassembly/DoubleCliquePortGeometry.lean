import Multiflow.Complexity.Arithmetic.DoubleCliqueZeroComponents
import Multiflow.Existence.Reassembly.DoubleCliqueRecoveredReward

/-! Canonical roots and physical port roles for an arbitrary number of
terminals. Heights sum over all minimum pinned potentials. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

variable {n m : ℕ} {G : Network n m}

private theorem apart {s t : Terminal n m} (color : terminalBlue s = terminalBlue t)
    (ne : s ≠ t) : dist s t = 2 := by
  cases s <;> cases t <;> simp_all [terminalBlue,dist]

private theorem same_color {s t : Terminal n m} (distance : dist s t = 2) :
    terminalBlue s = terminalBlue t := by
  cases s <;> cases t <;> simp_all [terminalBlue,dist]

def InBall (c : Fin G.nE → ℕ) (b : Bool) (v : Fin G.nV) (s : Terminal n m) : Prop :=
  terminalBlue s = b ∧ rootHeight c s v < cutScale G c

private theorem unique_root {c : Fin G.nE → ℕ} {b v} {s t : Terminal n m}
    (hs : InBall c b v s) (ht : InBall c b v t) : s = t := by
  by_contra ne
  exact (disjoint_root_balls c (apart (hs.1.trans ht.1.symm) ne) hs.2).asymm ht.2

noncomputable def ballRoot (c : Fin G.nE → ℕ) (b : Bool) (v : Fin G.nV) :
    Option (Terminal n m) := by
  classical
  exact if h : ∃ s, InBall c b v s then some h.choose else none

theorem ballRoot_some_iff (c : Fin G.nE → ℕ) (b : Bool) (v : Fin G.nV) (s : Terminal n m) :
    ballRoot c b v = some s ↔ InBall c b v s := by
  classical
  unfold ballRoot
  split
  next h => simpa only [Option.some.injEq] using
    (show h.choose = s ↔ InBall c b v s from
      ⟨fun eq => eq ▸ h.choose_spec, fun hs => unique_root h.choose_spec hs⟩)
  next h =>
    constructor
    · intro hn; contradiction
    · intro hs; exact (h ⟨s,hs⟩).elim

inductive PortRole (T : Type)
  | toward (s : T)
  | away (s : T)
  | neutral (s : T)
  deriving DecidableEq

/-- The first vertex is inside the island; the second is across the
physical port. A neutral port names the neighboring ball. -/
noncomputable def role (c : Fin G.nE → ℕ) (b : Bool) (u v : Fin G.nV) :
    Option (PortRole (Terminal n m)) :=
  match ballRoot c b u with
  | some s => if rootHeight c s v < rootHeight c s u then some (.toward s) else some (.away s)
  | none => (ballRoot c b v).map .neutral

/-- The four height identities on an oriented positive physical edge of
a same-color geodesic. The source lies on the first side. -/
structure Crossing (c : Fin G.nE → ℕ) (b : Bool) (e : Fin G.nE)
    (u v : Fin G.nV) (s t : Terminal n m) : Prop where
  sourceColor : terminalBlue s = b
  destinationColor : terminalBlue t = b
  different : s ≠ t
  priced : 0 < cutLength c e
  up : rootHeight c s v = rootHeight c s u + cutLength c e
  down : rootHeight c t u = rootHeight c t v + cutLength c e
  total : rootHeight c s u + rootHeight c t u = 2 * cutScale G c

theorem Crossing.reverse {c : Fin G.nE → ℕ} {b e u v s t} (h : Crossing c b e u v s t) :
    Crossing c b e v u t s := by
  obtain ⟨a,b,ne,pos,up,down,total⟩ := h
  exact ⟨b,a,ne.symm,pos,down,up,by omega⟩

theorem crossing_of_positive_route (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {p : Route G} {w : ℝ} (mem : (p,w) ∈ F) (pos : 0 < w)
    (same : dist p.src p.dst = 2) {e : Fin G.nE} (hp : 0 < cutLength c e)
    {u v} (pre post : PhysicalSteps G) (shape : p.steps = pre ++ (e,v)::post)
    (first : G.WalksTo (G.terminal p.src) pre u) (edge : G.Joins e u v)
    (last : G.WalksTo v post (G.terminal p.dst)) :
    Crossing c (terminalBlue p.src) e u v p.src p.dst := by
  have mid : G.WalksTo u [(e,v)] v := ⟨edge,rfl⟩
  have split : p.steps = pre ++ [(e,v)] ++ post := by simpa using shape
  have inc := (rootHeight_segment_of_positive c dual opt mem pos pre [(e,v)] post split first mid last).2
  have seam := seam_price_of_positive c dual opt mem pos pre [(e,v)] post split first mid last
  have start := rootHeight_separation c p.src p.dst u
  have step := rootHeight_edge c p.dst e edge.symm
  simp only [cutWalkLength,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at inc seam
  rw [same,Nat.mul_comm] at seam start
  exact ⟨rfl,(same_color same).symm,p.distinct,hp,inc,by omega,by omega⟩

/-- At a midpoint of the aggregate interval, no third root of this color
can own an open ball. -/
private theorem no_ball_of_equal {c : Fin G.nE → ℕ} {b u} {s : Terminal n m}
    (color : terminalBlue s = b) (hs : rootHeight c s u = cutScale G c) :
    ballRoot c b u = none := by
  cases eq : ballRoot c b u with
  | none => rfl
  | some r =>
    have hr := (ballRoot_some_iff c b u r).mp eq
    by_cases rs : r = s
    · subst r; exact (hs.not_lt hr.2).elim
    · exact (hs.not_gt (disjoint_root_balls c (apart (hr.1.trans color.symm) rs) hr.2)).elim

theorem Crossing.outward_role {c : Fin G.nE → ℕ} {b e u v s t} (h : Crossing c b e u v s t) :
    role c b u v = if rootHeight c s u < cutScale G c then some (.away s)
      else if cutScale G c < rootHeight c s u then some (.toward t) else some (.neutral t) := by
  obtain ⟨cs,ct,_,hp,up,down,total⟩ := h
  unfold role
  by_cases hs : rootHeight c s u < cutScale G c
  · rw [(ballRoot_some_iff c b u s).mpr ⟨cs,hs⟩]
    simp [hs,show ¬rootHeight c s v < rootHeight c s u by omega]
  by_cases high : cutScale G c < rootHeight c s u
  · rw [(ballRoot_some_iff c b u t).mpr ⟨ct,by omega⟩]
    simp [hs,high,show rootHeight c t v < rootHeight c t u by omega]
  · have eu : rootHeight c s u = cutScale G c := by omega
    rw [no_ball_of_equal cs eu, (ballRoot_some_iff c b v t).mpr ⟨ct,by omega⟩]
    simp [hs,high]

/-- All root heights agree throughout a zero component of the original
ordinary graph, without a preliminary choice of local roots. -/
theorem height_on_island (c : Fin G.nE → ℕ) {base v : Fin G.nV}
    (hv : v ∈ CutParity.zeroComponent G c base) (s : Terminal n m) :
    rootHeight c s v = rootHeight c s base := by
  unfold rootHeight
  apply Finset.sum_congr rfl
  intro f hf
  rw [CutParity.zeroComponent_constant G c hv f hf]

/-- Along the cut portion of any positive path in one island, the two
physical roles are opposite at a rooted island, or carry distinct labels at
a neutral island. Boundary prices and labels determine these roles. -/
theorem roles_of_island_visit {c : Fin G.nE → ℕ} {b e j base u v u' v' s t}
    (left : Crossing c b e u v t s) (right : Crossing c b j u' v' s t)
    (hu : u ∈ CutParity.zeroComponent G c base) (hu' : u' ∈ CutParity.zeroComponent G c base) :
    (role c b u v = some (.toward s) ∧ role c b u' v' = some (.away s)) ∨
    (role c b u v = some (.away t) ∧ role c b u' v' = some (.toward t)) ∨
    (role c b u v = some (.neutral s) ∧ role c b u' v' = some (.neutral t) ∧ s ≠ t) := by
  rw [left.outward_role,right.outward_role]
  have eq := (height_on_island c hu s).trans (height_on_island c hu' s).symm
  have total := left.total
  split_ifs <;> simp_all <;> first | exact right.different | omega

end Multiflow.DoubleClique.Island.PortGeometry
