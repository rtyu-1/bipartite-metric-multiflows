import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalTable
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase

/-! Every old route has compact endpoints, including in graphs with loops
and parallel physical slots. Compact answers are restored by their actual
edge and terminal injections with no optimization call. -/
namespace Multiflow.DoubleClique.Island.ActiveTerminals.View
open CutParity GeneratorAssembly ForkGridPhase
variable {n m k : ℕ} {G : Network n m} (T : View G)

def tag : Terminal T.red T.blue ↪ Terminal n m :=
  ⟨Sum.map T.redTag T.blueTag,Sum.map_injective.mpr ⟨T.redTag.injective,T.blueTag.injective⟩⟩

theorem distance (s t : Terminal T.red T.blue) : dist (T.tag s) (T.tag t)=dist s t := by
  cases s <;> cases t <;> simp [tag,dist]

theorem color (s : Terminal T.red T.blue) : terminalBlue (T.tag s)=terminalBlue s := by cases s <;> rfl

private def padding : Padding T.graph n m where
  size := G.nV
  vertex := T.vertex
  tag := T.tag
  site := ⟨G.terminal,G.terminal_injective⟩
  commute t := (T.commute t).symm
  oldSite := T.represented
  metric := T.distance

private theorem walk (xs : List (Fin G.nE × Fin G.nV)) (u v) :
    T.padding.network.WalksTo u xs v ↔ G.WalksTo u xs v := by
  induction xs generalizing u with
  | nil => rfl
  | cons a xs ih =>
    have eq : T.padding.network.edge a.1=G.edge a.1 := T.edges a.1
    simp only [Network.WalksTo,Network.Joins,eq,ih]

private def restore (p : Route T.padding.network) : Route G :=
  ⟨p.src,p.dst,p.distinct,p.steps,(T.walk _ _ _).mp p.walksTo,p.simple,p.interior⟩

private def wrap (p : Route G) : Route T.padding.network :=
  ⟨p.src,p.dst,p.distinct,p.steps,(T.walk _ _ _).mpr p.walksTo,p.simple,p.interior⟩

/-- Both terminal IDs are translated back to the original color class.
The ordered list of physical edge IDs is preserved pointwise. -/
def route (p : Route T.graph) : Route G := T.restore (T.padding.route p)

theorem covers_route : Function.Surjective T.route := by
  intro q
  obtain ⟨r,eq⟩ := T.padding.route_surjective (T.wrap q)
  exact ⟨r,congrArg T.restore eq⟩

theorem uses (p : Route T.graph) (e : Fin G.nE) : (T.route p).uses e=p.uses e := by
  simp [route,restore,Padding.route,Padding.step,Route.uses,List.map_map,Function.comp_def]

theorem ends (p : Route T.graph) : (T.route p).src=T.tag p.src ∧ (T.route p).dst=T.tag p.dst := ⟨rfl,rfl⟩

theorem degree_eq (c : Fin G.nE→ℕ) (v : Fin T.graph.nV) :
    degree T.graph c v=degree G c (T.vertex v) := by
  unfold degree
  apply Finset.sum_congr rfl
  intro e _
  rw [←T.edges]
  simp [graph]

theorem ordinary (v : Fin T.graph.nV) : Ordinary T.graph v ↔ Ordinary G (T.vertex v) := by
  constructor
  · intro localOrd t eq
    obtain ⟨s,rfl⟩ := T.represented t v eq.symm
    exact localOrd s (T.vertex.injective (eq.trans (T.commute s).symm))
  · intro oldOrd s eq
    exact oldOrd (T.tag s) ((congrArg T.vertex eq).trans (T.commute s))

theorem euler (c : Fin G.nE→ℕ) (eu : InnerEuler G c) : InnerEuler T.graph c := by
  intro x ord
  rw [T.degree_eq]
  exact eu _ ((T.ordinary x).mp ord)

theorem normal (c : Fin G.nE→ℕ) (norm : UnitFour G c) : UnitFour T.graph c :=
  ⟨norm.1,fun v ord => (T.degree_eq c v).trans (norm.2 _ ((T.ordinary v).mp ord))⟩

abbrev stock (F : Stock T.graph) : Stock G := F.map (fun z => (T.route z.1,z.2))

theorem stock_surj : Function.Surjective T.stock := by
  intro H
  induction H with
  | nil => exact ⟨[],rfl⟩
  | cons z H ih =>
    obtain ⟨p,hp⟩ := T.covers_route z.1
    obtain ⟨J,rfl⟩ := ih
    exact ⟨(p,z.2)::J,by simp [stock,hp]⟩

theorem score (F : Stock T.graph) : value (T.stock F)=value F := by
  simp [value,stock,List.map_map,Function.comp_def,(T.ends _).1,(T.ends _).2,T.distance]

theorem loads (F : Stock T.graph) (e : Fin G.nE) : load (T.stock F) e=load F e := by
  simp [load,stock,List.map_map,Function.comp_def,T.uses]

theorem feasible (c : Fin G.nE→ℕ) (F : Stock T.graph) : Feasible G c (T.stock F) ↔ Feasible T.graph c F := by
  constructor
  · intro fit
    exact ⟨fun z hz => fit.1 (T.route z.1,z.2) (List.mem_map.mpr ⟨z,hz,rfl⟩),fun e => T.loads F e ▸ fit.2 e⟩
  · intro fit
    refine ⟨?_,fun e => (T.loads F e).trans_le (fit.2 e)⟩
    intro z hz
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hz
    exact fit.1 _ mem

theorem optimal (c : Fin G.nE→ℕ) (F : Stock T.graph) : Optimal G c (T.stock F) ↔ Optimal T.graph c F := by
  constructor
  · intro opt
    exact ⟨(T.feasible c F).mp opt.1,fun J fit => (T.score J).symm.trans_le ((opt.2 (T.stock J)
      ((T.feasible c J).mpr fit)).trans_eq (T.score F))⟩
  · intro opt
    refine ⟨(T.feasible c F).mpr opt.1,?_⟩
    intro H fit
    obtain ⟨J,rfl⟩ := T.stock_surj H
    simpa only [T.score] using opt.2 J ((T.feasible c J).mp fit)

def counts (ps : Counts T.graph) : Counts G := ps.map (fun z => (T.route z.1,z.2))

theorem interpret_eq (k : ℕ) (ps : Counts T.graph) : interpret k (T.counts ps)=T.stock (interpret k ps) := by
  simp [interpret,counts,stock,List.map_map,Function.comp_def]

def recover (c : Fin G.nE→ℕ) (a : Answer T.graph c k) : Answer G c k :=
  ⟨T.counts a.val,(T.interpret_eq k a.val).symm ▸ (T.optimal c _).mpr a.property⟩

end Multiflow.DoubleClique.Island.ActiveTerminals.View
