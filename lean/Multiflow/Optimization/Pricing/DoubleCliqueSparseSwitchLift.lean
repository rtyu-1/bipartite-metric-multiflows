import Multiflow.Optimization.Pricing.DoubleCliqueSparseSwitchDegree
import Multiflow.Existence.Splitting.DoubleCliqueFourValentTransport

/-! Simultaneous forward transport through the physical sparse switch. -/
namespace Multiflow.DoubleClique.SparseTurns.SwitchGraph

open Multiflow.DegreeFour (Reach)
open FourValent Island
open private number base entrance owner_port terminal from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
open private joins_ends from Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring
open private charge total_charge packet_of_reach from Multiflow.Existence.Splitting.DoubleCliqueFourValentTransport
open private total total_mono load_packetStock value_packetStock from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock

variable {n m : ℕ} (G : Network n m) (rows : List (Row G))

/-- A crossing can be used in either direction. -/
def ListsTurn (a b : Port G) : Prop :=
  ∃ i : Fin rows.length,
    ((rows.get i).arrival = a ∧ (rows.get i).departure = b) ∨
    ((rows.get i).arrival = b ∧ (rows.get i).departure = a)

/-- All pairs of distinct used incidences at the same ordinary vertex of
this simple route have a crossing in the physical row list. -/
def CoversRoute (p : Route G) : Prop :=
  ∀ e b j c, p.uses e → p.uses j → endpoint e b = endpoint j c →
    port G e b ≠ port G j c → (∀ t, G.terminal t ≠ endpoint e b) →
    ListsTurn G rows (port G e b) (port G j c)

private def edgeOfPort (a : Port G) : Fin G.nE := ⟨a.val/2,by omega⟩

private theorem edgeOfPort_port (e : Fin G.nE) (b : Bool) :
    edgeOfPort G (port G e b) = e := by
  apply Fin.ext
  cases b <;> simp [edgeOfPort,port]
  all_goals omega

/-- A wire segment is charged to the physical parent edge ending in its port.
Closing edges carry no charge. -/
def parentEdge (f : Fin (network G rows).nE) : Option (Fin G.nE) :=
  if h : f.val < G.nE then some ⟨f.val,h⟩ else (segmentOwner G rows f).map (edgeOfPort G)

private theorem parent_of_segment {f} {e : Fin G.nE} {b}
    (hs : segmentOwner G rows f = some (port G e b)) : parentEdge G rows f = some e := by
  have large : ¬ f.val < G.nE := by
    intro small
    simp [segmentOwner,Nat.not_le.mpr small] at hs
  simp [parentEdge,large,hs,edgeOfPort_port]

private def anchor (e : Fin G.nE) (b : Bool) : Fin (network G rows).nV :=
  number G rows (entrance G rows (port G e b))

private theorem pinned {e : Fin G.nE} {b} {t : Terminal n m}
    (h : endpoint e b = G.terminal t) :
    anchor G rows e b = (network G rows).terminal t := by
  have own : owner G (port G e b) = G.terminal t := (owner_port G e b).trans h
  have ht : terminal G (G.terminal t) = true := by simp [terminal]
  simp only [anchor,entrance,own,ht,if_true]
  rfl

private theorem across (e : Fin G.nE) (b : Bool) :
    Reach (network G rows).edge (fun f => parentEdge G rows f = some e)
      (anchor G rows e b) (anchor G rows e (!b)) := by
  have r := Reach.edge (edge := (network G rows).edge)
    (allowed := fun f => parentEdge G rows f = some e) (external G rows e)
    (by simp [external,parentEdge,e.isLt])
  have direct : Reach (network G rows).edge (fun f => parentEdge G rows f = some e)
      (anchor G rows e false) (anchor G rows e true) := by
    simpa only [network,external,e.isLt,dif_pos,anchor] using r
  cases b
  · exact direct
  · exact direct.symm

private theorem meet {p : Route G} (cover : CoversRoute G rows p)
    {e j : Fin G.nE} {b c : Bool} (he : p.uses e) (hj : p.uses j)
    (eq : endpoint e b = endpoint j c) :
    Reach (network G rows).edge (fun f => ∃ x, parentEdge G rows f = some x ∧ p.uses x)
      (anchor G rows e b) (anchor G rows j c) := by
  by_cases same : port G e b = port G j c
  · unfold anchor; rw [same]; exact .refl _
  by_cases term : ∃ t, G.terminal t = endpoint e b
  · obtain ⟨t,ht⟩ := term
    rw [pinned G rows ht.symm,pinned G rows (eq.symm.trans ht.symm)]
    exact .refl _
  have ordinary (q : Port G) (hq : owner G q = endpoint e b) :
      entrance G rows q = base G rows q := by simp [entrance,terminal,hq,term]
  obtain ⟨i,h|h⟩ := cover e b j c he hj eq same (fun t ht => term ⟨t,ht⟩)
  all_goals
    have a := ordinary _ (owner_port G e b)
    have d := ordinary _ ((owner_port G j c).trans eq.symm)
    simp only [anchor,a,d]
  · obtain ⟨h₁,h₂⟩ := h
    have r := turn_reach G rows i
    dsimp only at r
    rw [h₁,h₂] at r
    apply r.mono
    rintro f (hf|hf)
    · exact ⟨e,parent_of_segment G rows hf,he⟩
    · exact ⟨j,parent_of_segment G rows hf,hj⟩
  · obtain ⟨h₁,h₂⟩ := h
    have r := turn_reach G rows i
    dsimp only at r
    rw [h₁,h₂] at r
    apply r.symm.mono
    rintro f (hf|hf)
    · exact ⟨j,parent_of_segment G rows hf,hj⟩
    · exact ⟨e,parent_of_segment G rows hf,he⟩

/-- Concatenate the specified turns and the original external edge IDs along
one physical route, retaining the owner bound on every edge of the walk. -/
theorem lift_route_reach (p : Route G) (cover : CoversRoute G rows p) :
    Reach (network G rows).edge (fun f => ∃ e, parentEdge G rows f = some e ∧ p.uses e)
      ((network G rows).terminal p.src) ((network G rows).terminal p.dst) := by
  let A := fun f => ∃ e, parentEdge G rows f = some e ∧ p.uses e
  have cross (e : Fin G.nE) (b : Bool) (h : p.uses e) :
      Reach (network G rows).edge A (anchor G rows e b) (anchor G rows e (!b)) :=
    (across G rows e b).mono fun _ hf => ⟨e,hf,h⟩
  have through (xs : List (Fin G.nE × Fin G.nV)) {u} (e : Fin G.nE) (b : Bool)
      (head : endpoint e b = u) (he : p.uses e) (hw : G.WalksTo u xs (G.terminal p.dst))
      (used : ∀ j ∈ xs.map Prod.fst, p.uses j = true) :
      Reach (network G rows).edge A (anchor G rows e b) ((network G rows).terminal p.dst) := by
    induction xs generalizing u e b with
    | nil =>
      change u = G.terminal p.dst at hw
      rw [pinned G rows (head.trans hw)]
      exact .refl _
    | cons z xs ih =>
      obtain ⟨j,next⟩ := z
      obtain ⟨join,rest⟩ := hw
      obtain ⟨c,d,hc,hd,rfl⟩ := joins_ends join
      have hj := used j (by simp)
      exact (meet G rows cover he hj (head.trans hc.symm)).trans
        ((cross j c hj).trans (ih j (!c) hd hj rest (fun k hk => used k (by simp [hk]))))
  have hw := p.walksTo
  have used : ∀ e ∈ p.steps.map Prod.fst, p.uses e = true :=
    fun _ he => List.contains_iff_mem.mpr he
  cases h : p.steps with
  | nil =>
    rw [h] at hw
    exact (p.distinct (G.terminal_injective hw)).elim
  | cons z xs =>
    obtain ⟨e,v⟩ := z
    rw [h] at hw used
    obtain ⟨join,rest⟩ := hw
    obtain ⟨b,c,hb,hc,rfl⟩ := joins_ends join
    have he := used e (by simp)
    rw [← pinned G rows hb]
    exact (cross e b he).trans (through xs e (!b) hc he rest (fun j hj => used j (by simp [hj])))

/-- All covered positive-weight routes can be lifted at once. Even if their
turn walks share a wire, their total load there is bounded by the load of
that wire's physical parent edge. Zero-weight routes require no crossings. -/
theorem lift_stock (F : Stock G) (fits : Feasible G (fun _ => 1) F)
    (cover : ∀ z ∈ F, 0 < z.2 → CoversRoute G rows z.1) :
    ∃ J : Stock (network G rows), Feasible _ (fun _ => 1) J ∧ value F ≤ value J ∧
      ∀ k, OnGrid k F → OnGrid k J := by
  classical
  have packets (p : Route G) : ∃ R : List (Route (network G rows)),
      CoversRoute G rows p → dist p.src p.dst ≤ packetReward R ∧
        ∀ f, packetHits R f ≤ charge p (parentEdge G rows f) := by
    by_cases h : CoversRoute G rows p
    · obtain ⟨R,a,b⟩ := packet_of_reach (parentEdge G rows) p (lift_route_reach G rows p h)
      exact ⟨R,fun _ => ⟨a,b⟩⟩
    · exact ⟨[],fun h' => (h h').elim⟩
  choose packet good using packets
  refine ⟨packetStock F packet,⟨?_,?_⟩,?_,fun _ => packetStock_grid F packet⟩
  · intro w hw
    obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    exact fits.1 z hz
  · intro f
    apply (load_packetStock F packet fits.1 f).trans
    apply (total_mono F fits.1 _ (fun p => (charge p (parentEdge G rows f) : ℝ)) ?_).trans
    · rw [total_charge]
      cases parentEdge G rows f with
      | none => simp
      | some e => exact fits.2 e
    · intro z hz pos
      dsimp only
      exact_mod_cast (good z.1 (cover z hz pos)).2 f
  · rw [value_packetStock]
    apply total_mono F fits.1 (fun p => (dist p.src p.dst : ℝ)) _
    intro z hz pos
    exact_mod_cast (good z.1 (cover z hz pos)).1

/-- Contraction bounds all competing switch stocks. Thus covering just one
parent optimum gives equality of optima, and preserves its denominator. -/
theorem lift_optimal (locality : Local G rows) (F : Stock G)
    (opt : Optimal G (fun _ => 1) F)
    (cover : ∀ z ∈ F, 0 < z.2 → CoversRoute G rows z.1) :
    ∃ J : Stock (network G rows), Optimal _ (fun _ => 1) J ∧ value J = value F ∧
      ∀ k, OnGrid k F → OnGrid k J := by
  obtain ⟨J,feas,up,grid⟩ := lift_stock G rows F opt.1 cover
  have bound (K : Stock (network G rows)) (hk : Feasible _ (fun _ => 1) K) :
      value K ≤ value F := by
    obtain ⟨ok,down,_⟩ := project_stock G rows locality K hk
    exact down.trans (opt.2 _ ok)
  exact ⟨J,⟨feas,fun K hk => (bound K hk).trans up⟩,le_antisymm (bound J feas) up,grid⟩

/-- The loop-padded, four-valent physical child attains the same optimum. -/
theorem padded_lift_optimal (locality : Local G rows) (euler : InnerEuler G (fun _ => 1))
    (ord : OrdinaryTurns G rows) (F : Stock G) (opt : Optimal G (fun _ => 1) F)
    (cover : ∀ z ∈ F, 0 < z.2 → CoversRoute G rows z.1) :
    let H := network G rows
    UnitFour (Pad.graph H) (Pad.cap H) ∧
      ∃ P : Stock (Pad.graph H), Optimal _ (Pad.cap H) P ∧ value P = value F ∧
        ∀ k, OnGrid k F → OnGrid k P := by
  refine ⟨padded_unitFour G rows euler ord,?_⟩
  obtain ⟨J,hJ,eq,grid⟩ := lift_optimal G rows locality F opt cover
  let D := Pad.wiring (network G rows)
  obtain ⟨P,hP,up,onGrid⟩ := D.lift_stock J hJ.1
  have bound (K : Stock (Pad.graph (network G rows))) (hk : Feasible _ (Pad.cap _) K) :
      value K ≤ value J := by
    obtain ⟨R,hr,down,_⟩ := D.project_stock K hk
    exact down.trans (hJ.2 _ hr)
  exact ⟨P,⟨hP,fun K hk => (bound K hk).trans up⟩,(le_antisymm (bound P hP) up).trans eq,
    fun k hg => onGrid k (grid k hg)⟩

end Multiflow.DoubleClique.SparseTurns.SwitchGraph
