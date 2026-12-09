import Multiflow.Existence.Reassembly.Stems

/-! Lift a complete split of four unit ports through their original center.
Expansion may revisit the center; erase cycles before counting path loads. -/
namespace Multiflow.UnitSplit

private theorem append_walk {G : Instance} {u w v : Fin G.nV} {a b}
    (ha : G.WalksTo u a w) (hb : G.WalksTo w b v) : G.WalksTo u (a ++ b) v := by
  induction a generalizing u with
  | nil => change u = w at ha; exact ha ▸ hb
  | cons st rest ih =>
    rcases st with ⟨e,x⟩
    exact ⟨ha.1, ih ha.2⟩

private def SimpleOn (G : Instance) (ok : Fin G.nE → Prop) (u v : Fin G.nV) :=
  ∃ steps, G.WalksTo u steps v ∧ (u :: steps.map Prod.snd).Nodup ∧
    ∀ e ∈ steps.map Prod.fst, ok e

private theorem suffix {G : Instance} {ok : Fin G.nE → Prop} {u v x : Fin G.nV}
    (steps : List (Fin G.nE × Fin G.nV)) (w : G.WalksTo u steps v)
    (nd : (u :: steps.map Prod.snd).Nodup) (allowed : ∀ e ∈ steps.map Prod.fst, ok e)
    (hx : x ∈ u :: steps.map Prod.snd) : SimpleOn G ok x v := by
  induction steps generalizing u with
  | nil =>
    obtain rfl : x = u := by simpa using hx
    exact ⟨[], w, nd, allowed⟩
  | cons st rest ih =>
    rcases st with ⟨e,y⟩
    rcases List.mem_cons.mp hx with eq | later
    · subst x
      exact ⟨_, w, nd, allowed⟩
    · exact ih w.2 (List.nodup_cons.mp nd).2
        (fun f hf => allowed f (.tail _ hf)) later

/-- Erasing cycles keeps both endpoints and only uses allowed physical edges. -/
theorem simple_walk_on {G : Instance} {ok : Fin G.nE → Prop} {u v : Fin G.nV}
    (s : List (Fin G.nE × Fin G.nV)) (w : G.WalksTo u s v)
    (allowed : ∀ e ∈ s.map Prod.fst, ok e) :
    ∃ t, G.WalksTo u t v ∧ (u :: t.map Prod.snd).Nodup ∧ ∀ e ∈ t.map Prod.fst, ok e := by
  induction s generalizing u with
  | nil => exact ⟨[], w, by simp, allowed⟩
  | cons st rest ih =>
    rcases st with ⟨e,y⟩
    obtain ⟨t, wt, nt, ot⟩ := ih w.2 (fun f hf => allowed f (.tail _ hf))
    by_cases h : u ∈ y :: t.map Prod.snd
    · exact suffix t wt nt ot h
    · refine ⟨(e,y) :: t, ⟨w.1,wt⟩, List.nodup_cons.mpr ⟨h,nt⟩, ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with he | ht
      · subst f; exact allowed e (.head _)
      · exact ot f ht

/-- Every supporting physical edge belongs to a particular edge of the split
graph. Its load after expansion is charged to that edge only. -/
structure Expansion (G H : Instance) where
  vertex : Fin H.nV → Fin G.nV
  owner : Fin G.nE → Fin H.nE
  source : ∀ k, vertex (H.source k) = G.source k
  target : ∀ k, vertex (H.target k) = G.target k
  quota : H.demand = G.demand
  capacity : ∀ e, H.capacity (owner e) ≤ G.capacity e
  expand : ∀ h u v, H.Joins h u v → ∃ s, G.WalksTo (vertex u) s (vertex v) ∧
    ∀ e ∈ s.map Prod.fst, owner e = h

private theorem expand_walk {G H : Instance} (X : Expansion G H) {u v}
    (s : List (Fin H.nE × Fin H.nV)) (w : H.WalksTo u s v) :
    ∃ t, G.WalksTo (X.vertex u) t (X.vertex v) ∧
      ∀ e ∈ t.map Prod.fst, X.owner e ∈ s.map Prod.fst := by
  induction s generalizing u with
  | nil => change u = v at w; exact ⟨[], congrArg X.vertex w, by simp⟩
  | cons st rest ih =>
    rcases st with ⟨h,y⟩
    obtain ⟨a,wa,oa⟩ := X.expand h u y w.1
    obtain ⟨b,wb,ob⟩ := ih w.2
    refine ⟨a ++ b, append_walk wa wb, ?_⟩
    intro e he
    rw [List.map_append, List.mem_append] at he
    rcases he with ha | hb
    · rw [oa e ha]; exact .head _
    · exact .tail _ (ob e hb)

private theorem route_exists {G H : Instance} (X : Expansion G H) (p : Route H) :
    ∃ r : Route G, r.commodity = p.commodity ∧
      ∀ e, r.uses e = true → p.uses (X.owner e) = true := by
  obtain ⟨t,wt,ht⟩ := expand_walk X p.steps p.walksTo
  rw [X.source, X.target] at wt
  obtain ⟨s,ws,ns,os⟩ := simple_walk_on t wt ht
  refine ⟨⟨p.commodity,s,ws,ns⟩,rfl,?_⟩
  intro e he
  exact List.contains_iff_mem.mpr (os e (List.contains_iff_mem.mp he))

private theorem weight_mono {G : Instance} (F : NatStock G) {P Q : Route G → Bool}
    (h : ∀ p, P p = true → Q p = true) :
    Stock.weightWhere F P ≤ Stock.weightWhere F Q := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rcases t with ⟨p,w⟩
    simp only [Stock.weightWhere]
    apply Nat.add_le_add _ ih
    cases hp : P p with
    | false => simp
    | true => simp [h p hp]

theorem Expansion.lift_stock {G H : Instance} (X : Expansion G H)
    (F : NatStock H) :
    ∃ L : NatStock G, (∀ k, L.amount k = F.amount k) ∧
      ∀ e, L.load e ≤ F.load (X.owner e) := by
  classical
  let r := fun p => (route_exists X p).choose
  let L := F.map fun pw => (r pw.1,pw.2)
  have transform (P : Route G → Bool) :
      Stock.weightWhere L P = Stock.weightWhere F (fun p => P (r p)) :=
    Stock.weightWhere_map F r id rfl (fun _ _ => rfl) P
  refine ⟨L, ?_, ?_⟩
  · intro k
    change Stock.weightWhere L _ = _
    rw [transform]
    have comm (p : Route H) : (r p).commodity = p.commodity := (route_exists X p).choose_spec.1
    simp only [comm]
    rfl
  · intro e
    change Stock.weightWhere L _ ≤ _
    rw [transform]
    exact weight_mono F (fun p => (route_exists X p).choose_spec.2 e)

theorem Expansion.half_lift {G H : Instance} (X : Expansion G H)
    (feasible : H.HalfIntegrallyFeasible) : G.HalfIntegrallyFeasible := by
  obtain ⟨F, hq, hc⟩ := feasible
  obtain ⟨L, q, c⟩ := X.lift_stock F
  refine ⟨L, fun k => (q k).trans (by rw [hq, X.quota]), ?_⟩
  exact fun e => (c e).trans ((hc _).trans (Nat.mul_le_mul_left 2 (X.capacity e)))

/-- Append a list of distinguished unit edges to a fixed remainder graph.
The left Fin summand keeps the original edge identities. -/
def addUnits (G : Instance) (n : Nat) (edges : Fin n → Fin G.nV × Fin G.nV) : Instance :=
  { G with
    nE := G.nE + n
    edge := Fin.addCases G.edge edges
    capacity := Fin.addCases G.capacity (fun _ => 1) }

def original (G : Instance) (v : Fin G.nV) (port : Fin 4 → Fin G.nV) : Instance :=
  addUnits G 4 fun i => (v,port i)

private def left (j : Fin 2) : Fin 4 := ⟨2*j.val,by omega⟩
private def right (j : Fin 2) : Fin 4 := ⟨2*j.val+1,by omega⟩
private def pairOf (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩

/-- The first shortcut joins ports 0 and 1; the second joins ports 2 and 3.
Reordering the ports gives any of the three pairings. -/
def splitGraph (G : Instance) (port : Fin 4 → Fin G.nV) : Instance :=
  addUnits G 2 fun j => (port (left j),port (right j))

private def splitOwner (G : Instance) : Fin (G.nE + 4) → Fin (G.nE + 2) :=
  Fin.addCases (Fin.castAdd 2) (fun i => Fin.natAdd G.nE (pairOf i))

/-- Realize each shortcut by its own two physical arms. The four unit edges
have distinct identities even if exterior port vertices coincide. -/
def fourPortExpansion (G : Instance) (v : Fin G.nV) (port : Fin 4 → Fin G.nV) :
    Expansion (original G v port) (splitGraph G port) where
  vertex := id
  owner := splitOwner G
  source _ := rfl
  target _ := rfl
  quota := rfl
  capacity := by
    refine Fin.addCases ?_ ?_
    · intro i; simp [splitOwner,splitGraph,original,addUnits,Fin.addCases_left]
    · intro i; simp [splitOwner,splitGraph,original,addUnits,Fin.addCases_right]
  expand := by
    have splice (j : Fin 2) (i k : Fin 4) (oi : pairOf i = j) (ok : pairOf k = j) :
        ∃ t, (original G v port).WalksTo (port i) t (port k) ∧
          ∀ e ∈ t.map Prod.fst, splitOwner G e = Fin.natAdd G.nE j := by
      refine ⟨[(Fin.natAdd G.nE i,v),(Fin.natAdd G.nE k,port k)], ?_, ?_⟩
      · refine ⟨Or.inr ?_, Or.inl ?_, rfl⟩ <;> simp [original,addUnits,Fin.addCases_right]
      · intro e he
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [splitOwner,Fin.addCases_right,oi,ok]
    refine Fin.addCases ?_ ?_
    · intro i u w hh
      refine ⟨[(Fin.castAdd 4 i,w)], ⟨?_,rfl⟩, ?_⟩
      · simpa [Instance.Joins,original,splitGraph,addUnits,Fin.addCases_left] using hh
      · intro e he
        have eq : e = Fin.castAdd 4 i := by simpa using he
        simp [eq, splitOwner, Fin.addCases_left]
    · intro j u w hh
      have ho : pairOf (left j) = j := by apply Fin.ext; dsimp [left,pairOf]; omega
      have he : pairOf (right j) = j := by apply Fin.ext; dsimp [right,pairOf]; omega
      rcases hh with hh | hh
      · have hw : (port (left j),port (right j)) = (u,w) := by
          simpa [splitGraph,addUnits,Fin.addCases_right] using hh
        rcases Prod.mk.inj hw with ⟨rfl,rfl⟩
        exact splice j _ _ ho he
      · have hw : (port (left j),port (right j)) = (w,u) := by
          simpa [splitGraph,addUnits,Fin.addCases_right] using hh
        rcases Prod.mk.inj hw with ⟨rfl,rfl⟩
        exact splice j _ _ he ho

/-- Any half-integral stock on the split graph lifts on the same half grid.
All six quotas and original per-edge capacities are preserved. -/
theorem unit_split_lift (G : Instance) (v : Fin G.nV) (port : Fin 4 → Fin G.nV)
    (stock : (splitGraph G port).HalfIntegrallyFeasible) :
    (original G v port).HalfIntegrallyFeasible :=
  (fourPortExpansion G v port).half_lift stock

theorem two_fewer_edges (G : Instance) (v : Fin G.nV) (port : Fin 4 → Fin G.nV) :
    (splitGraph G port).nE + 2 = (original G v port).nE := rfl

private def total (G : Instance) (price : Fin G.nV → Fin G.nV → Nat → Nat) : Nat :=
  ((List.finRange G.nE).map fun e => price (G.edge e).1 (G.edge e).2 (G.capacity e)).sum

private theorem total_add (G : Instance) (n : Nat) (edges : Fin n → Fin G.nV × Fin G.nV)
    (price : Fin G.nV → Fin G.nV → Nat → Nat) :
    total (addUnits G n edges) price =
      total G price + ((List.finRange n).map fun i => price (edges i).1 (edges i).2 1).sum := by
  unfold total
  change ((List.finRange (G.nE+n)).map _).sum = _
  rw [Stems.sum_finRange_split (m := G.nE) (n := n)]
  simp [addUnits,Fin.addCases_left,Fin.addCases_right]

private theorem four : List.finRange 4 = [0,1,2,3] := by decide
private theorem two : List.finRange 2 = [0,1] := by decide

/-- Every exterior vertex keeps its capacity-degree. The old center has
exactly four additional incidences. The formula counts loops twice. -/
theorem original_degree (G : Instance) (v : Fin G.nV) (port : Fin 4 → Fin G.nV) (x : Fin G.nV) :
    (original G v port).supplyDegree x = (splitGraph G port).supplyDegree x +
      (if v = x then 4 else 0) := by
  let atX := fun a b : Fin G.nV => fun c : Nat =>
    (if a = x then c else 0) + (if b = x then c else 0)
  change total (original G v port) atX = total (splitGraph G port) atX + _
  unfold original splitGraph
  rw [total_add,total_add,four,two]
  have l₀ : left 0 = 0 := rfl
  have r₀ : right 0 = 1 := rfl
  have l₁ : left 1 = 2 := rfl
  have r₁ : right 1 = 3 := rfl
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l₀,r₀,l₁,r₁,atX]
  by_cases h : v = x <;> simp [h] <;> omega

theorem split_euler_iff (G : Instance) (v : Fin G.nV) (port : Fin 4 → Fin G.nV) :
    (splitGraph G port).JointEuler ↔ (original G v port).JointEuler := by
  have mod_eq (x : Fin G.nV) :
      ((original G v port).supplyDegree x + (original G v port).demandDegree x) % 2 =
      ((splitGraph G port).supplyDegree x + (splitGraph G port).demandDegree x) % 2 := by
    rw [original_degree]
    change (_ + _ + G.demandDegree x) % 2 = (_ + G.demandDegree x) % 2
    split <;> omega
  exact ⟨fun h x => (mod_eq x).trans (h x), fun h x => (mod_eq x).symm.trans (h x)⟩

def physicalCapacity (G : Instance) : Nat := total G fun _ _ c => c

def ordinaryCapacity (G : Instance) (ordinary : Fin G.nV → Bool) : Nat :=
  total G fun a b c => if ordinary a && ordinary b then c else 0

theorem two_fewer_capacity_units (G : Instance) (v : Fin G.nV) (port : Fin 4 → Fin G.nV) :
    physicalCapacity (splitGraph G port) + 2 = physicalCapacity (original G v port) := by
  simp [physicalCapacity, original, splitGraph, total_add, four, two]
  rfl

/-- For the repository's lexicographic key, the first coordinate does not
increase and the second strictly falls. The predicate identifying ordinary
vertices is arbitrary subject to the center being ordinary. -/
theorem decreases_induction_key (G : Instance) (v : Fin G.nV) (port : Fin 4 → Fin G.nV)
    (ordinary : Fin G.nV → Bool) (hv : ordinary v = true) :
    (ordinaryCapacity (splitGraph G port) ordinary < ordinaryCapacity (original G v port) ordinary) ∨
    (ordinaryCapacity (splitGraph G port) ordinary = ordinaryCapacity (original G v port) ordinary ∧
      physicalCapacity (splitGraph G port) < physicalCapacity (original G v port)) := by
  have le : ordinaryCapacity (splitGraph G port) ordinary ≤ ordinaryCapacity (original G v port) ordinary := by
    unfold ordinaryCapacity splitGraph original
    rw [total_add,total_add,two,four]
    have l₀ : left 0 = 0 := rfl
    have r₀ : right 0 = 1 := rfl
    have l₁ : left 1 = 2 := rfl
    have r₁ : right 1 = 3 := rfl
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l₀,r₀,l₁,r₁,hv,Bool.true_and]
    apply Nat.add_le_add_left
    cases ordinary (port 0) <;> cases ordinary (port 1) <;>
      cases ordinary (port 2) <;> cases ordinary (port 3) <;> simp
  have := two_fewer_capacity_units G v port
  omega

end Multiflow.UnitSplit
