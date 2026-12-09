import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartArrayFork

/-! Parity and degree under the literal trail-array updates. A suppressed
loop removes exactly two incidences at its common endpoint. -/
namespace Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver
open private mapIndex from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartArray
variable {r : Nat} {G : Network 2 r}

def portCount (w : Fin G.nV) (rs : List (Road G)) :=
  (rs.map fun p => (if p.left=w then 1 else 0) + (if p.right=w then 1 else 0)).sum

private def tick (u w : Fin G.nV) := if u=w then 1 else 0

theorem degree_topology (w : Fin G.nV) (rs : List (Road G)) :
    degree (topology G rs) (fun _ => 1) w = portCount w rs :=
  mapIndex rs (fun p => (if p.left=w then 1 else 0)+(if p.right=w then 1 else 0))

private theorem portCount_cons (p : Road G) (ps : List (Road G)) (w : Fin G.nV) :
    portCount w (p::ps) = tick p.left w + tick p.right w + portCount w ps := rfl

private theorem partition_ports (v w : Fin G.nV) (rs : List (Road G)) :
    portCount w rs = portCount w (rs.filter fun p => p.left != v && p.right != v) +
      ((rs.filterMap fun p => p.atLeft v).map fun a => tick v w + tick a.1 w).sum := by
  induction rs with
  | nil => simp [portCount]
  | cons p rs ih =>
    by_cases l : p.left=v
    · have pick : p.atLeft v = some ⟨p.right,l ▸ p.path⟩ := by simp only [Road.atLeft,dif_pos l]
      have skip : (p.left != v && p.right != v) = false := by simp [l]
      simp only [portCount_cons,List.filterMap_cons,pick,List.map_cons,List.sum_cons,List.filter_cons,
        skip,Bool.false_eq_true,if_false,Option.elim_some] at *
      rw [l]
      omega
    by_cases rt : p.right=v
    · have pick : p.atLeft v = some ⟨p.left,rt ▸ p.path.reverse⟩ :=
        by simp only [Road.atLeft,dif_neg l,dif_pos rt]
      have skip : (p.left != v && p.right != v) = false := by simp [rt]
      simp only [portCount_cons,List.filterMap_cons,pick,List.map_cons,List.sum_cons,List.filter_cons,
        skip,Bool.false_eq_true,if_false,Option.elim_some] at *
      rw [rt]
      omega
    · have pick : p.atLeft v = none := by simp only [Road.atLeft,dif_neg l,dif_neg rt]
      have skip : (p.left != v && p.right != v) = true := by simp [l,rt]
      simp only [List.filterMap_cons,pick,List.filter_cons,skip,if_true,portCount_cons] at *
      omega

private theorem connect_ports {v w : Fin G.nV} (ord : Ordinary G v) (a b : Σ u, Trail G v u) :
    ∃ x, portCount w (connect ord a b) + 2*x = tick a.1 w + tick b.1 w := by
  unfold connect
  split <;> rename_i eq
  · exact ⟨tick a.1 w,by simp [portCount,eq,two_mul]⟩
  · exact ⟨0,by simp [portCount,tick]⟩

private theorem portCount_append (a b : List (Road G)) (w : Fin G.nV) :
    portCount w (a++b) = portCount w a + portCount w b := by simp [portCount]

theorem option_parity (rs : List (Road G)) (v w : Fin G.nV) (ord : Ordinary G v)
    {ps} (sel : ps ∈ options rs v ord) : ∃ k, portCount w ps+2*k = portCount w rs := by
  have old := partition_ports v w rs
  unfold options at sel
  split at sel <;> rename_i h
  · obtain rfl := List.mem_singleton.mp sel
    exact ⟨0,by simpa [h] using old.symm⟩
  · rename_i a b
    obtain rfl := List.mem_singleton.mp sel
    obtain ⟨k,hk⟩ := connect_ports (w:=w) ord a b
    simp only [h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at old
    rw [portCount_append]
    exact ⟨k + tick v w,by omega⟩
  · rename_i a b c d
    obtain ⟨ab,hab⟩ := connect_ports (w:=w) ord a b
    obtain ⟨ac,hac⟩ := connect_ports (w:=w) ord a c
    obtain ⟨ad,had⟩ := connect_ports (w:=w) ord a d
    obtain ⟨bc,hbc⟩ := connect_ports (w:=w) ord b c
    obtain ⟨bd,hbd⟩ := connect_ports (w:=w) ord b d
    obtain ⟨cd,hcd⟩ := connect_ports (w:=w) ord c d
    simp only [h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at old
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sel
    rcases sel with rfl|rfl|rfl <;> simp only [portCount_append]
    · exact ⟨ab+cd+2*tick v w,by omega⟩
    · exact ⟨ac+bd+2*tick v w,by omega⟩
    · exact ⟨ad+bc+2*tick v w,by omega⟩
  · contradiction

/-- The state invariant after a vertex has been removed: road endpoints
are distinct, and each of their ordinary endpoints still occurs in todo. -/
def Ready (vs : List (Fin G.nV)) (rs : List (Road G)) : Prop :=
  ∀ p ∈ rs, p.left ≠ p.right ∧ (Ordinary G p.left → p.left ∈ vs) ∧
    (Ordinary G p.right → p.right ∈ vs)

theorem option_ready (rs : List (Road G)) (v : Fin G.nV) (vs : List (Fin G.nV))
    (ready : Ready (v::vs) rs) (ord : Ordinary G v) {ps}
    (sel : ps ∈ options rs v ord) : Ready vs ps := by
  let out := rs.filter fun p => p.left != v && p.right != v
  have basic : Ready vs out := by
    intro p mem
    obtain ⟨h,pred⟩ := List.mem_filter.mp mem
    obtain ⟨neq,left,right⟩ := ready p h
    have away : p.left ≠ v ∧ p.right ≠ v := by simpa using pred
    exact ⟨neq,fun o => (List.mem_cons.mp (left o)).resolve_left away.1,
      fun o => (List.mem_cons.mp (right o)).resolve_left away.2⟩
  have other (a : Σ u, Trail G v u) (mem : a ∈ rs.filterMap (fun p => p.atLeft v)) :
      Ordinary G a.1 → a.1 ∈ vs := by
    obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨neq,left,right⟩ := ready p hp
    unfold Road.atLeft at eq
    split at eq <;> rename_i h
    · obtain rfl := Option.some.inj eq
      exact fun o => (List.mem_cons.mp (right o)).resolve_left (fun k => neq (h.trans k.symm))
    split at eq <;> rename_i h₂
    · obtain rfl := Option.some.inj eq
      exact fun o => (List.mem_cons.mp (left o)).resolve_left h
    contradiction
  have unit (a b : Σ u, Trail G v u) (ha : a ∈ rs.filterMap (fun p => p.atLeft v))
      (hb : b ∈ rs.filterMap (fun p => p.atLeft v)) : Ready vs (connect ord a b) := by
    intro p hp
    unfold connect at hp
    split at hp <;> rename_i eq
    · contradiction
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨eq,other a ha,other b hb⟩
  have append {a b : List (Road G)} (ha : Ready vs a) (hb : Ready vs b) : Ready vs (a++b) :=
    fun p hp => (List.mem_append.mp hp).elim (ha p) (hb p)
  unfold options at sel
  split at sel <;> rename_i h
  · simpa only [List.mem_singleton.mp sel] using basic
  · obtain rfl := List.mem_singleton.mp sel
    exact append basic (unit _ _ (by rw [h]; simp) (by rw [h]; simp))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at sel
    rcases sel with rfl|rfl|rfl <;> apply append (append basic (unit _ _ ?_ ?_)) (unit _ _ ?_ ?_) <;>
      rw [h] <;> simp
  · contradiction

theorem current_degree (rs : List (Road G)) (v : Fin G.nV)
    (distinct : ∀ p ∈ rs, p.left ≠ p.right) :
    (rs.filterMap (fun p => p.atLeft v)).length = portCount v rs := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    have h := distinct p List.mem_cons_self
    have rest := ih (fun p hp => distinct p (.tail _ hp))
    by_cases l : p.left=v <;> by_cases w : p.right=v <;>
      simp [Road.atLeft,portCount,l,w,Nat.add_comm] at * <;> omega

theorem initial_ready (c : Fin G.nE → Nat) : Ready (List.finRange G.nV) (initial G c) := by
  intro p hp
  obtain ⟨e,_,eq⟩ := List.mem_filterMap.mp hp
  dsimp only at eq
  split at eq <;> rename_i h
  · contradiction
  obtain rfl := Option.some.inj eq
  exact ⟨(not_or.mp h).2,fun _ => List.mem_finRange _, fun _ => List.mem_finRange _⟩

theorem initial_parity (c : Fin G.nE → Nat) (unit : ∀ e, c e ≤ 1) (v : Fin G.nV) :
    ∃ k, portCount v (initial G c)+2*k = degree G c v := by
  let emit (e : Fin G.nE) : Option (Road G) :=
    if c e=0 ∨ (G.edge e).1=(G.edge e).2 then none else some ⟨_,_,.edge e (.inl rfl)⟩
  let cost (e : Fin G.nE) := (if (G.edge e).1=v then c e else 0) + (if (G.edge e).2=v then c e else 0)
  have sub (es : List (Fin G.nE)) : ∃ k, portCount v (es.filterMap emit)+2*k = (es.map cost).sum := by
    induction es with
    | nil => exact ⟨0,rfl⟩
    | cons e es ih =>
      obtain ⟨k,hk⟩ := ih
      by_cases z : c e=0
      · exact ⟨k,by simpa [cost,emit,z] using hk⟩
      have one : c e=1 := by have := unit e; omega
      by_cases loop : (G.edge e).1=(G.edge e).2
      · have none : emit e = none := by simp only [emit,loop,or_true,if_true]
        simp only [List.filterMap_cons,none,List.map_cons,List.sum_cons]
        by_cases atv : (G.edge e).2=v
        · exact ⟨k+1,by rw [show cost e=2 by simp [cost,loop,atv,one]]; omega⟩
        · exact ⟨k,by simpa only [show cost e=0 by simp [cost,loop,atv],Nat.zero_add] using hk⟩
      · let p : Road G := ⟨_,_,.edge e (.inl rfl)⟩
        have someP : emit e = some p := by simp [p,emit,z,loop]
        have contribution : tick p.left v + tick p.right v = cost e := by simp [p,tick,cost,one]
        simp only [List.filterMap_cons,someP,List.map_cons,List.sum_cons]
        exact ⟨k,by rw [portCount_cons,contribution]; omega⟩
  obtain ⟨k,h⟩ := sub (List.finRange G.nE)
  refine ⟨k,?_⟩
  apply h.trans
  change ((List.finRange G.nE).map cost).sum = ∑ e, cost e
  rw [← List.ofFn_eq_map,List.sum_ofFn]

end Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver
