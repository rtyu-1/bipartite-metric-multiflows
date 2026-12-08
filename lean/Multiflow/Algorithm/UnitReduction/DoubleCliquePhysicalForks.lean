import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkQueries

/-! Enumerate four incident edge records in their physical order at each
ordinary vertex and test its three pairings. Zero records can remain in the
input; the loopless hypothesis is needed only on live edges. -/
namespace Multiflow.DoubleClique.Island.PhysicalForks
open EdgePriceQuery ForkValueScan

variable {n m : ℕ}

abbrev Loopless (G : Network n m) (c : Fin G.nE → ℕ) :=
  ∀ v e, 0 < c e → G.edge e ≠ (v,v)

private def incident (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) : List (Fin G.nE) :=
  (List.finRange G.nE).filter fun e => decide (0 < c e ∧ ((G.edge e).1 = v ∨ (G.edge e).2 = v))

private theorem mem_incident (G : Network n m) (c : Fin G.nE → ℕ) (v e) :
    e ∈ incident G c v ↔ 0 < c e ∧ ((G.edge e).1 = v ∨ (G.edge e).2 = v) := by
  simp [incident]

private theorem distinct (G : Network n m) (c : Fin G.nE → ℕ) (v) :
    (incident G c v).Nodup := List.Nodup.filter _ (List.nodup_finRange _)

private theorem four (G : Network n m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (loopless : Loopless G c) (v) (ordinary : ∀ t, v ≠ G.terminal t) :
    (incident G c v).length = 4 := by
  let T := (incident G c v).toFinset
  have mem e : e ∈ T ↔ 0 < c e ∧ ((G.edge e).1 = v ∨ (G.edge e).2 = v) := by simp [T, mem_incident]
  have deg : degree G c v = T.card := by
    unfold degree
    calc
      _ = ∑ e : Fin G.nE, if e ∈ T then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : 0 < c e
        · have unit : c e = 1 := by have := normal.1 e; omega
          have no : ¬ ((G.edge e).1 = v ∧ (G.edge e).2 = v) :=
            fun both => loopless v e h (Prod.ext both.1 both.2)
          by_cases l : (G.edge e).1 = v <;> by_cases r : (G.edge e).2 = v <;>
            simp_all only [mem,if_pos,if_neg,and_self,or_self,true_or,or_true,false_or,
              or_false,true_and,false_and,not_true_eq_false,not_false_eq_true]
        · simp [mem,h,show c e = 0 by omega]
      _ = _ := by simp
  rw [← List.toFinset_card_of_nodup (distinct G c v)]
  exact deg.symm.trans (normal.2 v ordinary)

private def portIndex (p : FourPorts) : Fin 4 :=
  ⟨2*p.1.val + (if p.2 then 1 else 0), by split <;> have := p.1.isLt <;> omega⟩

private theorem portIndex_bijective : Function.Bijective portIndex := by decide +kernel

/-- One computable FourFork per ordinary vertex, with arms read in strictly
increasing edge-ID order. Parallel edges give distinct entries. -/
def atVertex (G : Network n m) (c : Fin G.nE → ℕ) (normal : UnitFour G c)
    (loopless : Loopless G c) (v : Fin G.nV) (ordinary : ∀ t, v ≠ G.terminal t) :
    FourFork G c v := by
  let L := incident G c v
  have size := four G c normal loopless v ordinary
  let index (p : FourPorts) : Fin L.length := Fin.cast size.symm (portIndex p)
  let arm (p : FourPorts) := L.get (index p)
  have mem (p) := (mem_incident G c v (arm p)).mp (List.get_mem L (index p))
  let next (p) := if (G.edge (arm p)).1 = v then (G.edge (arm p)).2 else (G.edge (arm p)).1
  refine ⟨ordinary, ⟨arm, ?_⟩, next, ?_, ?_, ?_, ?_⟩
  · intro p q eq
    have h := (distinct G c v).get_inj_iff.mp eq
    exact portIndex_bijective.1 (Fin.ext (congrArg (fun j : Fin L.length => j.val) h))
  · intro p
    have := normal.1 (arm p)
    have := (mem p).1
    change c (arm p) = 1
    omega
  · intro p eq
    change next p = v at eq
    have no := loopless v (arm p) (mem p).1
    by_cases l : (G.edge (arm p)).1 = v
    · exact no (Prod.ext l (by simpa [next,l] using eq))
    · exact l ((if_neg l).symm.trans eq)
  · intro p
    change G.Joins (arm p) v (next p)
    by_cases l : (G.edge (arm p)).1 = v
    · exact Or.inl (Prod.ext l (by simp [next,l]))
    · exact Or.inr (Prod.ext (by simp [next,l]) ((mem p).2.resolve_left l))
  · intro e h live
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp ((mem_incident G c v e).mpr ⟨h,live⟩)
    obtain ⟨p,hp⟩ := portIndex_bijective.2 (Fin.cast size j)
    refine ⟨p,?_⟩
    change L.get (index p) = e
    have same : index p = j := Fin.ext (congrArg (fun z : Fin 4 => z.val) hp)
    simpa [same] using eq

variable (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ)
variable (G : Network n m) (c : Fin G.nE → ℕ) (normal : UnitFour G c) (loopless : Loopless G c)

private def at? (base : ℕ) (v : Fin G.nV) : Option (Fin G.nV × Fin 3) :=
  if h : ∀ t, v ≠ G.terminal t then
    (queryScan W base (atVertex G c normal loopless v h)).map (fun i => (v,i))
  else none

/-- Read the base once and scan the physical vertices in their existing order. -/
def scan : Option (Fin G.nV × Fin 3) :=
  let base := W G c
  (List.finRange G.nV).findSome? (at? W G c normal loopless base)

theorem scan_none : scan W G c normal loopless = none ↔
    ∀ v (ordinary : ∀ t, v ≠ G.terminal t),
      queryScan W (W G c) (atVertex G c normal loopless v ordinary) = none := by
  rw [scan,List.findSome?_eq_none_iff]
  constructor
  · intro h v ord
    simpa [at?,ord] using h v (List.mem_finRange v)
  · intro h v _
    by_cases ord : ∀ t, v ≠ G.terminal t
    · simp [at?,ord,h v ord]
    · rw [at?,dif_neg ord]

theorem scan_some {v i} (hit : scan W G c normal loopless = some (v,i)) :
    ∃ ordinary : ∀ t, v ≠ G.terminal t,
      queryScan W (W G c) (atVertex G c normal loopless v ordinary) = some i := by
  obtain ⟨_,x,_,_,localHit,_⟩ := List.findSome?_eq_some_iff.mp hit
  unfold at? at localHit
  split at localHit <;> rename_i ord
  · obtain ⟨j,found,eq⟩ := Option.map_eq_some_iff.mp localHit
    obtain rfl := congrArg Prod.fst eq
    obtain rfl := congrArg Prod.snd eq
    exact ⟨ord,found⟩
  · contradiction

end Multiflow.DoubleClique.Island.PhysicalForks
