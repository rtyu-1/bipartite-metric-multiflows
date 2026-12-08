import Multiflow.Existence.Reductions.DoubleCliqueNaturalReduction
import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-! Splitting disjoint pairs of live arms. Empty families allow the deletion of
an isolated ordinary vertex, and a single pair suppresses a degree-two vertex. -/
namespace Multiflow.DoubleClique.Island
open Sewing

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- The two arms in each row form one fork. Parallel spokes have distinct
edge identifiers. Positive loops at the vertex must be cleared first. -/
structure ForkRows (rows : ℕ) (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) where
  fallback : {x : Fin G.nV // x ≠ v}
  ordinary : ∀ t, v ≠ G.terminal t
  arm : (Fin rows × Bool) ↪ Fin G.nE
  neighbor : Fin rows × Bool → Fin G.nV
  live : ∀ i, c (arm i) = 1
  away : ∀ i, neighbor i ≠ v
  joined : ∀ i, G.Joins (arm i) v (neighbor i)
  cover : ∀ e, 0 < c e → ((G.edge e).1 = v ∨ (G.edge e).2 = v) → ∃ i, arm i = e

namespace ForkRows
variable {rows : ℕ} (D : ForkRows rows G c v)

abbrev Survivor (v : Fin G.nV) := {x : Fin G.nV // x ≠ v}

structure Leg (G : Network n m) (v : Fin G.nV) where
  src : Survivor v
  dst : Survivor v
  walk : Walk G src.val dst.val

def kept (e : Fin G.nE) := (G.edge e).1 ≠ v ∧ (G.edge e).2 ≠ v
instance (e : Fin G.nE) : Decidable (kept (v := v) e) := inferInstanceAs
  (Decidable ((G.edge e).1 ≠ v ∧ (G.edge e).2 ≠ v))

def oldLeg (e : Fin G.nE) : Leg G v :=
  if h : kept (v := v) e then
    ⟨⟨_,h.1⟩,⟨_,h.2⟩,.cons e (Or.inl rfl) (.nil _)⟩
  else
    ⟨D.fallback,D.fallback,.nil _⟩

def chord (i : Fin rows) : Leg G v :=
  ⟨⟨_,D.away (i,false)⟩,⟨_,D.away (i,true)⟩,
    .cons (D.arm (i,false)) (Or.symm (D.joined _))
      (.cons (D.arm (i,true)) (D.joined _) (.nil _))⟩

def leg (j : Fin (G.nE + rows)) : Leg G v := Fin.addCases D.oldLeg D.chord j

private def cost (s : Leg G v) (l : Fin G.nE → ℕ) := s.walk.price l

private theorem oldLeg_cost (e : Fin G.nE) (l : Fin G.nE → ℕ) :
    cost (D.oldLeg e) l = if kept (v := v) e then l e else 0 := by
  unfold oldLeg
  split <;> rename_i h <;> simp [h,cost,Walk.price]

noncomputable def network : Network n m where
  nV := Fintype.card (Survivor v)
  nE := G.nE + rows
  edge j := (Fintype.equivFin _ (D.leg j).src,Fintype.equivFin _ (D.leg j).dst)
  terminal t := Fintype.equivFin _ ⟨G.terminal t,(D.ordinary t).symm⟩
  terminal_injective _ _ he := G.terminal_injective
    (congrArg Subtype.val ((Fintype.equivFin _).injective he))

def capacity : Fin D.network.nE → ℕ := Fin.addCases
  (fun e => if kept (v := v) e then c e else 0) (fun _ => 1)

private def transport {a b a' b' : Fin G.nV} (p : Walk G a b) (ha : a = a') (hb : b = b') :
    Walk G a' b' := ha ▸ hb ▸ p

private theorem price_transport {a b a' b' : Fin G.nV} (p : Walk G a b) (ha : a = a')
    (hb : b = b') (l : Fin G.nE → ℕ) : (transport p ha hb).price l = p.price l := by
  subst a' b'
  rfl

noncomputable def expansion : WalkExpansion G D.network where
  vertex u := ((Fintype.equivFin (Survivor v)).symm u).val
  terminal t := by simp [network]
  edge j := transport (D.leg j).walk (by simp [network]) (by simp [network])

theorem fewer_vertices : D.network.nV < G.nV := by
  simpa [network] using (Fintype.card_subtype_lt (p := fun x : Fin G.nV => x ≠ v)
    (x := v) (by simp))

private theorem arm_discarded (i) : ¬ kept (v := v) (D.arm i) := by
  rcases D.joined i with h | h <;> simp [kept,h]

theorem capacity_account (f : Fin G.nE) :
    ∑ j, D.capacity j * D.expansion.traversals j f ≤ c f := by
  classical
  change (∑ j : Fin (G.nE + rows), D.capacity j * D.expansion.traversals j f) ≤ _
  rw [Fin.sum_univ_add]
  simp only [capacity, Fin.addCases_left, Fin.addCases_right, WalkExpansion.traversals,
    expansion, price_transport, leg, one_mul]
  let l (x : Fin G.nE) := if x = f then 1 else 0
  change (∑ e : Fin G.nE, (if kept (v := v) e then c e else 0) * cost (D.leg (e.castAdd rows)) l) +
    (∑ i : Fin rows, cost (D.leg (i.natAdd G.nE)) l) ≤ c f
  simp only [leg,Fin.addCases_left,Fin.addCases_right,oldLeg_cost]
  have old (e : Fin G.nE) : (if kept (v := v) e then c e else 0) *
      (if kept (v := v) e then l e else 0) =
      if e = f then (if kept (v := v) f then c f else 0) else 0 := by
    by_cases ef : e = f
    · subst e
      by_cases h : kept (v := v) f <;> simp [l,h]
    · by_cases h : kept (v := v) e <;> simp [l,h,ef]
  simp_rw [old]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,if_true,chord,cost,l,Walk.price,add_zero]
  by_cases witness : ∃ i, D.arm i = f
  · obtain ⟨⟨i,b⟩,rfl⟩ := witness
    simp only [D.arm_discarded,if_false,zero_add,D.live,EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq]
    cases b <;> simp [Finset.sum_ite_eq']
  · have none (i) : D.arm i ≠ f := fun eq => witness ⟨i,eq⟩
    simp [none]
    split <;> omega

/-- A full split that retains a tight feasible real objective also
retains any grid guarantee proved for the smaller graph. -/
theorem lift_grid {k : ℕ} (hk : 0 < k) (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (S : Stock D.network) (valid : Feasible D.network D.capacity S)
    (lossless : dualCost G c l ≤ value S) (child : GridOpt D.network D.capacity k) :
    GridOpt G c k := by
  obtain ⟨F,opt,grid⟩ := child
  exact D.expansion.gridOpt hk c D.capacity D.capacity_account F opt.1 grid l adm
    (lossless.trans (opt.2 S valid))

theorem sum_partition (q : Fin G.nE → ℕ) :
    (∑ e, if kept (v := v) e then c e * q e else 0) + (∑ i, q (D.arm i)) =
      ∑ e, c e * q e := by
  classical
  have removed : (∑ e, if kept (v := v) e then 0 else c e * q e) = ∑ i, q (D.arm i) := by
    calc
      _ = ∑ e : Fin G.nE, ∑ i, if D.arm i = e then q e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases hit : ∃ i, D.arm i = e
        · obtain ⟨i,rfl⟩ := hit
          simp [D.arm_discarded,D.live,EmbeddingLike.apply_eq_iff_eq]
        · have none (i) : D.arm i ≠ e := fun eq => hit ⟨i,eq⟩
          simp only [none,if_false,Finset.sum_const_zero]
          by_cases h : kept (v := v) e
          · simp [h]
          · have inc : (G.edge e).1 = v ∨ (G.edge e).2 = v := by
              by_contra! away
              exact h away
            have dead : c e = 0 := by
              by_contra! pos
              exact hit (D.cover e (by omega) inc)
            simp [dead]
      _ = _ := by rw [Finset.sum_comm]; simp
  rw [← removed,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : kept (v := v) e <;> simp [h]

private def ticks {α : Type} [DecidableEq α] (x : α) (p : α × α) : ℕ :=
  (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0)

private theorem degree_ticks (x : Fin G.nV) : degree G c x = ∑ e, c e * ticks x (G.edge e) := by
  simp [degree,ticks,Nat.mul_add,mul_ite]

theorem degree_preserved (u : Fin D.network.nV) :
    degree D.network D.capacity u = degree G c (D.expansion.vertex u) := by
  classical
  obtain ⟨x,rfl⟩ := (Fintype.equivFin (Survivor v)).surjective u
  simp only [expansion,Equiv.symm_apply_apply]
  rw [degree_ticks,degree_ticks]
  change (∑ j : Fin (G.nE + rows), D.capacity j * ticks _ (D.network.edge j)) = _
  rw [Fin.sum_univ_add,← D.sum_partition (fun e => ticks x.val (G.edge e))]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : kept (v := v) e <;>
      simp [network,capacity,leg,oldLeg,h,ticks,Subtype.ext_iff]
  · have spoke (i) : ticks x.val (G.edge (D.arm i)) = if D.neighbor i = x.val then 1 else 0 := by
      rcases D.joined i with h | h <;> simp [ticks,h,Ne.symm x.property]
    simp_rw [spoke]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,network,capacity,leg,Fin.addCases_right,
      one_mul,chord,ticks,Equiv.apply_eq_iff_eq,Subtype.ext_iff]
    ac_rfl

theorem unitFour (small : ∀ e, c e ≤ 1)
    (survives : ∀ x, x ≠ v → (∀ t, x ≠ G.terminal t) → degree G c x = 4) : UnitFour D.network D.capacity := by
  constructor
  · intro e
    refine Fin.addCases (fun j => ?_) (fun j => ?_) e
    · simp only [capacity,Fin.addCases_left]
      split
      · exact small j
      · omega
    · simp [capacity]
  · intro u hu
    rw [D.degree_preserved]
    apply survives _ ((Fintype.equivFin (Survivor v)).symm u).property
    intro t eq
    apply hu t
    apply (Fintype.equivFin (Survivor v)).symm.injective
    apply Subtype.ext
    exact eq.trans (D.expansion.terminal t).symm

theorem ordinaryMass_le : ordinaryMass D.network D.capacity ≤ ordinaryMass G c := by
  classical
  let q (e : Fin G.nE) : ℕ := if IsOrdinaryEdge G e then 1 else 0
  have total : ordinaryMass G c = ∑ e, c e * q e := by simp [ordinaryMass,q,mul_ite]
  rw [total, ← D.sum_partition q]
  unfold ordinaryMass
  change (∑ j : Fin (G.nE + rows), if IsOrdinaryEdge D.network j then D.capacity j else 0) ≤ _
  rw [Fin.sum_univ_add]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro e _
    by_cases h : kept (v := v) e <;>
      simp [capacity,network,leg,oldLeg,h,IsOrdinaryEdge,Subtype.ext_iff,q,mul_ite]
  · have spoke (i) : q (D.arm i) = if (∀ t, D.neighbor i ≠ G.terminal t) then 1 else 0 := by
      rcases D.joined i with h | h <;> simp [q,IsOrdinaryEdge,h,D.ordinary]
    simp_rw [spoke]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    rw [Fintype.sum_bool]
    simp only [IsOrdinaryEdge,network,capacity,leg,Fin.addCases_right,chord,
      ne_eq,Equiv.apply_eq_iff_eq,Subtype.mk.injEq]
    change (if (∀ t, D.neighbor (i,false) ≠ G.terminal t) ∧
      (∀ t, D.neighbor (i,true) ≠ G.terminal t) then 1 else 0) ≤
      (if (∀ t, D.neighbor (i,true) ≠ G.terminal t) then 1 else 0) +
      (if (∀ t, D.neighbor (i,false) ≠ G.terminal t) then 1 else 0)
    split_ifs <;> first | omega | (exfalso; tauto)

end ForkRows
end Multiflow.DoubleClique.Island

