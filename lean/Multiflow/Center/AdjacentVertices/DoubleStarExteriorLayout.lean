import Multiflow.Center.AdjacentVertices.DoubleStarExterior
import Multiflow.Optimization.Pricing.DoubleCliqueEdgePriceQuery

/-! The incidences removed at the two centers and the original bill. The
outer vertices themselves need not be distinct. -/
namespace Multiflow.DoubleClique.DoubleStarExterior

open Island Island.EdgePriceQuery
open scoped Classical
variable {n m a d : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}

structure Layout (G : Network n m) (c : Fin G.nE → ℕ) (v w : Fin G.nV) (a d : ℕ) where
  leftOrd : ∀ t, v ≠ G.terminal t
  rightOrd : ∀ t, w ≠ G.terminal t
  apart : v ≠ w
  armSide : Fin a → Bool
  armRoot : Fin a → Terminal n m
  portSide : Fin d → Bool
  portVertex : Fin d → Fin G.nV
  portAway : ∀ i, portVertex i ≠ v ∧ portVertex i ≠ w
  edge : (Unit ⊕ (Fin a ⊕ Fin d)) ↪ Fin G.nE
  unit : ∀ i, c (edge i) = 1
  common : G.Joins (edge (.inl ())) v w
  arm : ∀ i, G.Joins (edge (.inr (.inl i))) (if armSide i then w else v) (G.terminal (armRoot i))
  port : ∀ i, G.Joins (edge (.inr (.inr i))) (if portSide i then w else v) (portVertex i)
  cover : ∀ j, 0 < c j → ¬ exterior G v w j → ∃ i, edge i = j

namespace Layout
variable (L : Layout G c v w a d)

private theorem joined_length {H : Network n m} (f : Pinned H) {i u z} (h : H.Joins i u z) :
    edgeLength f i = siteDist (f.val u) (f.val z) := by
  rcases h with h|h
  · simp [edgeLength,h]
  · simp [edgeLength,h,siteDist_symm]

private theorem not_out {i u} (h : G.Joins i v u ∨ G.Joins i w u) : ¬ exterior G v w i := by
  rcases h with (h|h)|(h|h) <;> simp [exterior,h]

theorem not_exterior (i) : ¬ exterior G v w (L.edge i) := by
  rcases i with ⟨⟩|i|i
  · exact not_out (Or.inl L.common)
  · have e := L.arm i
    cases h : L.armSide i <;> simp only [h,Bool.false_eq_true,if_false,if_true] at e <;>
      first | exact not_out (Or.inl e) | exact not_out (Or.inr e)
  · have e := L.port i
    cases h : L.portSide i <;> simp only [h,Bool.false_eq_true,if_false,if_true] at e <;>
      first | exact not_out (Or.inl e) | exact not_out (Or.inr e)

theorem partition (f : Pinned G) :
    bill c f = baseCost c v w f + ∑ i, edgeLength f (L.edge i) := by
  classical
  let inc := Finset.univ.map L.edge
  have terms (e : Fin G.nE) : c e * edgeLength f e =
      (if exterior G v w e then c e * edgeLength f e else 0) +
      (if e ∈ inc then edgeLength f e else 0) := by
    by_cases h : e ∈ inc
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      simp [h,L.not_exterior,L.unit]
    · by_cases ext : exterior G v w e
      · simp [ext,h]
      · have zero : c e=0 := by
          by_contra hz
          obtain ⟨i,rfl⟩ := L.cover e (Nat.pos_of_ne_zero hz) ext
          exact h (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        simp [ext,zero,h]
  unfold bill
  rw [Finset.sum_congr rfl (fun e _ => terms e)]
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_map]
  rfl

def fill (f : Pinned G) (u z : Site n m) : Pinned G :=
  ⟨fun j => if j=v then u else if j=w then z else f.val j,
    fun t => by simp [(L.leftOrd t).symm,(L.rightOrd t).symm,f.property]⟩

@[simp] theorem fill_left (f : Pinned G) (u z : Site n m) : (L.fill f u z).val v = u := by simp [fill]
@[simp] theorem fill_right (f : Pinned G) (u z : Site n m) : (L.fill f u z).val w = z := by simp [fill,L.apart.symm]
@[simp] theorem fill_port (f : Pinned G) (u z : Site n m) (i : Fin d) :
    (L.fill f u z).val (L.portVertex i) = f.val (L.portVertex i) := by
  simp [fill,(L.portAway i).1,(L.portAway i).2]

private theorem fill_side (f : Pinned G) (u z : Site n m) (b : Bool) :
    (L.fill f u z).val (if b then w else v) = (if b then z else u) := by cases b <;> simp

@[simp] theorem fill_base (f : Pinned G) (u z : Site n m) :
    baseCost c v w (L.fill f u z) = baseCost c v w f := by
  unfold baseCost
  apply Finset.sum_congr rfl
  intro i _
  split
  next h =>
    obtain ⟨a,b,d,e⟩ := h
    simp [fill,a,b,d,e]
  next => rfl

def localBill (u z : Site n m) (U : Fin d → Site n m) : ℕ :=
  siteDist u z + (∑ i, siteDist (if L.armSide i then z else u) (natural (L.armRoot i))) +
    ∑ i, siteDist (if L.portSide i then z else u) (U i)

theorem fill_bill (f : Pinned G) (u z : Site n m) :
    bill c (L.fill f u z) = baseCost c v w f + L.localBill u z (fun i => f.val (L.portVertex i)) := by
  rw [L.partition,fill_base,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_sum_type]
  simp only [joined_length _ L.common,joined_length _ (L.arm _),joined_length _ (L.port _),fill_left,fill_right,
    fill_side,fill_port,(L.fill f u z).property]
  simp only [localBill, Nat.add_assoc]


end Layout
end Multiflow.DoubleClique.DoubleStarExterior
