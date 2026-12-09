import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalLayout
import Multiflow.Center.AdjacentVertices.DoubleStarWitness
import Multiflow.Center.AdjacentVertices.DoubleStarExteriorParity

/-! Split one of the physical stars in all three ways. Moving its exterior
incidences to the prescribed leaf labels charges each leaf edge once. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.DoubleStarExterior
open Island Island.ExteriorPrice DoubleStarWitness
open scoped Classical
variable {n m a d : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}
  {D : FourFork G c v} {E : FourFork G c w} {i j : FourPorts}

def pick (A R : FourPorts → Site n m) (k : Bool × FourPorts) := if k.1 then R k.2 else A k.2

private theorem sum_slots (P : SpokeOrder i j a d) (f : Bool × FourPorts → ℕ) :
    (∑ k, f (P.slots k)) = (∑ t, if t=i then 0 else f (false,t)) +
      ∑ t, if t=j then 0 else f (true,t) := by
  classical
  let S := Finset.univ.map P.slots
  have mem (g : Bool) (t : FourPorts) : (g,t) ∈ S ↔ t ≠ (if g then j else i) := by
    constructor
    · intro h
      obtain ⟨k,_,hk⟩ := Finset.mem_map.mp h
      simpa only [hk] using P.away k
    · intro h
      obtain ⟨k,e⟩ := P.cover g t h
      exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,e⟩
  have arr : (∑ k ∈ S, f k) = ∑ t, if t∈S then f t else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [←Finset.sum_map,arr,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [mem,Bool.false_eq_true,if_false,if_true,ite_not]
  omega

private theorem boundary_error (P : SpokeOrder i j a d) (sh : Shared D E i j)
    (di : Function.Injective D.neighbor) (ei : Function.Injective E.neighbor)
    (roots : Fin a → Terminal n m) (term : ∀ t, spokeVertex D E (P.slots (.inl t))=G.terminal (roots t))
    (f : Pinned G) (z : Site n m) (U : Fin d → Site n m) (A R : FourPorts → Site n m)
    (fixed : ∀ t, pick A R (P.slots (.inl t))=natural (roots t))
    (leaves : ∀ t, pick A R (P.slots (.inr t))=U t) :
    let L := ofForks P sh di ei roots term
    let g := L.fill f z z
    (∑ k, if k=i then 0 else siteDist (g.val (D.neighbor k)) (A k)) +
      (∑ k, if k=j then 0 else siteDist (g.val (E.neighbor k)) (R k)) =
      ∑ t, siteDist (f.val (L.portVertex t)) (U t) := by
  let L := ofForks P sh di ei roots term
  let g := L.fill f z z
  let err (k : Bool × FourPorts) := siteDist (g.val (spokeVertex D E k)) (pick A R k)
  have h := sum_slots P err
  change _ = ∑ t, siteDist (f.val (L.portVertex t)) (U t)
  change _ = _ + _ at h
  change (∑ t, if t=i then 0 else err (false,t)) + (∑ t, if t=j then 0 else err (true,t)) = _
  rw [←h,Fintype.sum_sum_type]
  have root (t) : err (P.slots (.inl t))=0 := by
    simp only [err,term,fixed,g.property,natural_self]
  have leaf (t) : err (P.slots (.inr t))=siteDist (f.val (L.portVertex t)) (U t) := by
    simp only [err,leaves]
    change siteDist ((L.fill f z z).val (L.portVertex t)) _ = _
    rw [Layout.fill_port]
  simp only [root,leaf,Finset.sum_const_zero,zero_add]

private theorem chord_bound (σ : Equiv.Perm FourPorts) (X A : FourPorts → Site n m) :
    chords σ X ≤ chords σ A + ∑ t, siteDist (X t) (A t) := by
  let err (t) := siteDist (X t) (A t)
  have row (k : Fin 2) : siteDist (X (σ (k,false))) (X (σ (k,true))) ≤
      siteDist (A (σ (k,false))) (A (σ (k,true))) + err (σ (k,false)) + err (σ (k,true)) := by
    have l := siteDist_triangle (X (σ (k,false))) (A (σ (k,false))) (X (σ (k,true)))
    have r := siteDist_triangle (A (σ (k,false))) (A (σ (k,true))) (X (σ (k,true)))
    rw [siteDist_symm (A (σ (k,true))) (X (σ (k,true)))] at r
    dsimp only [err]; omega
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => row k)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at all
  have eq := Equiv.sum_comp σ err
  rw [Fintype.sum_prod_type] at eq
  simp_rw [Fintype.sum_bool] at eq
  rw [Finset.sum_add_distrib] at eq
  change _ ≤ _ + ∑ t, err t
  unfold chords
  omega

private theorem far_bound (skip : FourPorts) (z : Site n m) (X R : FourPorts → Site n m) :
    (∑ k, if k=skip then 0 else siteDist z (X k)) ≤ (∑ k, if k=skip then 0 else siteDist z (R k)) +
      ∑ k, if k=skip then 0 else siteDist (X k) (R k) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases h : k=skip
  · simp [h]
  · simp only [if_neg h]
    simpa only [siteDist_symm (R k) (X k)] using siteDist_triangle z (R k) (X k)

private theorem price_split {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
    {D : FourFork B.G B.c v} {E : FourFork B.G B.c w}
    (sh : Shared D E i j) (dual : ∀ H : Network n m, PinnedDuality H)
    (σ : Equiv.Perm FourPorts) (g : Pinned B.G) :
    reference B.G B.c ≤ (baseCost B.c v w g : ℤ) +
      ↑(∑ t, if t=j then 0 else siteDist (g.val w) (g.val (E.neighbor t)) : ℕ) +
      ↑(chords σ (labels D g)) + 2 := by
  have lower := (sharp_split D dual σ).1 (profile D g)
  have upper := cost_le D g
  change -2 ≤ cost D (profile D g) + (chords σ (labels D g) : ℝ) at lower
  rw [DoubleStarWitness.exterior_eq sh g,outside_is_base D E] at upper
  have rad : ((∑ t, if t=j then 0 else siteDist (g.val w) (g.val (E.neighbor t)) : ℕ) : ℝ) =
      ∑ t, if t=j then 0 else (siteDist (g.val w) (g.val (E.neighbor t)) : ℝ) := by
    push_cast; rfl
  rw [←rad] at upper
  let C := ∑ t, degree B.G B.c (B.G.terminal t)
  have ref : terminalCeiling B.G B.c = (C : ℝ) := by simp [terminalCeiling,C]
  rw [ref] at upper
  unfold reference
  exact_mod_cast (show 2*(C:ℝ) ≤ (baseCost B.c v w g : ℝ) +
      ((∑ t, if t=j then 0 else siteDist (g.val w) (g.val (E.neighbor t)) : ℕ) : ℝ) +
      (chords σ (labels D g) : ℝ) + 2 by
    linarith only [lower,upper])

private theorem shift (W : ℤ) (outside seams oldFar far oldChord chord errFar errChord : ℕ)
    (paid : W ≤ (outside : ℤ) + oldFar + oldChord + 2)
    (hfar : oldFar ≤ far+errFar) (hch : oldChord ≤ chord+errChord) (balance : errChord+errFar=seams) :
    -(↑(6 + 3*(far+chord) : ℕ) : ℤ) ≤ 3*((↑(outside+seams : ℕ) : ℤ)-W) := by
  omega

private theorem unmask (p : FourPorts → ℕ) (i) (h : p i=0) :
    (∑ t, p t) = ∑ t, if t=i then 0 else p t := by
  apply Finset.sum_congr rfl
  intro k _; by_cases b : k=i <;> simp [b,h]

section
variable {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w}
  (P : SpokeOrder i j a d) (sh : Shared D E i j) (di : Function.Injective D.neighbor) (ei : Function.Injective E.neighbor)
  (roots : Fin a → Terminal n m) (term : ∀ t, spokeVertex D E (P.slots (.inl t))=B.G.terminal (roots t))
  (dual : ∀ H : Network n m, PinnedDuality H) (U : Fin d → Site n m) (z : Site n m)
  (σ : Equiv.Perm FourPorts) (A R : FourPorts → Site n m)

include dual

theorem split_lower_left (sharedLabel : A i=z)
    (fixed : ∀ t, pick A R (P.slots (.inl t))=natural (roots t))
    (leaves : ∀ t, pick A R (P.slots (.inr t))=U t) :
    let L := ofForks P sh di ei roots term;
    -(↑(6 + 3*((∑ t, if t=j then 0 else siteDist z (R t)) + chords σ A) : ℕ) : ℤ) ≤
      3*price B.c v w L.portVertex (reference B.G B.c) U := by
  let L := ofForks P sh di ei roots term
  let f := minimizingPin B.c v w L.portVertex U
  let g := L.fill f z z
  let X := labels D g
  let Y := labels E g
  have label : X i = z := by
    change g.val (D.neighbor i) = z
    rw [sh.across]
    exact L.fill_right f z z
  have bill := price_split sh dual σ g
  have gb : baseCost B.c v w g = baseCost B.c v w f := L.fill_base f z z
  have gz : g.val w = z := L.fill_right f z z
  rw [gb,gz] at bill
  change reference _ _ ≤ _ + ↑(∑ t, if t=j then 0 else siteDist z (Y t) : ℕ) + ↑(chords σ X) + 2 at bill
  have ec := chord_bound σ X A
  rw [unmask (fun t => siteDist (X t) (A t)) i (by dsimp only; rw [label,sharedLabel]; exact (siteDist_eq_zero ..).mpr rfl)] at ec
  exact shift _ _ _ _ _ _ _ _ _ bill (far_bound j z Y R) ec (boundary_error P sh di ei roots term f z U A R fixed leaves)

theorem split_lower_right (sharedLabel : R j=z)
    (fixed : ∀ t, pick A R (P.slots (.inl t))=natural (roots t))
    (leaves : ∀ t, pick A R (P.slots (.inr t))=U t) :
    let L := ofForks P sh di ei roots term;
    -(↑(6 + 3*((∑ t, if t=i then 0 else siteDist z (A t)) + chords σ R) : ℕ) : ℤ) ≤
      3*price B.c v w L.portVertex (reference B.G B.c) U := by
  let L := ofForks P sh di ei roots term
  let f := minimizingPin B.c v w L.portVertex U
  let g := L.fill f z z
  let X := labels D g
  let Y := labels E g
  have label : Y j = z := by
    change g.val (E.neighbor j) = z
    rw [sh.back]
    exact L.fill_left f z z
  have bill := price_split sh.symm dual σ g
  have symm : baseCost B.c w v g = baseCost B.c v w g := by
    unfold baseCost
    apply Finset.sum_congr rfl
    intro t _
    have z : exterior B.G w v t ↔ exterior B.G v w t := by unfold exterior; tauto
    simp only [z]
  have gb : baseCost B.c v w g = baseCost B.c v w f := L.fill_base f z z
  have gz : g.val v = z := L.fill_left f z z
  rw [symm,gb,gz] at bill
  change reference _ _ ≤ _ + ↑(∑ t, if t=i then 0 else siteDist z (X t) : ℕ) + ↑(chords σ Y) + 2 at bill
  have ec := chord_bound σ Y R
  rw [unmask (fun t => siteDist (Y t) (R t)) j (by dsimp only; rw [label,sharedLabel]; exact (siteDist_eq_zero ..).mpr rfl)] at ec
  exact shift _ _ _ _ _ _ _ _ _ bill (far_bound i z X A) ec
    ((Nat.add_comm ..).trans (boundary_error P sh di ei roots term f z U A R fixed leaves))

end
end Multiflow.DoubleClique.DoubleStarExterior
