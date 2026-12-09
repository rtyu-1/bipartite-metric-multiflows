import Multiflow.Center.AdjacentVertices.DoubleStarExclusion
import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalLaws
import Multiflow.Center.AdjacentVertices.DoubleStarPatternsCheck
import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalTwoLaws
import Multiflow.Center.TerminalArms.DoubleCliqueActiveNeighborInventory

variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
open DoubleStarWitness DoubleStarPatterns
variable {n m : ℕ} {s : Terminal n m}

/-- Read a physical star in cyclic order starting at its common edge. -/
private def turn (a : Fin 3 → Terminal n m) (i : Fin 3) (j : Fin 3) := a (i+j)

private theorem turn_pattern {a : Fin 3 → Terminal n m} (P : NaturalArmPattern s a) (i : Fin 3) :
    NaturalArmPattern s (turn a i) := by
  have back (k : Fin 3) : i + (k-i) = k :=
    (by decide +kernel : ∀ i k : Fin 3, i+(k-i)=k) i k
  cases P with
  | aaa c same labels => exact .aaa c same (fun j => labels (i+j))
  | aab c b k same other one two =>
    refine .aab c b (k-i) same other (by simpa [turn,back] using one) ?_
    intro j ne
    apply two (i+j)
    intro eq
    exact ne ((add_left_cancel (eq.trans (back k).symm)))
  | abb c b d k same otherB otherD ne hk hnext hlast =>
    refine .abb c b d (k-i) same otherB otherD ne ?_ ?_ ?_
    · simpa [turn,back] using hk
    · simpa only [turn,←add_assoc,back] using hnext
    · simpa only [turn,←add_assoc,back] using hlast

private theorem turn_ports (s : Terminal n m) (a : Fin 3 → Terminal n m) (i : Fin 3) (l : Bool) :
    (orderOne s (turn a i 0) (turn a i 1) (turn a i 2) l).map natural = armPattern s a i l := by
  cases l <;> simp [orderOne,turn,armPattern,DoubleStarWitness.first,DoubleStarWitness.second]

/-- Every nomination in the natural form differs from the star's arm. -/
private theorem distinct_arm {a : Fin 3 → Terminal n m} (P : NaturalArmPattern s a) (i : Fin 3) : s ≠ a i := by
  have hs : dist s s = 0 := by cases s <;> simp [dist]
  have cyclic (i k : Fin 3) : i=k ∨ i=k+1 ∨ i=k+2 :=
    (by decide +kernel : ∀ i k : Fin 3, i=k ∨ i=k+1 ∨ i=k+2) i k
  intro eq
  cases P with
  | aaa c same labels => rw [← labels i,←eq,hs] at same; contradiction
  | aab c b k same other one two =>
    by_cases h : i=k
    · subst k; rw [←one,←eq,hs] at other; contradiction
    · rw [←two i h,←eq,hs] at same; contradiction
  | abb c b d k same otherB otherD ne hk hnext hlast =>
    rcases cyclic i k with rfl | rfl | rfl
    · rw [←hk,←eq,hs] at same; contradiction
    · rw [←hnext,←eq,hs] at otherB; contradiction
    · rw [←hlast,←eq,hs] at otherD; contradiction


/-- Lemma C.6. In the split pairing any of the three internal ports
with the terminal arm, the repeated terminal label has the other color.
The stars and all three split witnesses are taken from the physical graph. -/
theorem NaturalArmWitnesses.opposite_at_internal_edge {B : CenterCase n m centerOrigin}
    {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m} {S : SingleArm D s}
    (W : NaturalArmWitnesses S) (hn : 3≤n) (hm : 3≤m) (i : Fin 3) :
    s.isLeft ≠ (W.root i).isLeft := by
  intro sameColor
  have active : dist s (W.root i)=2 := by
    have ne := distinct_arm W.pattern i
    generalize h : W.root i = a at *
    cases s <;> cases a <;> simp_all [dist,Sum.isLeft]
  have dual (H : Network n m) : PinnedDuality H := pinned_minmax H (by omega) (by omega)
  obtain ⟨E,_,edge,shape⟩ := S.receiver_cases (by omega) (by omega) dual i
  have shared : Shared D E (port i) (1,false) := Shared.of_injective S.injective rfl edge.symm
  rcases shape with ⟨t,T⟩ | ⟨x,y,hx,hy,_,ordinary⟩
  · obtain ⟨V⟩ := naturalArmWitnesses_nonempty T hn hm dual
    apply DoubleStar.exclude_one (by omega : 0<n) (by omega : 0<m)
      s (turn W.root i) (turn_pattern W.pattern i) (by simpa [turn] using active)
      t (turn V.root 1) (turn_pattern V.pattern 1)
    intro l h
    rw [List.map_append,turn_ports,turn_ports]
    exact ⟨_,DoubleStarExterior.oneOneLaws hn hm W V i 1 shared l h⟩
  · obtain ⟨xy,a,ax,ay,laws⟩ := DoubleStarExterior.oneTwoLaws hn hm W i x y hx hy ordinary shared
    have far (r t : Terminal n m) (d : dist r t=2) : r≠t ∧ r.isLeft=t.isLeft := by
      cases r <;> cases t <;> simp_all [dist]
    apply DoubleStar.exclude_two (by omega : 0<n) (by omega : 0<m)
      s (turn W.root i) (turn_pattern W.pattern i) (by simpa [turn] using active)
      x y a (far x y xy).1 (far a x ax).1.symm (far a y ay).1.symm
      (far x y xy).2 (far a x ax).2.symm
    intro l h
    rw [List.map_append,turn_ports]
    cases h
    · exact laws l false
    · exact laws l true

/-- Statement on a named edge of the graph: the unique physical port leading
across that edge carries a split witness whose repeated root is opposite in
color to the arm. -/
theorem NaturalArmWitnesses.adjacent_stars {B : CenterCase n m centerOrigin}
    {v w : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m} {S : SingleArm D s}
    (W : NaturalArmWitnesses S) (hn : 3≤n) (hm : 3≤m) (e : Fin B.G.nE)
    (adj : B.G.Joins e v w) (ordinary : ∀ t, w≠B.G.terminal t) :
    ∃ i : Fin 3, D.arm (port i)=e ∧ D.neighbor (port i)=w ∧ s.isLeft≠(W.root i).isLeft := by
  obtain ⟨a,ea⟩ := D.cover e (by rw [B.one]; decide) (by
    rcases adj with h|h <;> simp [h])
  have other : D.neighbor a=w := by
    have ha := D.joined a
    rw [ea] at ha
    rcases ha with h|h <;> rcases adj with k|k <;>
      obtain ⟨hl,hr⟩ := Prod.mk.inj (h.symm.trans k) <;> first | assumption | exact hl.trans hr | exact hr.trans hl
  have nt : a ≠ (0,false) := by
    rintro rfl
    exact ordinary s (other.symm.trans S.root)
  have atPort : ∀ z : FourPorts, z≠(0,false) → ∃ i : Fin 3, port i=z := by decide +kernel
  obtain ⟨i,rfl⟩ := atPort a nt
  exact ⟨i,ea,other,W.opposite_at_internal_edge hn hm i⟩

end Multiflow.DoubleClique
