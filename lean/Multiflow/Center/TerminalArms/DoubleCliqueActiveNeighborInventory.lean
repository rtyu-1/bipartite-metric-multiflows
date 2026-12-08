import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate
import Multiflow.Center.Configuration.DoubleCliqueCenterDegreeBounds
import Multiflow.Results.Fractionality.DoubleCliqueStructuralSpectrum

/-! Reindex the physical star at the other end of an ordinary port.
The shared edge has the same identifier in both stars. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm CutParity
open private two_sides_from_duality from Multiflow.Results.Fractionality.DoubleCliqueStructuralSpectrum
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
open private other from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

/-- Place two distinct old slots at the designated terminal and shared
positions. The underlying arm and neighbor maps are only permuted. -/
private def place (a b : FourPorts) : Equiv.Perm FourPorts :=
  let last := Equiv.swap ((1,false) : FourPorts) b
  (Equiv.swap ((0,false) : FourPorts) (last a)).trans last

private theorem placed : ∀ a b : FourPorts, a≠b →
    place a b (0,false)=a ∧ place a b (1,false)=b := by decide +kernel

/-- An ordinary endpoint of any physical fork arm has a receiving star
with the same edge in slot (1,false). Its one or two terminal arms are
placed first. -/
theorem _root_.Multiflow.DoubleClique.Island.FourFork.receiver_cases_at (D : FourFork B.G B.c v)
    (s : Terminal n m) (hn : 2≤n) (hm : 2≤m) (dual : ∀ H : Network n m, PinnedDuality H)
    (i : FourPorts) (ow : Ordinary B.G (D.neighbor i)) :
    ∃ E : FourFork B.G B.c (D.neighbor i),
      E.neighbor (1,false) = v ∧ E.arm (1,false) = D.arm i ∧
      ((∃ t, SingleArm E t) ∨ ∃ t u, E.neighbor (0,false)=B.G.terminal t ∧
        E.neighbor (0,true)=B.G.terminal u ∧ dist t u=2 ∧ Ordinary B.G (E.neighbor (1,true))) := by
  classical
  let w := D.neighbor i
  obtain ⟨H⟩ := B.at_vertex dual s w ow
  have join : B.G.Joins (D.arm i) w v := (D.joined i).symm
  obtain ⟨b,eb⟩ := H.cover _ (by rw [B.one]; decide) (incident join)
  have back : H.neighbor b=v := neighbor_unique (H.joined b) (eb ▸ join)
  obtain ⟨a,t,r⟩ := B.terminal_neighbor H dual
  have ab : a≠b := by intro eq; exact D.ordinary t (back.symm.trans (eq ▸ r))
  let P := H.permuted (place a b)
  obtain ⟨pa,pb⟩ := placed a b ab
  have root : P.neighbor (0,false)=B.G.terminal t := by
    change H.neighbor (place a b (0,false))=_; rwa [pa]
  have pivot : P.neighbor (1,false)=v := by
    change H.neighbor (place a b (1,false))=_; rwa [pb]
  have share : P.arm (1,false)=D.arm i := by
    change H.arm (place a b (1,false))=_; rwa [pb]
  have finish (E : FourFork B.G B.c w)
      (first : E.neighbor (0,false)=B.G.terminal t) (toV : E.neighbor (1,false)=v)
      (edge : E.arm (1,false)=D.arm i) (last : Ordinary B.G (E.neighbor (1,true))) :
      ∃ E : FourFork B.G B.c w, E.neighbor (1,false)=v ∧ E.arm (1,false)=D.arm i ∧
        ((∃ t, SingleArm E t) ∨ ∃ t u, E.neighbor (0,false)=B.G.terminal t ∧
          E.neighbor (0,true)=B.G.terminal u ∧ dist t u=2 ∧ Ordinary B.G (E.neighbor (1,true))) := by
    refine ⟨E,toV,edge,?_⟩
    by_cases second : Ordinary B.G (E.neighbor (0,true))
    · left; refine ⟨t,SingleArm.of_physical dual first ?_⟩
      have sharedOrd : Ordinary B.G (E.neighbor (1,false)) := toV ▸ D.ordinary
      have slots := (by decide +kernel : ∀ p : FourPorts, p ≠ (0,false) →
        p=(0,true) ∨ p=(1,false) ∨ p=(1,true))
      intro p hp
      rcases slots p hp with rfl|rfl|rfl <;> assumption
    · unfold Ordinary at second
      push_neg at second
      obtain ⟨u,second⟩ := second
      exact Or.inr ⟨t,u,first,second,B.terminal_arm_pair E first second,last⟩
  by_cases last : Ordinary B.G (P.neighbor (1,true))
  · exact finish P root pivot share last
  · obtain ⟨red,blue⟩ := two_sides_from_duality hn hm dual
    obtain ⟨x,y,xy,hx,hy⟩ := B.two_ordinary_neighbors P dual red blue
    have must (q : FourPorts) (oq : Ordinary B.G (P.neighbor q)) :
        q=(0,true) ∨ q=(1,false) := by
      have xs := (by decide +kernel : ∀ p : FourPorts, p=(0,false) ∨ p=(0,true) ∨ p=(1,false) ∨ p=(1,true)) q
      rcases xs with rfl|rfl|rfl|rfl
      · exact (oq t root).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (last oq).elim
    have alt : Ordinary B.G (P.neighbor (0,true)) := by
      rcases must x hx with rfl|xb
      · exact hx
      rcases must y hy with rfl|yb
      · exact hy
      · exact (xy (xb.trans yb.symm)).elim
    let σ := Equiv.swap ((0,true) : FourPorts) (1,true)
    exact finish (P.permuted σ) root pivot share alt

/-- Every ordinary neighbor of a single-arm star admits one of the two
physical receiver descriptions. Its shared edge occupies slot (1,false).
In the double-arm case both terminal names and the remaining ordinary
neighbor are specified. -/
theorem SingleArm.receiver_cases (S : SingleArm D s) (hn : 2≤n) (hm : 2≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (i : Fin 3) :
    ∃ E : FourFork B.G B.c (D.neighbor (port i)),
      E.neighbor (1,false) = v ∧ E.arm (1,false) = D.arm (port i) ∧
      ((∃ t, SingleArm E t) ∨ ∃ t u, E.neighbor (0,false)=B.G.terminal t ∧
        E.neighbor (0,true)=B.G.terminal u ∧ dist t u=2 ∧ Ordinary B.G (E.neighbor (1,true))) := by
  exact D.receiver_cases_at s hn hm dual (port i) (S.ordinary (port i) (other i))

end Multiflow.DoubleClique.Island.ExteriorPrice
