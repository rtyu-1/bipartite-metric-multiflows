import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeaf
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTaggedPartners

/-! The three root-specific pins beyond an ordinary leaf are all optimal
for one and the same capacity vector with the bridge deleted. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
variable {n m : ℕ} (B : CenterCase n m centerOrigin)
variable {v : Fin B.G.nV} (D : FourFork B.G B.c v)

private def skipEdge (e : Fin B.G.nE) (j : Fin B.G.nE) : ℕ := if j=e then 0 else B.c j

private theorem price_skip (f : Pinned B.G) (e : Fin B.G.nE) :
    pinnedCost (skipEdge B e) f + lengthOf f.val e = pinnedCost B.c f := by
  unfold pinnedCost dualCost
  calc
    _ = (∑ j, lengthOf f.val j * (skipEdge B e j : ℝ)) +
        ∑ j, (if j=e then lengthOf f.val j else 0) := by simp
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=e <;> simp_all [skipEdge,B.one]

private theorem selected_pin (dual : ∀ H : Network n m, PinnedDuality H)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : CutParity.Ordinary B.G (D.neighbor (1,true))) :
    ∃ f : Pinned B.G, f.val v = .center ∧ f.val (D.neighbor (1,true)) = natural u ∧
      pinnedCost (skipEdge B (D.arm (1,true))) f = terminalCeiling B.G B.c := by
  obtain ⟨g,_,_,label,price,length⟩ := B.pendant_split D (dual _) s t u hs ht hu ord
  let f := D.asRows.replacement g .center
  refine ⟨f,D.asRows.replacement_at g .center,(D.asRows.replacement_off g _ _ (D.away _)).trans label,?_⟩
  have account := price_skip B f (D.arm (1,true))
  change pinnedCost B.c f = _ at price
  change lengthOf f.val _ = _ at length
  linarith

/-- A common saturated stock and three pins on its deleted-bridge
capacity. Each pin may specify any one of the three actual leaf roots. -/
theorem CenterCase.pendant_center_pins (dual : ∀ H : Network n m, PinnedDuality H)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : CutParity.Ordinary B.G (D.neighbor (1,true))) :
    ∃ F : Stock B.G, Feasible B.G (fun j => if j=D.arm (1,true) then 0 else B.c j) F ∧
      SaturatedPairing B.G B.c F ∧ ∀ z : Terminal n m, z=s ∨ z=t ∨ z=u →
        ∃ f : Pinned B.G, f.val v = .center ∧ f.val (D.neighbor (1,true)) = natural z ∧
          pinnedCost (fun j => if j=D.arm (1,true) then 0 else B.c j) f = value F := by
  obtain ⟨F,feas,sat,empty⟩ := B.pendant_empty D (dual B.G) s t u hs ht hu ord
  refine ⟨F,⟨feas.1,fun j => ?_⟩,sat,?_⟩
  · by_cases h : j=D.arm (1,true)
    · subst j
      simp [empty]
    · simpa [h] using feas.2 j
  intro z eq
  rw [(ceiling_iff_saturated feas).mpr sat]
  let σ (i : FourPorts) := Equiv.swap i (1,false)
  have rel (i : FourPorts) : (D.permuted (σ i)).neighbor = fun k => D.neighbor (σ i k) := rfl
  have forced (a b z : Terminal n m) (i : FourPorts) (keep : σ i (1,true) = (1,true))
      (h0 : D.neighbor (σ i (0,false)) = B.G.terminal a)
      (h1 : D.neighbor (σ i (0,true)) = B.G.terminal b)
      (h2 : D.neighbor (σ i (1,false)) = B.G.terminal z) :
      ∃ f : Pinned B.G, f.val v = .center ∧ f.val (D.neighbor (1,true)) = natural z ∧
        pinnedCost (skipEdge B (D.arm (1,true))) f = terminalCeiling B.G B.c := by
    let P := D.permuted (σ i)
    have o : CutParity.Ordinary B.G (P.neighbor (1,true)) := by simpa [P,rel,keep] using ord
    obtain ⟨f,hc,l,h⟩ := selected_pin B P dual a b z h0 h1 h2 o
    change f.val (D.neighbor (σ i (1,true))) = natural z at l
    change pinnedCost (skipEdge B (D.arm (σ i (1,true)))) f = _ at h
    exact ⟨f,hc,keep ▸ l,keep ▸ h⟩
  rcases eq with e|e|e
  · subst z
    apply forced u t s (0,false) (by decide)
    · exact hu
    · exact ht
    · exact hs
  · subst z
    apply forced s u t (0,true) (by decide)
    · exact hs
    · exact hu
    · exact ht
  · subst z
    exact selected_pin B D dual s t u hs ht hu ord

/-- A common saturated stock and three pins on its deleted-bridge
capacity. Each pin may specify any one of the three actual leaf roots. -/
theorem CenterCase.pendant_pins (dual : ∀ H : Network n m, PinnedDuality H)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : CutParity.Ordinary B.G (D.neighbor (1,true))) :
    ∃ F : Stock B.G, Feasible B.G (fun j => if j=D.arm (1,true) then 0 else B.c j) F ∧
      SaturatedPairing B.G B.c F ∧ ∀ z : Terminal n m, z=s ∨ z=t ∨ z=u →
        ∃ f : Pinned B.G, f.val (D.neighbor (1,true)) = natural z ∧
          pinnedCost (fun j => if j=D.arm (1,true) then 0 else B.c j) f = value F := by
  obtain ⟨F,valid,sat,pins⟩ := B.pendant_center_pins D dual s t u hs ht hu ord
  refine ⟨F,valid,sat,fun z hz => ?_⟩
  obtain ⟨f,_,lab,tight⟩ := pins z hz
  exact ⟨f,lab,tight⟩

end
end Multiflow.DoubleClique.Island
