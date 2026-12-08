import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafPins
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport

/-! At an ordinary leaf, every true arm of its ordinary neighbor has
the opposite color from the three true arms of the leaf. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private gate_on_tight_path from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTaggedPartners
variable {n m : ℕ}

private theorem distance_class (a b : Terminal n m) :
    dist a b = 2 ↔ a ≠ b ∧ terminalBlue a = terminalBlue b := by
  cases a <;> cases b <;> simp [dist,terminalBlue]

private theorem positive_distance (a b : Terminal n m) (apart : a ≠ b) : 0 < dist a b := by
  cases a <;> cases b <;> simp_all [dist]

private theorem at_end {a b z : Terminal n m}
    (color : terminalBlue a = terminalBlue z ∨ terminalBlue b = terminalBlue z)
    (between : siteDist (natural a) (natural z) + siteDist (natural z) (natural b) =
      siteDist (natural a) (natural b)) : z = a ∨ z = b := by
  by_contra! neither
  simp only [natural_distance] at between
  have small : dist a b ≤ 2 := by cases a <;> cases b <;> simp [dist] <;> split <;> decide
  have ap := positive_distance a z neither.1.symm
  have bp := positive_distance z b neither.2
  rcases color with l|r
  · have := (distance_class a z).2 ⟨neither.1.symm,l⟩
    omega
  · have := (distance_class z b).2 ⟨neither.2,r.symm⟩
    omega

/-- The arm at the ordinary neighbor is arbitrary and may lead to any
true root of the network. -/
theorem CenterCase.pendant_opposite (B : CenterCase n m centerOrigin)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : ∀ H : Network n m, PinnedDuality H)
    (s t u : Terminal n m) (hs : D.neighbor (0,false) = B.G.terminal s)
    (ht : D.neighbor (0,true) = B.G.terminal t)
    (hu : D.neighbor (1,false) = B.G.terminal u)
    (ord : CutParity.Ordinary B.G (D.neighbor (1,true))) (e : Fin B.G.nE) (y : Terminal n m)
    (arm : B.G.Joins e (D.neighbor (1,true)) (B.G.terminal y)) :
    terminalBlue y ≠ terminalBlue s := by
  classical
  intro color
  obtain ⟨F,cut,sat,pins⟩ := B.pendant_pins D dual s t u hs ht hu ord
  have valid : Feasible B.G B.c F := by
    refine ⟨cut.1,fun j => (cut.2 j).trans ?_⟩
    by_cases h : j=D.arm (1,true) <;> simp [h]
  have pair {i j : FourPorts} {l r : Terminal n m} (ne : i ≠ j)
      (a : D.neighbor i = B.G.terminal l) (b : D.neighbor j = B.G.terminal r) :
      l ≠ r ∧ terminalBlue l = terminalBlue r :=
    (distance_class l r).1 (B.distinct_same_color_arms dual D.ordinary (D.arm i) (D.arm j)
      (fun eq => ne (D.arm.injective eq)) l r (a ▸ D.joined i) (b ▸ D.joined j))
  have st := pair (i := (0,false)) (j := (0,true)) (by decide) hs ht
  have su := pair (i := (0,false)) (j := (1,false)) (by decide) hs hu
  have tu := pair (i := (0,true)) (j := (1,false)) (by decide) ht hu
  have empty : load F e = 0 := by
    unfold load
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    split
    next used =>
      by_contra nonzero
      have pos := lt_of_le_of_ne (cut.1 a ha) (fun eq => nonzero eq.symm)
      have ends := end_of_used_arm a.1 arm used
      have forced (z : Terminal n m) (hz : z=s ∨ z=t ∨ z=u) (col : terminalBlue s = terminalBlue z) :
          z=a.1.src ∨ z=a.1.dst := by
        obtain ⟨f,lab,eq⟩ := pins z hz
        have chain := gate_on_tight_path arm f cut eq.symm ha pos used
        rw [lab] at chain
        apply at_end _ chain
        rcases ends with h|h
        · exact Or.inl (h ▸ color.trans col)
        · exact Or.inr (h ▸ color.trans col)
      have h1 := forced s (Or.inl rfl) rfl
      have h2 := forced t (Or.inr (Or.inl rfl)) st.2
      have h3 := forced u (Or.inr (Or.inr rfl)) su.2
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;>
        first | exact st.1 (h1.trans h2.symm) | exact su.1 (h1.trans h3.symm) | exact tu.1 (h2.trans h3.symm)
    next => rfl
  let p := SaturatedCenter.pin B.G
  have top : value F = pinnedCost B.c p :=
    ((ceiling_iff_saturated valid).mpr sat).trans (SaturatedCenter.pin_minimum F valid sat).2.symm
  have cn : siteDist .center (natural y) = 2 := by cases y <;> rfl
  have nc := (siteDist_symm (natural y) .center).trans cn
  have pos : 0 < lengthOf p.val e := by
    rcases arm with h|h <;> simp [p,lengthOf,h,SaturatedCenter.pin_ordinary ord,
      (SaturatedCenter.pin B.G).property,cn,nc]
  have full := full_of_positive_price (pinned_admissible p.val p.property) valid top pos
  rw [empty,B.one] at full
  norm_num at full

end
end Multiflow.DoubleClique.Island
