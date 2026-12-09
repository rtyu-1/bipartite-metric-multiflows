import Multiflow.Center.Matchings.DoubleCliqueSaturatedCenterShaving

/-! A whole ordinary bridge can be left unused in a real saturated
stock of a unique-center minimum. True terminals may occur on either
side of the cut; only ordinary edges constrain the partition. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
open CutParity (Ordinary)
noncomputable section
open scoped Classical
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

private def shorePin (side : Fin B.G.nV → Bool) (color : Bool) (f : Pinned B.G) : Pinned B.G :=
  ⟨fun v => if side v = color then f.val v else (SaturatedCenter.pin B.G).val v,
    fun t => by simp [f.property,(SaturatedCenter.pin B.G).property]⟩

private def shorePinOn (G : Network n m) (side : Fin G.nV → Bool) (color : Bool)
    (f : Pinned G) : Pinned G :=
  ⟨fun v => if side v = color then f.val v else (SaturatedCenter.pin G).val v,
    fun t => by simp [f.property,(SaturatedCenter.pin G).property]⟩

private theorem glue_labels (f g p q : Site n m) (l r : Bool) (w : ℝ)
    (allow : l = r ∨ f = p ∨ g = q) :
    ((siteDist (if l = false then f else p) (if r = false then g else q) : ℝ)/2)*w +
      ((siteDist (if l = true then f else p) (if r = true then g else q) : ℝ)/2)*w =
      ((siteDist f g : ℝ)/2)*w + ((siteDist p q : ℝ)/2)*w := by
  cases l <;> cases r <;> simp_all [add_comm] <;> rcases allow with h|h <;> simp_all [add_comm]

/-- For actual inner-Eulerian input, uniqueness of the center makes every
other pin at least one full objective unit dearer. -/
theorem center_price_gap_of_unique {G : Network n m} (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (single : minimizers G c = {SaturatedCenter.pin G})
    (f : Pinned G) (ne : f ≠ SaturatedCenter.pin G) :
    pinnedCost c (SaturatedCenter.pin G) + 1 ≤ pinnedCost c f := by
  have mem : SaturatedCenter.pin G ∈ minimizers G c := by rw [single]; simp
  have least := (mem_minimizers c _).mp mem
  have lt : pinnedCost c (SaturatedCenter.pin G) < pinnedCost c f := by
    apply lt_of_le_of_ne (least f)
    intro same
    have best := (mem_minimizers c f).mpr (fun g => same ▸ least g)
    rw [single, Finset.mem_singleton] at best
    exact ne best
  obtain ⟨a,ha⟩ := pinnedCost_integer_of_euler c even (SaturatedCenter.pin G)
  obtain ⟨b,hb⟩ := pinnedCost_integer_of_euler c even f
  rw [ha,hb] at lt ⊢
  have less : a < b := by exact_mod_cast lt
  exact_mod_cast Nat.succ_le_of_lt less

/-- Exact cost of restoring one physical unit edge to the capacity vector. -/
theorem pinnedCost_restore_unit {G : Network n m} (c : Fin G.nE → ℕ) (e : Fin G.nE)
    (unit : c e = 1) (f : Pinned G) :
    pinnedCost (fun j => if j = e then 0 else c j) f + lengthOf f.val e = pinnedCost c f := by
  let cap (j : Fin G.nE) := if j = e then 0 else c j
  change pinnedCost cap f + lengthOf f.val e = pinnedCost c f
  unfold pinnedCost dualCost
  calc
    _ = (∑ j, lengthOf f.val j * (cap j : ℝ)) +
      ∑ j, (if j = e then lengthOf f.val j else 0) := by simp
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = e <;> simp_all [cap,unit]

/-- Deleting a unit ordinary bridge preserves the real center optimum on a
physical network with a unique center. No obstruction or minimality is assumed. -/
theorem erased_price_of_unique {G : Network n m} (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (nd : NoSleeves.NoDirect c) (single : minimizers G c = {SaturatedCenter.pin G})
    (e : Fin G.nE) (unit : c e = 1) (ord : IsOrdinaryEdge G e) (side : Fin G.nV → Bool)
    (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2) :
    ∀ f : Pinned G, terminalCeiling G c ≤ pinnedCost (fun j => if j = e then 0 else c j) f := by
  classical
  let cap (j : Fin G.nE) : ℕ := if j = e then 0 else c j
  let p := SaturatedCenter.pin G
  let Q := terminalCeiling G c
  have top : pinnedCost c p = Q := NoSleeves.center_cost c nd p (fun _ => SaturatedCenter.pin_ordinary)
  have del (f : Pinned G) : pinnedCost cap f + lengthOf f.val e = pinnedCost c f :=
    pinnedCost_restore_unit c e unit f
  have cp (u : Fin G.nV) (hu : Ordinary G u) : p.val u = .center := SaturatedCenter.pin_ordinary hu
  have fixed : pinnedCost cap p = Q := by
    have eq : lengthOf p.val e = 0 := by simp [lengthOf,cp _ ord.1,cp _ ord.2,siteDist]
    simpa [eq,top] using del p
  have near (q : Site n m) : siteDist q .center ≤ 2 := by
    rw [siteDist_symm]
    cases q <;> simp [siteDist]
  have oneSide (f : Pinned G) (b : Bool) : Q ≤ pinnedCost cap (shorePinOn G side b f) := by
    let g := shorePinOn G side b f
    by_cases same : g = p
    · change Q ≤ pinnedCost cap g
      rw [same,fixed]
    have price : lengthOf g.val e ≤ 1 := by
      suffices h : siteDist (g.val (G.edge e).1) (g.val (G.edge e).2) ≤ 2 by
        unfold lengthOf
        have hh : (siteDist (g.val (G.edge e).1) (g.val (G.edge e).2) : ℝ) ≤ 2 := by exact_mod_cast h
        linarith
      change siteDist (if side (G.edge e).1 = b then _ else p.val _) (if side (G.edge e).2 = b then _ else p.val _) ≤ 2
      rw [cp _ ord.1,cp _ ord.2]
      cases h : side (G.edge e).1 <;> cases k : side (G.edge e).2 <;> cases b <;>
        simp_all [siteDist_symm Site.center]
    have gap := center_price_gap_of_unique c even single g same
    change pinnedCost c p + 1 ≤ pinnedCost c g at gap
    rw [top] at gap
    change Q ≤ pinnedCost cap g
    linarith [del g]
  have price (f : Pinned G) : Q ≤ pinnedCost cap f := by
    let g := fun b => shorePinOn G side b f
    have term (u : Fin G.nV) (nonord : ¬ Ordinary G u) : f.val u = p.val u := by
      change ¬ ∀ t, u ≠ G.terminal t at nonord
      push_neg at nonord
      obtain ⟨t,rfl⟩ := nonord
      exact (f.property t).trans (p.property t).symm
    have additive : pinnedCost cap (g false) + pinnedCost cap (g true) =
        pinnedCost cap f + pinnedCost cap p := by
      unfold pinnedCost dualCost
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hit : j = e
      · simp [cap,hit]
      have allow : side (G.edge j).1 = side (G.edge j).2 ∨
          f.val (G.edge j).1 = p.val (G.edge j).1 ∨
          f.val (G.edge j).2 = p.val (G.edge j).2 := by
        by_cases fo : Ordinary G (G.edge j).1
        · by_cases so : Ordinary G (G.edge j).2
          · exact Or.inl (closed j hit ⟨fo,so⟩)
          · exact Or.inr (Or.inr (term _ so))
        · exact Or.inr (Or.inl (term _ fo))
      exact glue_labels _ _ _ _ _ _ _ allow
    have l := oneSide f false
    have r := oneSide f true
    change Q ≤ pinnedCost cap (g false) at l
    change Q ≤ pinnedCost cap (g true) at r
    linarith
  exact price

/-- An optimal saturated stock on the original graph using no capacity of
the bridge. This is the real-flow entrance to the odd-gate repair. -/
theorem empty_bridge_of_unique {G : Network n m} (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (nd : NoSleeves.NoDirect c) (single : minimizers G c = {SaturatedCenter.pin G})
    (dual : PinnedDuality G) (e : Fin G.nE) (unit : c e = 1) (ord : IsOrdinaryEdge G e)
    (side : Fin G.nV → Bool) (across : side (G.edge e).1 ≠ side (G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j → side (G.edge j).1 = side (G.edge j).2) :
    ∃ F : Stock G, Optimal G c F ∧ SaturatedPairing G c F ∧ load F e = 0 := by
  let cap (j : Fin G.nE) : ℕ := if j = e then 0 else c j
  have price := erased_price_of_unique c even nd single e unit ord side across closed
  obtain ⟨F,f,nn,caps,tight⟩ := dual (fun j => (cap j : ℝ)) (fun j => Nat.cast_nonneg _)
  have valid : Feasible G c F := ⟨nn,fun j => (caps j).trans (by dsimp [cap]; split <;> simp)⟩
  change value F = pinnedCost cap f at tight
  have sat := (ceiling_iff_saturated valid).mp ((value_le_ceiling valid).antisymm ((price f).trans_eq tight.symm))
  have optimum : Optimal G c F := ⟨valid,fun H h => (value_le_ceiling h).trans_eq ((ceiling_iff_saturated valid).mpr sat).symm⟩
  refine ⟨F,optimum,sat,le_antisymm (by simpa [cap] using caps e) ?_⟩
  unfold load
  apply List.sum_nonneg
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  split <;> first | exact nn a ha | rfl

/-- Any vertex bipartition separating the physical ends of e and having
no other crossing ordinary edge certifies exact zero load on e. -/
theorem CenterCase.empty_bridge (dual : PinnedDuality B.G) (e : Fin B.G.nE)
    (ord : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j → side (B.G.edge j).1 = side (B.G.edge j).2) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ load F e = 0 := by
  have even : InnerEuler B.G B.c := by
    intro x hx
    rw [B.normal.2 x hx]
    exact ⟨2,rfl⟩
  obtain ⟨F,opt,sat,empty⟩ := empty_bridge_of_unique B.c even B.noDirect B.uniquePin dual e
    (B.one e) ord side across closed
  exact ⟨F,opt.1,sat,empty⟩

end
end Multiflow.DoubleClique.Island
