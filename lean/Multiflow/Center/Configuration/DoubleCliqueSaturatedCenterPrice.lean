import Multiflow.Existence.Reductions.DoubleCliqueSaturatedObstruction
import Batteries.Tactic.OpenPrivate

/-! The all-center potential certifies saturation. Removing direct terminal
edges from a saturable instance retains a real saturated stock, and any
residual grid saturation restores to a grid saturation of the original.
The ordinary degrees, ordinary capacity and number of vertices are unchanged. -/
namespace Multiflow.DoubleClique.Island.SaturatedCenter
noncomputable section
open scoped Classical
open private flag flag_sum from Multiflow.Existence.Splitting.DoubleCliqueNoSleeves
open private three_positive from Multiflow.Center.Configuration.DoubleCliqueCenterObstruction
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

def pin (G : Network n m) : Pinned G := by
  let f (v : Fin G.nV) : Site n m :=
    if h : ∃ t, v = G.terminal t then natural h.choose else .center
  refine ⟨f,fun t => ?_⟩
  have h : ∃ s, G.terminal t = G.terminal s := ⟨t,rfl⟩
  simp only [f,dif_pos h]
  exact congrArg natural (G.terminal_injective h.choose_spec).symm

theorem pin_ordinary {v : Fin G.nV} (ord : CutParity.Ordinary G v) : (pin G).val v = .center := by
  simp only [pin,dif_neg (show ¬ ∃ t, v = G.terminal t from fun ⟨s,h⟩ => ord s h)]

private def toll (e : Fin G.nE) : ℝ := flag (G := G) (G.edge e).1 + flag (G := G) (G.edge e).2

private theorem length_le_toll (e : Fin G.nE) : lengthOf (pin G).val e ≤ toll e := by
  let u := (G.edge e).1
  let v := (G.edge e).2
  change (siteDist ((pin G).val u) ((pin G).val v) : ℝ) / 2 ≤ flag u + flag v
  by_cases a : ∃ s, u = G.terminal s <;> by_cases b : ∃ t, v = G.terminal t
  · obtain ⟨s,hs⟩ := a
    obtain ⟨t,ht⟩ := b
    rw [hs,ht,(pin G).property,(pin G).property,natural_distance]
    have bd : dist s t ≤ 2 := by cases s <;> cases t <;> simp [dist] <;> split <;> decide
    have rb : (dist s t : ℝ) ≤ 2 := by exact_mod_cast bd
    simp [flag]
    linarith
  · obtain ⟨s,hs⟩ := a
    rw [hs,(pin G).property,pin_ordinary (fun t h => b ⟨t,h⟩)]
    cases s <;> simp [flag,b,natural,siteDist,leftPrice,rightPrice]
  · obtain ⟨t,ht⟩ := b
    rw [ht,(pin G).property,pin_ordinary (fun s h => a ⟨s,h⟩)]
    cases t <;> simp [flag,a,natural,siteDist,leftPrice,rightPrice]
  · rw [pin_ordinary (fun s h => a ⟨s,h⟩),pin_ordinary (fun t h => b ⟨t,h⟩)]
    simp [flag,a,b,siteDist]

private theorem toll_ceiling : (∑ e, toll e * (c e : ℝ)) = terminalCeiling G c := by
  unfold terminalCeiling degree
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have term (v : Fin G.nV) :
      (∑ t, if v = G.terminal t then (c e : ℝ) else 0) = (c e : ℝ) * flag (G := G) v := by
    rw [← flag_sum,Finset.mul_sum]
    simp [mul_ite]
  rw [Finset.sum_add_distrib,term,term,← mul_add,mul_comm]
  rfl

/-- This bound includes direct edges, whose lengths can be strictly less
than their two terminal incidences. -/
theorem cost_le_ceiling : pinnedCost c (pin G) ≤ terminalCeiling G c := by
  rw [← toll_ceiling]
  unfold pinnedCost dualCost
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (length_le_toll (G:=G) e) (Nat.cast_nonneg (c e))

/-- A saturating primal stock forces the canonical all-center pin to be
optimal even when the network contains direct physical terminal edges. -/
theorem pin_minimum (F : Stock G) (hf : Feasible G c F) (sat : SaturatedPairing G c F) :
    pin G ∈ minimizers G c ∧ pinnedCost c (pin G) = terminalCeiling G c := by
  have ful := (ceiling_iff_saturated hf).mpr sat
  have lower (g : Pinned G) : terminalCeiling G c ≤ pinnedCost c g :=
    ful.symm.le.trans (weakDuality (pinned_admissible g.val g.property) hf)
  exact ⟨(mem_minimizers c (pin G)).mpr (fun g => cost_le_ceiling.trans (lower g)),
    cost_le_ceiling.antisymm (lower _)⟩

theorem positive_direct_distance (F : Stock G) (hf : Feasible G c F) (sat : SaturatedPairing G c F)
    (e : Fin G.nE) (pos : 0 < c e) (s t : Terminal n m) (adj : G.Joins e (G.terminal s) (G.terminal t)) :
    dist s t = 2 := by
  have eq : (∑ j, lengthOf (pin G).val j * (c j : ℝ)) = ∑ j, toll j * (c j : ℝ) :=
    (pin_minimum F hf sat).2.trans toll_ceiling.symm
  have term := (Finset.sum_eq_sum_iff_of_le (fun j _ =>
    mul_le_mul_of_nonneg_right (length_le_toll j) (Nat.cast_nonneg (c j)))).mp eq e (Finset.mem_univ e)
  have hlen := (mul_right_cancel₀ (show (c e : ℝ) ≠ 0 from (Nat.cast_pos.mpr pos).ne')) term
  rcases adj with a|a
  · simp [lengthOf,toll,flag,a,(pin G).property,natural_distance] at hlen
    exact_mod_cast (show (dist s t : ℝ) = 2 by linarith)
  · rw [show dist s t = dist t s by cases s <;> cases t <;> simp [dist,eq_comm]]
    simp [lengthOf,toll,flag,a,(pin G).property,natural_distance] at hlen
    exact_mod_cast (show (dist t s : ℝ) = 2 by linarith)

/-- For positive direct capacities the integer one-edge path routes each
such edge between distinct terminals of the same color. -/
theorem positive_direct_pair (F : Stock G) (hf : Feasible G c F) (sat : SaturatedPairing G c F)
    (e : Fin G.nE) (pos : 0 < c e) (s t : Terminal n m) (adj : G.Joins e (G.terminal s) (G.terminal t)) :
    s ≠ t ∧ ∃ p : Route G, p.src = s ∧ p.dst = t ∧ p.steps = [(e,G.terminal t)] ∧ dist p.src p.dst = 2 := by
  have two := positive_direct_distance F hf sat e pos s t adj
  have ne : s ≠ t := by
    rintro rfl
    cases s <;> simp [dist] at two
  let p : Route G := ⟨s,t,ne,[(e,G.terminal t)],⟨adj,rfl⟩,by simp [G.terminal_injective.ne ne],by simp⟩
  exact ⟨ne,p,rfl,rfl,rfl,two⟩

theorem residual_saturated (dual : PinnedDuality G)
    (F : Stock G) (hf : Feasible G c F) (sat : SaturatedPairing G c F) :
    ∃ S : Stock G, Feasible G (NoSleeves.residual G c) S ∧ SaturatedPairing G (NoSleeves.residual G c) S := by
  let d := NoSleeves.residual G c
  have best : pin G ∈ minimizers G d := by
    rw [NoSleeves.residual_minimizers]
    exact (pin_minimum F hf sat).1
  obtain ⟨_,_,S,opt,_⟩ := all_minimizers_price d dual
  exact ⟨S,opt.1,(ceiling_iff_saturated opt.1).mp ((tight_at_minimizer d dual opt best).trans
    (NoSleeves.center_cost d (NoSleeves.residual_noDirect G c) (pin G) (fun _ => pin_ordinary)))⟩

theorem restore_residual_grid (dual : PinnedDuality G)
    (realStock : ∃ F, Feasible G c F ∧ SaturatedPairing G c F)
    (J : Stock G) (hj : Feasible G (NoSleeves.residual G c) J) (sat : SaturatedPairing G (NoSleeves.residual G c) J)
    (grid : OnGrid k J) : ∃ F, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid k F := by
  have best : Optimal G (NoSleeves.residual G c) J :=
    ⟨hj,fun S hs => (value_le_ceiling hs).trans_eq ((ceiling_iff_saturated hj).mpr sat).symm⟩
  exact saturatedGrid_of_gridOpt realStock (NoSleeves.residual_gridOpt G c dual ⟨J,best,grid⟩)

/-- Over all terminal supply vectors, deletion of direct capacities and
pruning their physical records preserves both coordinates of the minimum.
There is a minimum obstruction with no physical terminal-to-terminal edge. -/
theorem minimum_without_direct (C : CenterFailure n m) (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ (G : Network n m) (c : Fin G.nE → ℕ), UnitFour G c ∧ (∀ e, c e = 1) ∧
      (∀ e s t, ¬ G.Joins e (G.terminal s) (G.terminal t)) ∧
      (∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F) ∧
      (¬ ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid 2 F) ∧
      ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
        (ordinaryMass H d < ordinaryMass G c ∨ (ordinaryMass H d = ordinaryMass G c ∧ H.nV < G.nV)) →
        ∀ F : Stock H, Feasible H d F → SaturatedPairing H d F →
        ∃ J : Stock H, Feasible H d J ∧ SaturatedPairing H d J ∧ OnGrid 2 J := by
  obtain ⟨G,c,normal,realStock,noHalf,smaller⟩ := C.minimum_over_supplies
  let d := NoSleeves.residual G c
  let H := PrunedEdges.net G d
  let w := PrunedEdges.cap G d
  obtain ⟨F,valid,sat⟩ := realStock
  obtain ⟨J,hj,sj⟩ := residual_saturated (dual G) F valid sat
  have ceiling : terminalCeiling H w = terminalCeiling G d := by
    unfold terminalCeiling
    apply Finset.sum_congr rfl
    intro t _
    exact_mod_cast PrunedEdges.degree_eq G d (G.terminal t)
  have one (j : Fin H.nE) : w j = 1 := by
    let e := PrunedEdges.original G d j
    have pos : 0 < d e := PrunedEdges.original_pos G d j
    have le : d e ≤ 1 := by
      by_cases h : e ∈ NoSleeves.directEdges G <;> simp [d,NoSleeves.residual,h,normal.1]
    exact Nat.le_antisymm le pos
  have mass : ordinaryMass H w = ordinaryMass G c := (pruned_ordinaryMass G d).trans residual_ordinaryMass
  refine ⟨H,w,⟨fun j => (one j).le,fun v hv => (PrunedEdges.degree_eq G d v).trans
    ((NoSleeves.residual_degree G c hv).trans (normal.2 v hv))⟩,one,?_,?_,?_,?_⟩
  · intro e s t h
    exact (PrunedEdges.original_pos G d e).ne' (NoSleeves.residual_noDirect G c _ s t h)
  · obtain ⟨S,hs,val⟩ := PrunedEdges.lift_feasible G d J hj
    exact ⟨S,hs,(ceiling_iff_saturated hs).mp
      (val.trans (((ceiling_iff_saturated hj).mpr sj).trans ceiling.symm))⟩
  · rintro ⟨S,hs,ss,grid⟩
    have hf := PrunedEdges.project_feasible G d S hs
    apply noHalf
    apply restore_residual_grid (dual G) ⟨F,valid,sat⟩ (PrunedEdges.projectStock G d S) hf
    · exact (ceiling_iff_saturated hf).mp
        ((PrunedEdges.project_value G d S).trans (((ceiling_iff_saturated hs).mpr ss).trans ceiling))
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      exact grid p hp
  · intro A a normal lt
    exact smaller A a normal (by rwa [mass] at lt)

/-- The two small-side integral bounds restore strict balance at the new
terminal supply vector after deleting direct shipments. -/
theorem strict_minimum_without_direct (C : CenterFailure n m) (dual : ∀ H : Network n m, PinnedDuality H)
    (hn : 0 < n) (hm : 0 < m) (twoRed : EulerBound 2 m 1) (twoBlue : EulerBound 2 n 1) :
    ∃ (supply : Terminal n m → ℕ) (B : MinimalCenterFailure n m supply),
      (∀ e, B.c e = 1) ∧ (∀ e s t, ¬ B.G.Joins e (B.G.terminal s) (B.G.terminal t)) ∧
      pin B.G ∈ minimizers B.G B.c := by
  obtain ⟨G,c,normal,one,nd,realStock,bad,small⟩ := minimum_without_direct C dual
  have eu : InnerEuler G c := by
    intro v hv
    rw [normal.2 v hv]
    exact ⟨2,rfl⟩
  obtain ⟨F,valid,sat⟩ := realStock
  have impossible : ¬ ∃ J : Stock G, Feasible G c J ∧ SaturatedPairing G c J ∧ OnGrid 1 J := by
    rintro ⟨J,hj,hs,hg⟩
    apply bad
    refine ⟨J,hj,hs,?_⟩
    intro z hz
    obtain ⟨l,eq⟩ := hg z hz
    simp only [Nat.cast_one,one_mul] at eq
    exact ⟨2*l,by simp [eq]⟩
  let s (t : Terminal n m) := degree G c (G.terminal t)
  have red (i) : 2 * s (.inl i) < ∑ j, s (.inl j) := by
    apply lt_of_le_of_ne (saturated_red_degree_le valid sat i)
    intro eq
    exact impossible (Pooling.integral_saturation_of_dominant_red twoRed c eu i eq F valid sat)
  have blue (i) : 2 * s (.inr i) < ∑ j, s (.inr j) := by
    apply lt_of_le_of_ne (Pooling.saturated_blue_degree_le valid sat i)
    intro eq
    exact impossible (Pooling.integral_saturation_of_dominant_blue twoBlue c eu i eq F valid sat)
  let B : MinimalCenterFailure n m s := {
    G := G, c := c, euler := eu, realSaturation := ⟨F,valid,sat⟩, noHalfSaturation := bad,
    redStrict := red, blueStrict := blue, redCount := three_positive hn _ red,
    blueCount := three_positive hm _ blue, normal := normal, profile := fun _ => rfl,
    smaller := fun H d norm _ => small H d norm }
  exact ⟨s,B,one,nd,(pin_minimum F valid sat).1⟩

end
end Multiflow.DoubleClique.Island.SaturatedCenter

