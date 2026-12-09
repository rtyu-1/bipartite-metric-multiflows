import Multiflow.Center.Matchings.DoubleCliqueSaturatedCenterShaving
import Multiflow.Existence.Splitting.DoubleCliqueSaturatedForks
import Multiflow.Existence.Splitting.DoubleCliqueLoopReduction

/-! The unsplit dual price of an actual four-port blocker at every possible
replacement site, with all surviving edge contributions kept exactly. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island

noncomputable section
open scoped Classical
open private costTwice twice_eq extend label from Multiflow.Existence.Splitting.DoubleCliqueLoopReduction
variable {n m r : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

namespace ForkRows
variable (D : ForkRows r G c v)

def replacement (g : Pinned D.network) (a : Site n m) : Pinned G := extend D g a
def portLabel (g : Pinned D.network) (i : Fin r × Bool) : Site n m := label D g i
def starCharge (g : Pinned D.network) (a : Site n m) : ℕ :=
  ∑ i, siteDist a (D.portLabel g i)
def chordCharge (g : Pinned D.network) : ℕ :=
  ∑ i, siteDist (D.portLabel g (i,false)) (D.portLabel g (i,true))

theorem replacement_at (g : Pinned D.network) (a : Site n m) :
    (D.replacement g a).val v = a := by simp [replacement,extend]

theorem replacement_off (g : Pinned D.network) (a : Site n m) (x : Fin G.nV) (hx : x ≠ v) :
    (D.replacement g a).val x = g.val (Fintype.equivFin (Survivor v) ⟨x,hx⟩) := by
  simp [replacement,extend,hx]

theorem price_replacement (g : Pinned D.network) (a : Site n m) :
    2 * pinnedCost c (D.replacement g a) + (D.chordCharge g : ℝ) =
      2 * pinnedCost D.capacity g + (D.starCharge g a : ℝ) := by
  let f := D.replacement g a
  let q (e : Fin G.nE) := siteDist (f.val (G.edge e).1) (f.val (G.edge e).2)
  have original : costTwice G c f =
      (∑ e : Fin G.nE, if kept (v := v) e then c e * q e else 0) + D.starCharge g a := by
    change (∑ e, c e * q e) = _
    rw [← D.sum_partition q]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rcases D.joined i with h|h
    · simp [q,f,replacement,extend,h,D.away,portLabel,label]
    · simpa [q,f,replacement,extend,h,D.away,portLabel,label] using siteDist_symm (D.portLabel g i) a
  have child : costTwice D.network D.capacity g =
      (∑ e : Fin G.nE, if kept (v := v) e then c e * q e else 0) + D.chordCharge g := by
    unfold costTwice
    change (∑ j : Fin (G.nE+r), _) = _
    rw [Fin.sum_univ_add]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl
      intro e _
      by_cases h : kept (v := v) e
      · simp [q,f,replacement,extend,network,capacity,leg,oldLeg,h,h.1,h.2]
      · simp [capacity,h]
    · simp [chordCharge,network,capacity,leg,chord,portLabel,label]
  have account : costTwice G c f + D.chordCharge g =
      costTwice D.network D.capacity g + D.starCharge g a := by omega
  have cast := congrArg (fun x : ℕ => (x : ℝ)) account
  simpa only [Nat.cast_add,twice_eq,f] using cast
end ForkRows

open ForkRows

private theorem split_value_lt_ceiling (B : CenterCase n m centerOrigin)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (S : Stock D.network)
    (feas : Feasible D.network D.capacity S) : value S < terminalCeiling B.G B.c := by
  cases centerOrigin with
  | scanned => exact B.rejected v D S feas
  | minimal =>
    obtain ⟨J,hj,sj⟩ := B.saturated
    obtain ⟨_,ceiling⟩ := SaturatedCenter.pin_minimum J hj sj
    by_contra! ge
    apply B.bad
    apply D.lift_grid (by decide : 0 < 2) _ (pinned_admissible (SaturatedCenter.pin B.G).val
      (SaturatedCenter.pin B.G).property) S feas
    · exact ceiling.le.trans ge
    · exact B.smaller _ _ (D.unitFour B.normal)
        ((lt_or_eq_of_le D.ordinaryMass_le).imp id (fun eq => ⟨eq,D.fewer_vertices⟩))

/-- The optimal value lost at any specified complete split is positive
and integral in the repository's distance units. Its optimal pinned
potential is simultaneously a witness against every star replacement. -/
theorem CenterCase.split_certificate (B : CenterCase n m centerOrigin)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : PinnedDuality D.network) :
    ∃ (loss : ℕ) (g : Pinned D.network) (S : Stock D.network),
      0 < loss ∧ Optimal D.network D.capacity S ∧
      g ∈ minimizers D.network D.capacity ∧ value S = pinnedCost D.capacity g ∧
      value S + (loss : ℝ) = terminalCeiling B.G B.c ∧
      ∀ a : Site n m, 2*loss + D.asRows.chordCharge g ≤ D.asRows.starCharge g a ∧
        (D.asRows.replacement g a ≠ SaturatedCenter.pin B.G →
          2*loss + D.asRows.chordCharge g + 2 ≤ D.asRows.starCharge g a) := by
  obtain ⟨J,hj,sj⟩ := B.saturated
  obtain ⟨_,ceiling⟩ := SaturatedCenter.pin_minimum J hj sj
  obtain ⟨S,g,nn,cap,tight⟩ := dual (fun i => (D.capacity i : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value S = pinnedCost D.capacity g at tight
  have feas : Feasible D.network D.capacity S := ⟨nn,cap⟩
  have low (h : Pinned D.network) := weakDuality (pinned_admissible h.val h.property) feas
  have min : g ∈ minimizers D.network D.capacity := (mem_minimizers _ _).mpr (fun h => tight ▸ low h)
  have opt : Optimal D.network D.capacity S := ⟨feas,fun H hH =>
    (weakDuality (pinned_admissible g.val g.property) hH).trans_eq tight.symm⟩
  have strict := split_value_lt_ceiling B D S feas
  have eu {N : Network n m} {w} (h : UnitFour N w) : InnerEuler N w := by
    intro z oz
    rw [h.2 z oz]
    exact ⟨2,rfl⟩
  obtain ⟨p,hp⟩ := pinnedCost_integer_of_euler B.c (eu B.normal) (SaturatedCenter.pin B.G)
  obtain ⟨k,hk⟩ := pinnedCost_integer_of_euler D.capacity (eu (D.unitFour B.normal)) g
  have lt : k < p := by
    rw [tight,hk,← ceiling,hp] at strict
    exact_mod_cast strict
  have sum : (p-k : ℕ) + k = p := Nat.sub_add_cancel lt.le
  have eq : value S + ((p-k : ℕ) : ℝ) = terminalCeiling B.G B.c := by
    rw [tight,hk,← ceiling,hp,add_comm]
    exact_mod_cast sum
  refine ⟨p-k,g,S,Nat.sub_pos_of_lt lt,opt,min,tight,eq,?_⟩
  intro a
  have comparison := D.asRows.price_replacement g a
  change 2 * pinnedCost B.c (D.asRows.replacement g a) + _ = 2 * pinnedCost D.capacity g + _ at comparison
  have lower : terminalCeiling B.G B.c ≤ pinnedCost B.c (D.asRows.replacement g a) := by
    rw [← (ceiling_iff_saturated hj).mpr sj]
    exact weakDuality (pinned_admissible _ (D.asRows.replacement g a).property) hj
  constructor
  · exact_mod_cast (show (2 : ℝ) * ((p-k : ℕ) : ℝ) + D.asRows.chordCharge g ≤ D.asRows.starCharge g a by linarith)
  · intro diff
    have gap := B.price_gap _ diff
    exact_mod_cast (show (2 : ℝ) * ((p-k : ℕ) : ℝ) + D.asRows.chordCharge g + 2 ≤ D.asRows.starCharge g a by linarith)

end
end Multiflow.DoubleClique.Island
