import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkCoreScan
import Multiflow.Center.Configuration.DoubleCliqueArmedCenter
import Multiflow.Center.Configuration.DoubleCliqueCenterDecision
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! Positive interfaces for the unique-center branch. In particular a strict
loss is certified by the actual split scan, without any grid obstruction. -/
namespace Multiflow.DoubleClique.Island.CenterProgress
noncomputable section
open scoped Classical
open EdgePriceQuery NoSleeves
variable {n m : ℕ}

/-- Physical data for one normalized component, after the split scan and
the midpoint query both failed. No hypothesis concerns a smaller graph's
grid solutions. -/
structure Input (n m : ℕ) where
  G : Network n m
  c : Fin G.nE → ℕ
  normal : UnitFour G c
  one : ∀ e, c e = 1
  noDirect : NoDirect c
  uniquePin : minimizers G c = {SaturatedCenter.pin G}
  strict : ∀ {v}, (D : FourFork G c v) → (F : Stock D.network) →
    Optimal D.network D.capacity F → value F < terminalCeiling G c

namespace Input

theorem saturated (B : Input n m) (dual : PinnedDuality B.G) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F := by
  obtain ⟨S,g,nn,cap,tight⟩ := dual (fun i => (B.c i : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value S = pinnedCost B.c g at tight
  have feas : Feasible B.G B.c S := ⟨nn,cap⟩
  have mem : g ∈ minimizers B.G B.c := (mem_minimizers _ _).mpr
    (fun h => tight ▸ weakDuality (pinned_admissible h.val h.property) feas)
  rw [B.uniquePin, Finset.mem_singleton] at mem
  rw [mem, center_cost B.c B.noDirect _ (fun _ => SaturatedCenter.pin_ordinary)] at tight
  exact ⟨S,feas,(ceiling_iff_saturated feas).mp tight⟩

theorem centerCost (B : Input n m) :
    pinnedCost B.c (SaturatedCenter.pin B.G) = terminalCeiling B.G B.c :=
  center_cost B.c B.noDirect _ (fun _ => SaturatedCenter.pin_ordinary)

theorem price_gap (B : Input n m) (f : Pinned B.G) (different : f ≠ SaturatedCenter.pin B.G) :
    terminalCeiling B.G B.c + 1 ≤ pinnedCost B.c f := by
  have here : SaturatedCenter.pin B.G ∈ minimizers B.G B.c := by rw [B.uniquePin]; simp
  have least := (mem_minimizers B.c _).1 here
  have less : pinnedCost B.c (SaturatedCenter.pin B.G) < pinnedCost B.c f := by
    apply lt_of_le_of_ne (least f)
    intro same
    have best : f ∈ minimizers B.G B.c := (mem_minimizers B.c f).2 (fun g => same ▸ least g)
    rw [B.uniquePin, Finset.mem_singleton] at best
    exact different best
  have eu : InnerEuler B.G B.c := fun v ov => B.normal.2 v ov ▸ ⟨2,rfl⟩
  obtain ⟨a,ha⟩ := pinnedCost_integer_of_euler B.c eu (SaturatedCenter.pin B.G)
  obtain ⟨b,hb⟩ := pinnedCost_integer_of_euler B.c eu f
  rw [ha,hb] at less
  rw [← B.centerCost, ha, hb]
  exact_mod_cast Nat.succ_le_of_lt (show a < b by exact_mod_cast less)

/-- A strict split supplies an actual minimizing pin, an optimal real stock,
and a positive integer loss. Every replacement label makes up that loss. -/
theorem split_certificate (B : Input n m)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (dual : PinnedDuality D.network) :
    ∃ (loss : ℕ) (g : Pinned D.network) (S : Stock D.network),
      0 < loss ∧ Optimal D.network D.capacity S ∧
      g ∈ minimizers D.network D.capacity ∧ value S = pinnedCost D.capacity g ∧
      value S + (loss : ℝ) = terminalCeiling B.G B.c ∧
      ∀ a : Site n m, 2*loss + D.asRows.chordCharge g ≤ D.asRows.starCharge g a ∧
        (D.asRows.replacement g a ≠ SaturatedCenter.pin B.G →
          2*loss + D.asRows.chordCharge g + 2 ≤ D.asRows.starCharge g a) := by
  have ceiling := B.centerCost
  obtain ⟨S,g,nn,cap,tight⟩ := dual (fun i => (D.capacity i : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value S = pinnedCost D.capacity g at tight
  have feas : Feasible D.network D.capacity S := ⟨nn,cap⟩
  have low (h : Pinned D.network) := weakDuality (pinned_admissible h.val h.property) feas
  have min : g ∈ minimizers D.network D.capacity := (mem_minimizers _ _).mpr (fun h => tight ▸ low h)
  have opt : Optimal D.network D.capacity S := ⟨feas,fun H hH =>
    (weakDuality (pinned_admissible g.val g.property) hH).trans_eq tight.symm⟩
  have strict := B.strict D S opt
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
    rw [← B.centerCost]
    apply (mem_minimizers _ _).mp _ _
    rw [B.uniquePin]; simp
  constructor
  · exact_mod_cast (show (2 : ℝ) * ((p-k : ℕ) : ℝ) + D.asRows.chordCharge g ≤ D.asRows.starCharge g a by linarith)
  · intro diff
    have gap := B.price_gap _ diff
    exact_mod_cast (show (2 : ℝ) * ((p-k : ℕ) : ℝ) + D.asRows.chordCharge g + 2 ≤ D.asRows.starCharge g a by linarith)


end Input

/-- Instantiate positive progress directly from a failed three-pairing
value scan at each ordinary vertex. -/
def ofScan (G : Network n m) (c : Fin G.nE → ℕ)
    (normal : UnitFour G c) (one : ∀ e, c e = 1) (nd : NoDirect c)
    (uniquePin : minimizers G c = {SaturatedCenter.pin G})
    (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ) (exactW : ∀ H, ExactValue H (W H))
    (dual : ∀ H : Network n m, PinnedDuality H)
    (miss : ∀ v, CutParity.Ordinary G v → ∃ D : FourFork G c v,
      ForkValueScan.queryScan W (W G c) D = none) : Input n m where
  G := G
  c := c
  normal := normal
  one := one
  noDirect := nd
  uniquePin := uniquePin
  strict := by
    intro v D F opt
    obtain ⟨P,hP⟩ := miss v D.ordinary
    rw [ForkValueScan.queryScan_eq W exactW P] at hP
    obtain ⟨σ,order⟩ := ForkCoreScan.reorders P D
    have strict := (ForkValueScan.scan_none_iff W exactW P).mp hP σ
    rw [order] at strict
    obtain ⟨g,hg,hcost⟩ := exactW G c
    rw [uniquePin,Finset.mem_singleton] at hg
    obtain ⟨f,hf,fcost⟩ := exactW D.network D.capacity
    have eq := tight_at_minimizer D.capacity (dual _) opt hf
    have strict' : (W D.network D.capacity : ℝ) < (W G c : ℝ) := by exact_mod_cast strict
    rw [fcost,hcost,bill_cast,bill_cast,hg,center_cost c nd _ (fun _ => SaturatedCenter.pin_ordinary),
      ← eq] at strict'
    linarith

end
end Multiflow.DoubleClique.Island.CenterProgress
