import Multiflow.Existence.Bridges.DoubleCliqueBridgeTightAugmentation
import Multiflow.Optimization.Pricing.DoubleCliquePhysicalPricing

/-! Decode the tight-root decision and large physical partner loads
from a single sparse reply on the augmented graph. -/
namespace Multiflow.DoubleClique.Island.BridgeTightAugmentation
open BridgeRepair EdgePriceQuery OptimizedPricing
variable {n m : ℕ} {G : Network n m}

/-- A single bounded sparse path reply on capacities multiplied by five.
Decoding divides the returned weights by five to achieve doubled gap < 1/5. -/
def run (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :=
  PhysicalPricing.reply (G := G) hn hm (fun i => 5*d i)

noncomputable def runStock (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) : Stock G :=
  let a := run (G := G) hn hm d
  scale (1/5) (GeneratorAssembly.interpret a.den a.paths)

private theorem decode_spec (d : Fin G.nE → ℕ) {limit : ℕ}
    (a : RawPriceLoop.Reply G (fun i => 5*d i) limit) :
    let P := GeneratorAssembly.interpret a.den a.paths
    a.label ∈ minimizers G d ∧ Feasible G d (scale (1/5) P) ∧
      (bill d a.label : ℝ) - 2 * value (scale (1/5) P) < 1/5 := by
  let b := fun i => 5*d i
  let P := GeneratorAssembly.interpret a.den a.paths
  have sb (g : Pinned G) : bill b g = 5 * bill d g := by
    simp only [bill,b,Finset.mul_sum,mul_assoc]
  have minim : a.label ∈ minimizers G d := by
    apply (minimum_iff ..).2
    intro g
    have h := (minimum_iff b a.label).mp a.minimizes g
    simpa only [sb,Nat.mul_le_mul_left_iff (by decide : 0<5)] using h
  have cap (i) : load P i ≤ 5 * (d i : ℝ) := by
    simpa only [b,Nat.cast_mul,Nat.cast_ofNat] using a.valid.2 i
  have raw : (bill b a.label : ℝ) < 2 * value P + 1 := by
    rw [show P = GeneratorAssembly.interpret a.den a.paths from rfl,RawPaths.value_interpret,mul_div_assoc']
    exact (Rat.cast_lt (K:=ℝ)).mpr a.gap |>
      (by simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using ·)
  change _ ∧ Feasible G d (scale (1/5) P) ∧ _
  refine ⟨minim,⟨?_,fun i => ?_⟩,?_⟩
  · intro z hz
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (by norm_num) (a.valid.1 q mem)
  · rw [load_scale]; linarith [cap i]
  · change (bill d a.label : ℝ) - 2 * value (scale (1/5) P) < _
    rw [value_scale]
    rw [sb,Nat.cast_mul,Nat.cast_ofNat] at raw
    linarith

theorem run_spec (hn : 0<n) (hm : 0<m) (d : Fin G.nE → ℕ) :
    let a := run (G := G) hn hm d
    let F := runStock (G := G) hn hm d
    a.label ∈ minimizers G d ∧ Feasible G d F ∧
      (bill d a.label : ℝ) - 2 * value F < 1/5 :=
  decode_spec d (run (G := G) hn hm d)

private theorem decode_augmented (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c)
    (e : Fin G.nE) (side : Fin G.nV → Bool) (w : Fin G.nV) (ow : CutParity.Ordinary G w)
    (t : Terminal n m) (even : InnerEuler (child G w t) (capacity c e side w t))
    (center : SaturatedCenter.pin G ∈ minimizers G (shoreCapacity G c e side (side w)))
    (f : Pinned (child G w t)) (F : Stock (child G w t))
    (opt : f ∈ minimizers (child G w t) (capacity c e side w t))
    (feas : Feasible _ (capacity c e side w t) F)
    (gap : (bill (G := child G w t) (capacity c e side w t) f : ℝ) - 2 * value F < 1/5) :
    let s := shoreCapacity G c e side (side w)
    (bill (G := child G w t) (capacity c e side w t) f = bill s (SaturatedCenter.pin G) ↔ Tight s w t) ∧
    (¬ Tight s w t → ∀ z, Tight s w z → z.isLeft=t.isLeft → 1/3 < partnerMass t F z) := by
  let s := shoreCapacity G c e side (side w)
  let d := capacity c e side w t
  let H := child G w t
  let g := BoundedQuery.labels (G := H) hn hm d
  have mg := BoundedQuery.labels_minimize (G := H) hn hm d
  have eqv : bill d f = BoundedQuery.value (G := H) hn hm d :=
    le_antisymm ((minimum_iff d _).mp opt g) ((minimum_iff d _).mp mg _)
  refine ⟨?_,?_⟩
  · rw [show bill (G := H) d f = _ from eqv]
    exact sparse_test hn hm c e side w t center
  · intro free z tight same
    obtain ⟨⟨P,maximum,paid⟩,_⟩ := BoundedQuery.physical_optimum (G := H) hn hm d
    have price := tagged_value c nd e side w ow t even center free (pinned_minmax H hn hm) P maximum
    have near : 2 * (terminalCeiling G s + 1 - value F) ≤ 1/5 := by
      change (bill d f : ℝ) - 2*value F < 1/5 at gap
      rw [eqv,paid,price] at gap
      linarith
    exact heavy_of_near c nd e side w ow t z center free tight same F feas (1/5) (by norm_num) near

/-- Both the root test and heavy-root witnesses use this same returned sparse
path table. Near-optimality is established by the solver, not an input. -/
theorem augmented_reply (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect c)
    (e : Fin G.nE) (side : Fin G.nV → Bool) (w : Fin G.nV) (ow : CutParity.Ordinary G w)
    (t : Terminal n m) (even : InnerEuler (child G w t) (capacity c e side w t))
    (center : SaturatedCenter.pin G ∈ minimizers G (shoreCapacity G c e side (side w))) :
    let s := shoreCapacity G c e side (side w)
    let d := capacity c e side w t
    let a := run (G := child G w t) hn hm d
    let F := runStock (G := child G w t) hn hm d
    (bill (G := child G w t) d a.label = bill s (SaturatedCenter.pin G) ↔ Tight s w t) ∧
    Feasible (child G w t) d F ∧
    (¬ Tight s w t → ∀ z, Tight s w z → z.isLeft=t.isLeft → 1/3 < partnerMass t F z) := by
  let d := capacity c e side w t
  let p := run (G := child G w t) hn hm d
  let F := runStock (G := child G w t) hn hm d
  obtain ⟨minimum,feas,near⟩ := run_spec (G := child G w t) hn hm d
  have out := decode_augmented hn hm c nd e side w ow t even center p.label F minimum feas near
  exact ⟨out.1,feas,out.2⟩

end Multiflow.DoubleClique.Island.BridgeTightAugmentation
