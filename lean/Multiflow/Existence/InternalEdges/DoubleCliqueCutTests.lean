import Multiflow.Existence.InternalEdges.DoubleCliqueProfileTests
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalShares
import Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland

/-! Exact physical island tests on a common family of sleeve coordinates.
An unselected edge keeps its half-profile capacities on the two copies. -/
namespace Multiflow.DoubleClique.Island.SignedRows

open Finset CutParity
variable {E D : Type*} [Fintype E] [DecidableEq E] [Fintype D]

noncomputable def extendShare (pick : D → Option E) (x : E → ℝ) (d : D) : ℝ :=
  match pick d with
  | some e => x e
  | none => 1/2

noncomputable def pullBase (pick : D → Option E) (b : ℝ) (a : D → ℝ) : ℝ :=
  b + ∑ d, if pick d = none then a d * (1/2) else 0

noncomputable def pullSlope (pick : D → Option E) (a : D → ℝ) (e : E) : ℝ :=
  ∑ d, if pick d = some e then a d else 0

theorem pull_amount (pick : D → Option E) (b : ℝ) (a : D → ℝ) (x : E → ℝ) :
    affineAmount (pullBase pick b a) (pullSlope pick a) x =
      affineAmount b a (extendShare pick x) := by
  unfold affineAmount pullBase pullSlope
  simp_rw [Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset D)),add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro d _
  cases h : pick d with
  | none => simp [h,extendShare]
  | some e => simp [h,extendShare,ite_mul]

theorem price_affine (p b : D → ℝ) (a : D → E → ℝ) (x : E → ℝ) :
    (∑ d, p d * affineAmount (b d) (a d) x) =
      affineAmount (∑ d, p d * b d) (fun j => ∑ d, p d * a d j) x := by
  simp only [affineAmount,mul_add,sum_add_distrib,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (f := fun d j => p d * (a d j * x j))]

variable {n m p q : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)
  (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
  (sleeve : Fin G.nE → Bool) (pick : Fin G.nE → Option E)
  (J : LocalIsland (localNetwork G U label)) (site : Site p q)

noncomputable def cutTest : TestNetwork E where
  p := p
  q := q
  graph := localNetwork G U label
  base k := pullBase pick (shareBase G c U label sleeve k) (shareSlope G c U label sleeve k)
  slope k := pullSlope pick (shareSlope G c U label sleeve k)
  target := J.constantRow site
    (fun k => pullBase pick (shareBase G c U label sleeve k) (shareSlope G c U label sleeve k))
  targetSlope j := J.constantRow site (fun k => pullSlope pick (shareSlope G c U label sleeve k) j)
  nonnegative x box k := by
    rw [pull_amount]
    apply shareCap_nonneg G c U label sleeve
    intro d
    cases h : pick d with
    | none => norm_num [extendShare,h]
    | some e => simpa [extendShare,h] using box e

/-- The finite rank-test object uses exactly the same graph, edge-copy
capacities and site target as restriction and sewing. -/
theorem cutTest_routes (x : E → ℝ) :
    (cutTest G c U label sleeve pick J site).routes x ↔
      Reaches (localNetwork G U label) (shareCap G c U label sleeve (extendShare pick x))
        (J.constantRow site (shareCap G c U label sleeve (extendShare pick x))) := by
  unfold TestNetwork.routes cutTest
  dsimp only
  simp_rw [pull_amount]
  unfold LocalIsland.constantRow shareCap
  rw [← price_affine]
  simp_rw [pull_amount]

theorem cutTest_half :
    (cutTest G c U label sleeve pick J site).routes (fun _ => 1/2) ↔
      Reaches (localNetwork G U label) (fun k => (localCap G c U label k : ℝ))
        (J.constantRow site (fun k => (localCap G c U label k : ℝ))) := by
  have hh : extendShare pick (fun _ => (1/2 : ℝ)) = (fun _ => 1/2) := by
    funext d
    cases h : pick d <;> simp [extendShare,h]
  have cap := funext (shareCap_half G c U label sleeve)
  rw [cutTest_routes,hh,cap]

end Multiflow.DoubleClique.Island.SignedRows
