import Multiflow.Results.FixedDemands.DoubleTriangleLowerGraph
import Multiflow.Algorithm.Certificates.AlgorithmCertificatePaths

/-! An explicit quarter-integral routing in the four trees. Each copy
routes a quarter on each same-color pair through its center. The extra
blue demand travels in half-units through a red terminal between an
unrotated copy and a rotated copy. -/
namespace Multiflow.FixedLower
open AlgorithmCertificate

private def twig (r i arm : ℕ) := 9*r+3*i+arm
private def forkVertex (r i : ℕ) := 7+4*r+i

/-- The inverse rotation gives the fork incident with a given leaf
when the selected tree has its blue leaves rotated. -/
private def direct (r : ℕ) (k : Commodity) : RawPath :=
  let fork (j : Fin 3) := if k.side && (r≥2) then (j.val+2)%3 else j.val
  let i := fork k.pair.left
  let j := fork k.pair.right
  let arm := if k.side then 1 else 0
  let target := (if k.side then 3 else 0)+k.pair.right.val
  ⟨k,1,[(twig r i arm,forkVertex r i),(twig r i 2,6+4*r),
    (twig r j 2,forkVertex r j),(twig r j arm,target)]⟩

/-- Local blue-to-red legs at the same red terminal form a simple
blue-to-blue path between copies. The cyclic pair 2--0 is reversed
to agree with the commodity orientation. -/
private def throughRed (r : ℕ) (k : Pair) : RawPath :=
  let (i,f,g) : ℕ × ℕ × ℕ := match k with
    | .p01 => (0,r,r+2)
    | .p12 => (1,r,r+2)
    | .p02 => (2,r+2,r)
  ⟨⟨true,k⟩,2,[(twig f i 1,forkVertex f i),(twig f i 0,i),
    (twig g i 0,forkVertex g i),(twig g i 1,3+k.right.val)]⟩

private def quarterCounts : NatStock supply :=
  let centers := (List.range 4).flatMap (fun r => Commodity.all.map (direct r))
  let transfers := (List.range 2).flatMap (fun r => [.p01,.p02,.p12].map (throughRed r))
  (decodePaths supply (centers++transfers)).getD []

set_option maxRecDepth 100000 in
private theorem quarters (k : Commodity) : quarterCounts.amount k=4*supply.demand k := by
  rcases k with ⟨s,p⟩
  cases s <;> cases p <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem full : ∀ e : Fin supply.nE, quarterCounts.load e=4*supply.capacity e := by
  decide +kernel

/-- Every red pair receives one, every blue pair receives two, and each
of the 36 physical edges is loaded to exactly its unit capacity. -/
theorem feasible : supply.FractionallyFeasible := by
  let F : RealStock supply := quarterCounts.map fun a => (a.1,(a.2:ℝ)/4)
  have totals (keep : Route supply → Bool) :
      Stock.weightWhere F keep= ((Stock.weightWhere quarterCounts keep : ℕ) : ℝ)/4 :=
    Stock.weightWhere_map quarterCounts id (fun u : ℕ => (u:ℝ)/4) (by simp)
      (fun u v => by push_cast; ring) keep
  refine ⟨F,?_,?_,?_⟩
  · intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · intro k
    have h : F.amount k=(quarterCounts.amount k : ℝ)/4 := totals _
    rw [h,quarters]
    push_cast
    ring
  · intro e
    have h : F.load e=(quarterCounts.load e : ℝ)/4 := totals _
    rw [h,full]
    push_cast
    linarith

end Multiflow.FixedLower
