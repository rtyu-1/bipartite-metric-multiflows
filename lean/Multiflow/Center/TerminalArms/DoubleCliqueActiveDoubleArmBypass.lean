import Multiflow.Center.NeighborLabels.DoubleCliqueABBActiveExact

/-! At a double-arm neighbor, two saturated terminal arms must exchange at
least a quarter if one of the two remaining ports carries only a half. The
near pure-half barrier forbids this exchange when both terminal arms have
doubled length four in its minimizing exterior pin. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit SplitMetric PriceFour.Mixed Finset
open private real_shape measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s : Terminal n m}

/-- Two full terminal arms exchange at least one quarter when the combined
load on their two complementary arms is at most three halves. -/
theorem double_arm_quarter (E : FourFork B.G B.c w) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (a : load F ((ports E).edge 0)=1) (b : load F ((ports E).edge 1)=1)
    (budget : load F ((ports E).edge 2)+load F ((ports E).edge 3)≤3/2) :
    1/4 ≤ mass F (ports E) 0 1 := by
  let P := ports E
  have table : ∀ x : Mask, shape x →
      (if x 0 then 1 else 0 : ℕ)+(if x 1 then 1 else 0) ≤
      (if x 2 then 1 else 0)+(if x 3 then 1 else 0)+(if x 0 && x 1 then 1 else 0)*2 := by
    unfold shape
    decide +kernel
  let arm (i : Fin 4) (p : Route B.G) := single (mark P p) i
  let pair (p : Route B.G) := double (mark P p) 0 1
  have one (p : Route B.G) : arm 0 p+arm 1 p ≤ arm 2 p+arm 3 p+pair p*2 := by
    have e := table _ (real_shape E B.one p)
    simpa only [arm,pair,P,single,double,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le.mpr e : ((_ : ℕ) : ℝ) ≤ _)
  have tot := bill_mono_on F valid.1 (fun p => arm 0 p+arm 1 p)
    (fun p => arm 2 p+arm 3 p+pair p*2) (fun a _ _ => one a.1)
  have count (i) : bill F (arm i) = load F (P.edge i) := measure_port P F i
  have two : bill F pair = mass F P 0 1 := rfl
  simp only [bill_add,bill_mul,count,two,P,a,b] at tot
  linarith only [tot,budget]

private theorem exterior_pair_cost (p : Route B.G) (f : Pinned B.G) (e g : Fin B.G.nE)
    (diff : e≠g) (first : p.uses e=true) (second : p.uses g=true) :
    toll (ports D) f.val e + toll (ports D) f.val g ≤ exteriorLength (ports D) f.val p := by
  classical
  let bill (u : Fin B.G.nE) : ℝ := if p.uses u then toll (ports D) f.val u else 0
  have nonneg (u) : 0 ≤ bill u := by
    unfold bill toll
    split_ifs <;> first | exact le_rfl | exact Nat.cast_nonneg _
  have bound := sum_le_sum_of_subset_of_nonneg (s:={e,g}) (subset_univ _) (f:=bill)
    (fun i _ _ => nonneg i)
  have same : exteriorLength (ports D) f.val p = pathLength (toll (ports D) f.val) p := by
    rw [pathLength_eq_steps]
    simp [exteriorLength,List.map_map,Function.comp_def]
  rw [same]
  simpa [bill,pathLength,diff,first,second] using bound

/-- On the other end of an active pure half, the sum of the distances from
the near root to two actual receiving terminals is at most two. -/
theorem SingleArm.active_double_arm_root_budget (S : SingleArm D s) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (i : Fin 3) (c : Terminal n m)
    (sharp : S.price (barrierRow s c i) = -2)
    (half : load F ((ports D).edge (ordinaryPort i))=1/2)
    (pure : ∀ a∈F, 0<a.2 → a.1.uses ((ports D).edge (ordinaryPort i))=true →
      a.1.uses ((ports D).edge 0)=true)
    (h : Bool) (across : D.neighbor (port i)=w) (shared : D.arm (port i)=E.arm (1,h))
    (x y : Terminal n m) (ax : E.neighbor (0,false)=B.G.terminal x) (ay : E.neighbor (0,true)=B.G.terminal y) :
    dist s x+dist s y ≤ 2 := by
  let U := barrierRow s c i
  let f := minimizingPin D (S.profileOf U)
  have outer := (S.active_pure_routes F valid sat i c sharp half pure).2.1
  have phi : f.val w = natural s := by
    have e := congrFun (minimizing_labels D (S.profileOf U)) (port i)
    change f.val (D.neighbor (port i)) = fill s U (port i) at e
    rw [across] at e
    have value : fill s U (port i)=U i := by fin_cases i <;> rfl
    simpa [value,U,barrierRow,barrier] using e
  have vw : v≠w := by rw [←across]; exact (D.away _).symm
  have fee (k : Bool) (z : Terminal n m) (atRoot : E.neighbor (0,k)=B.G.terminal z) :
      toll (ports D) f.val (E.arm (0,k)) = 2 * (dist s z : ℝ) := by
    have join := E.joined (0,k)
    rw [atRoot] at join
    have off : E.arm (0,k) ∉ Set.range (ports D).edge := by
      rintro ⟨j,eq⟩
      have near := (ports D).joins j
      rw [eq] at near
      have inc : (B.G.edge (E.arm (0,k))).1=v ∨ (B.G.edge (E.arm (0,k))).2=v := by
        rcases near with a|a <;> simp [a,ports]
      rcases join with a|a <;> simp only [a] at inc <;> rcases inc with e|e <;>
        first | exact vw e.symm | exact D.ordinary z e.symm
    unfold toll
    rw [if_neg off]
    rcases join with a|a
    · simp [a,phi,f.property,d,natural_distance]
    · simp [a,phi,f.property,siteDist_symm (natural z),d,natural_distance]
  have full (k : Bool) (z : Terminal n m) (atRoot : E.neighbor (0,k)=B.G.terminal z) :
      load F (E.arm (0,k))=1 := by
    have join := E.joined (0,k)
    rw [atRoot] at join
    have inc : (B.G.edge (E.arm (0,k))).1=B.G.terminal z ∨ (B.G.edge (E.arm (0,k))).2=B.G.terminal z := by
      rcases join with a|a <;> simp [a]
    simpa only [B.one,Nat.cast_one] using incident_full_of_terminalLoad valid z (sat.1 z) _ inc
  have near : (ports D).edge (ordinaryPort i)=D.arm (port i) := by fin_cases i <;> rfl
  rw [near,shared] at half
  have budget : load F ((ports E).edge 2)+load F ((ports E).edge 3)≤3/2 := by
    have cap := valid.2 (E.arm (1,!h))
    rw [B.one] at cap
    norm_num at cap
    change load F (E.arm (1,false))+load F (E.arm (1,true))≤3/2
    cases h <;> simp only [Bool.not_false,Bool.not_true] at cap <;> linarith
  have m := double_arm_quarter E F valid (full false x ax) (full true y ay) budget
  obtain ⟨a,ha,pos,first,second⟩ := positive_turn F (ports E) 0 1 valid.1 (by linarith only [m])
  have diff : E.arm (0,false) ≠ E.arm (0,true) := E.arm.injective.ne (by decide)
  have pair := exterior_pair_cost (D:=D) a.1 f _ _ diff first second
  rw [fee false x ax,fee true y ay] at pair
  have bound := outer a ha pos
  change 0 ≤ 2*(dist a.1.src a.1.dst : ℝ)-exteriorLength (ports D) f.val a.1 at bound
  rw [sat.2 a ha pos] at bound
  norm_num at bound
  exact_mod_cast (show (dist s x : ℝ)+(dist s y : ℝ) ≤ 2 by linarith only [pair,bound])

/-- A pure half at the active port cannot meet a double-arm neighbor whose
two true terminals are both at distance two from the source root. -/
theorem SingleArm.active_double_arm_bypass (S : SingleArm D s) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (i : Fin 3) (c : Terminal n m)
    (sharp : S.price (barrierRow s c i) = -2)
    (half : load F ((ports D).edge (ordinaryPort i))=1/2)
    (pure : ∀ a∈F, 0<a.2 → a.1.uses ((ports D).edge (ordinaryPort i))=true →
      a.1.uses ((ports D).edge 0)=true)
    (h : Bool) (across : D.neighbor (port i)=w) (shared : D.arm (port i)=E.arm (1,h))
    (x y : Terminal n m) (ax : E.neighbor (0,false)=B.G.terminal x) (ay : E.neighbor (0,true)=B.G.terminal y)
    (sx : dist s x=2) (sy : dist s y=2) : False := by
  have sum := S.active_double_arm_root_budget F valid sat i c sharp half pure h across shared x y ax ay
  omega

end
end Karzanov.DoubleClique.Island.ExteriorPrice
