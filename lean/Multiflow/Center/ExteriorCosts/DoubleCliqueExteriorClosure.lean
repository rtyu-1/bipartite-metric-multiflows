import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorRows

/-! Integer propagation rules for actual one-arm exterior prices. The floors
and ceilings use Euclidean remainder and therefore also cover negative prices. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice.SingleArm
open CutParity CenterSplit
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)

def roundDown (parity cap : ℤ) := cap - (cap - parity) % 2
def roundUp (parity bound : ℤ) := bound + (parity - bound) % 2

theorem upper_grid {U : Row n m} {u : ℤ} (h : S.price U ≤ u) : S.price U ≤ roundDown (rowParity U) u := by
  unfold roundDown
  have := S.price_parity U
  omega

theorem lower_grid {U : Row n m} {l : ℤ} (h : l ≤ S.price U) : roundUp (rowParity U) l ≤ S.price U := by
  unfold roundUp
  have := S.price_parity U
  omega

def central : Site n m → Bool
  | .center => true | _ => false

def centralExtension (U : Row n m) (z : Site n m) : Bool :=
  central z && central (U 0) && central (U 1) && central (U 2)

def localLower (s : Terminal n m) (U : Row n m) (z : Site n m) : ℤ :=
  let slack : ℤ := if 6 < portSum (0,false) (fill s U) z then 4 else if centralExtension U z then 0 else 2
  slack - (star (fill s U) z : ℤ)

private theorem central_profile : S.profileOf (fun _ => .center) = profile D (SaturatedCenter.pin B.G) := by
  apply Subtype.ext; funext i
  by_cases h : i = (0,false)
  · subst i
    change natural s = (SaturatedCenter.pin B.G).val (D.neighbor (0,false))
    rw [S.root,(SaturatedCenter.pin B.G).property]
  · have e := SaturatedCenter.pin_ordinary (S.ordinary i h)
    change fill s (fun _ => .center) i = (SaturatedCenter.pin B.G).val (D.neighbor i)
    rw [e]; rcases i with ⟨k,b⟩; fin_cases k <;> cases b <;> simp_all [fill]

/-- Normalization of the exterior price at the all-center triple. -/
theorem center_price : S.price (fun _ => .center) = -2 := by
  classical
  let O : Row n m := fun _ => .center
  let f := SaturatedCenter.pin B.G
  have labels_eq := congrArg Subtype.val S.central_profile
  change fill s O = labels D f at labels_eq
  have size : star (fill s O) .center = 2 := by
    cases s <;> simp [star,fill,O,natural,siteDist,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool]
  have arms : 2 * D.starScore f = 2 := by
    have hf : f.val v = .center := SaturatedCenter.pin_ordinary D.ordinary
    have eq (i : FourPorts) : f.val (D.neighbor i) = fill s O i := (congrFun labels_eq i).symm
    unfold FourFork.starScore
    simp_rw [D.length_arm,hf,eq]
    rw [Finset.mul_sum]
    calc
      _ = ∑ i, (siteDist .center (fill s O i) : ℝ) := by apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by exact_mod_cast size
  obtain ⟨F,valid,sat⟩ := B.saturated
  have top := (SaturatedCenter.pin_minimum F valid sat).2
  change pinnedCost B.c f = _ at top
  rw [D.oldPrice_eq] at top
  have high := cost_le D f
  change cost D (profile D (SaturatedCenter.pin B.G)) ≤ _ at high
  rw [← S.central_profile,← S.cast_price] at high
  change (S.price O : ℝ) ≤ 2 * D.exteriorScore f - 2 * terminalCeiling B.G B.c at high
  have low := star_lower D (S.profileOf O) .center
  change (if _ then (0:ℝ) else 2) ≤ cost D (S.profileOf O) + (star (fill s O) .center : ℝ) at low
  rw [← S.cast_price,size] at low
  change S.price O = -2
  have h : (S.price O : ℝ) = -2 := by split at low <;> norm_num only [Nat.cast_ofNat] at low <;> linarith
  exact_mod_cast h

private theorem local_slack (dual : ∀ H : Network n m, PinnedDuality H) (U : Row n m) (z : Site n m) :
    localLower s U z ≤ S.price U := by
  let P := S.profileOf U
  have price := S.cast_price U
  by_cases large : 6 < portSum (0,false) (fill s U) z
  · have h := spare_four D (0,false) s S.root S.ordinary dual P z large
    rw [← price] at h
    change 4 ≤ (S.price U : ℝ) + (star (fill s U) z : ℝ) at h
    simp only [localLower,if_pos large]
    change (4:ℤ) - _ ≤ _
    exact_mod_cast (show (4:ℝ) - (star (fill s U) z : ℝ) ≤ (S.price U : ℝ) by linarith)
  by_cases cen : centralExtension U z = true
  · have h := star_lower D P z
    have base : 0 ≤ cost D P + (star P.val z : ℝ) := by split at h <;> linarith
    change 0 ≤ cost D P + (star (fill s U) z : ℝ) at base
    rw [← price] at base
    simp only [localLower,if_neg large,if_pos cen]
    exact_mod_cast (show (0:ℝ) - (star (fill s U) z : ℝ) ≤ (S.price U : ℝ) by linarith)
  · have nc : z ≠ .center ∨ P ≠ profile D (SaturatedCenter.pin B.G) := by
      by_cases hz : z = .center
      · right
        intro same
        have pinned := same.trans S.central_profile.symm
        have eq := congrArg (fun A : Profile D => readRow A.val) pinned
        change readRow (fill s U) = readRow (fill s (fun _ => .center)) at eq
        rw [read_fill,read_fill] at eq
        simp [centralExtension,central,hz,eq] at cen
      · exact Or.inl hz
    have h := noncentral_lower D P z nc
    rw [← price] at h
    change 2 ≤ (S.price U : ℝ) + (star (fill s U) z : ℝ) at h
    simp only [localLower,if_neg large,if_neg cen]
    exact_mod_cast (show (2:ℝ) - (star (fill s U) z : ℝ) ≤ (S.price U : ℝ) by linarith)

/-- Lower rows can be computed separately for each proposed star center and
for each physical split, and then rounded upward to the pin parity. -/
theorem lower_rows (dual : ∀ H : Network n m, PinnedDuality H) (U : Row n m) :
    (∀ z, roundUp (rowParity U) (localLower s U z) ≤ S.price U) ∧
    (∀ i : Fin 3, roundUp (rowParity U) (-2 - (chords (pairing i) (fill s U) : ℤ)) ≤ S.price U) := by
  refine ⟨fun z => S.lower_grid (S.local_slack dual U z),?_⟩
  intro i
  apply S.lower_grid
  have h := (sharp_split D dual (pairing i)).1 (S.profileOf U)
  rw [← S.cast_price] at h
  change -2 ≤ (S.price U : ℝ) + (chords (pairing i) (fill s U) : ℝ) at h
  exact_mod_cast (show (-2:ℝ) - (chords (pairing i) (fill s U) : ℝ) ≤ (S.price U : ℝ) by linarith)

/-- One complete propagation step. The two input upper bounds and the three
output lower bounds give sharp parity-rounded bounds on all five entries.
The same rule applies after replacing any of those five bounds by an earlier
sound deduction. -/
theorem transfer (U V : Row n m) (u v m l r : ℤ)
    (hu : S.price U ≤ u) (hv : S.price V ≤ v)
    (hm : m ≤ S.price (pairRows SitePrice.meet U V)) (hl : l ≤ S.price (pairRows SitePrice.join U V))
    (hr : r ≤ S.price (pairRows SitePrice.join V U)) :
    let M := pairRows SitePrice.meet U V
    let L := pairRows SitePrice.join U V
    let R := pairRows SitePrice.join V U
    S.price M ≤ roundDown (rowParity M) ((2*(u+v)-l-r)/2) ∧
    S.price L ≤ roundDown (rowParity L) (2*(u+v)-2*m-r) ∧
    S.price R ≤ roundDown (rowParity R) (2*(u+v)-2*m-l) ∧
    roundUp (rowParity U) ((2*m+l+r+1)/2-v) ≤ S.price U ∧
    roundUp (rowParity V) ((2*m+l+r+1)/2-u) ≤ S.price V := by
  have h := S.uncross U V
  dsimp only
  exact ⟨S.upper_grid (by omega),S.upper_grid (by omega),S.upper_grid (by omega),
    S.lower_grid (by omega),S.lower_grid (by omega)⟩

end Multiflow.DoubleClique.Island.ExteriorPrice.SingleArm
