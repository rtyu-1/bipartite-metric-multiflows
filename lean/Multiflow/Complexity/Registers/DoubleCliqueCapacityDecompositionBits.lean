import Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
import Multiflow.Complexity.Arithmetic.DoubleCliqueReserveTableWork
import Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize
import Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-! The capacity reduction changes integer bases while representing the same edge
capacities. At every pivot, the reduced denominator of a target coefficient divides
the current determinant. Multiplying its value by that determinant never increases
the largest scaled coefficient. This gives a uniform bit bound for the pivot scan
and update, the return to the original path and slack columns, and the subsequent
reserve and recombination calculations. -/

namespace Multiflow.DoubleClique.CapacityDecompositionBits

open CapacityRays GeneratorAssembly GeneratorCore
open Multiflow.AlgorithmArithmeticCG (Fits)
open Finset
open Multiflow.Algorithm.ArithmeticCone
open private uses_some_edge from Multiflow.Complexity.Registers.DoubleCliquePathBitSize

variable {n m p : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private theorem fits_of_height {q : ℚ} {M H : ℕ} (nn : 0 ≤ q)
    (value : q ≤ (2 : ℚ)^M) (den : q.den ≤ 2^H) : Fits (M+H) q := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have eq : q * q.den = q.num := (eq_div_iff hd.ne').mp q.num_div_den.symm
  have bound : (q.den : ℚ) ≤ (2 : ℚ)^H := by exact_mod_cast den
  have mag : (q.num : ℚ) ≤ (2 : ℚ)^(M+H) := by
    rw [←eq,pow_add]
    exact mul_le_mul value bound hd.le (by positivity)
  refine ⟨?_,den.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  rw [abs_of_nonneg (Rat.num_nonneg.mpr nn)]
  exact_mod_cast mag

private theorem start_weight_le (S : Start G c l p) (j : Fin p) : ∃ e, S.b j ≤ c e := by
  have support (r : Ray G) : ∃ e, 1 ≤ r.column e := by
    cases r with
    | slack e => exact ⟨e,by simp [Ray.column]⟩
    | path route =>
      obtain ⟨e,h⟩ := uses_some_edge route
      exact ⟨e,by simp [Ray.column,h]⟩
  obtain ⟨e,pos⟩ := support (S.ray j)
  have total := S.target e
  rw [←physical_mul] at total
  simp only [physical,S.columns,Int.cast_natCast] at total
  have term := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun k => ((S.ray k).column e : ℚ)*S.b k) (fun k _ => mul_nonneg (Nat.cast_nonneg _) (S.nn k))
    (Finset.mem_univ j)
  exact ⟨e,(le_mul_of_one_le_left (S.nn j) (by exact_mod_cast pos)).trans (term.trans_eq total)⟩

/-- The source state and the exact recursive call made by the short-cone descent.
The vector read is written explicitly, as in the solver. -/
inductive Visit (S : Start G c l p) :
    (f : Frame p) → Coords p → ShortPool.Pool f → Prop
  | initial : Visit S S.f S.b (ShortPool.start S.f)
  | child {f b P} (visited : Visit S f b P) (large : 1<f.d)
    (s : ShortCone.Step f b) (chosen : s = ShortCone.step f large P b) :
    Visit S s.frame (fun j : Fin p => (Vector.ofFn (nextCoords b s.W s.i f.d))[j]) s.pool

private theorem modulus_le (S : Start G c l p) {f b P} (v : Visit S f b P) : f.d ≤ S.f.d := by
  induction v with
  | initial => exact le_rfl
  | child _ _ step _ ih => exact step.smaller.le.trans ih

/-- At each pivot a non-pivot target coefficient can only decrease. For the
pivot coefficient, multiplication by the new determinant exactly cancels its
increase. Consequently no bound accumulates with the number of pivots. -/
private theorem visit_invariant (S : Start G c l p) {f b P} (v : Visit S f b P) {B : ℕ}
    (cap : ∀ e, c e ≤ 2^B) :
    f.d ≤ S.f.d ∧ current f.A b = current S.f.A S.b ∧
    ∀ j, 0 ≤ b j ∧ b j * f.d ≤ (2 : ℚ)^B * S.f.d := by
  induction v with
  | initial =>
    refine ⟨le_rfl,rfl,fun j => ⟨S.nn j,?_⟩⟩
    obtain ⟨e,he⟩ := start_weight_le S j
    exact mul_le_mul_of_nonneg_right (he.trans (by exact_mod_cast cap e)) (Nat.cast_nonneg _)
  | @child f b P _ large s _ ih =>
    obtain ⟨modulus,same,old⟩ := ih
    simp only [Fin.getElem_fin,Vector.getElem_ofFn]
    change s.frame.d ≤ S.f.d ∧ current s.frame.A (nextCoords b s.W s.i f.d) = _ ∧ _
    have nn : ∀j,0 ≤ b j := fun j => (old j).1
    have next := next_nonneg b s.W s.i f.d nn s.live s.minimal
    have pos : (0:ℚ)<s.W s.i := by exact_mod_cast s.live
    refine ⟨s.smaller.le.trans modulus,?_,fun j => ⟨next j,?_⟩⟩
    · rw [s.basis,preserve _ _ _ _ _ _ s.live (fun k => (congrFun s.dir k).symm),same]
    · change nextCoords b s.W s.i f.d j * s.frame.d ≤ _
      by_cases eq : j=s.i
      · subst j
        simp only [s.index,nextCoords,if_pos rfl,mul_assoc,div_mul_cancel₀ _ pos.ne']
        simpa [mul_comm] using (old s.i).2
      · have dec : nextCoords b s.W s.i f.d j ≤ b j := by
          simp only [nextCoords,if_neg eq]
          exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (nn _) pos.le))
        exact (mul_le_mul dec (by exact_mod_cast s.smaller.le) (Nat.cast_nonneg _) (nn j)).trans (old j).2

private theorem target_den_dvd (f : Frame p) (b : Coords p)
    (intTarget : ∃x : Fin p → ℤ, ∀j, current f.A b j = (x j : ℚ)) (j : Fin p) :
    (b j).den ∣ f.d := by
  obtain ⟨x,eq⟩ := intTarget
  let z : ℤ := ∑ k, f.Z j k*x k
  have az : physical f.Z (current f.A b) j = (z:ℚ) := by
    simp only [physical,eq,z,Int.cast_sum,Int.cast_mul]
  rw [←physical_mul,f.left] at az
  simp only [physical,Matrix.smul_apply,Matrix.one_apply,smul_ite,smul_zero,
    zsmul_eq_mul,mul_one,Int.cast_ite,Int.cast_natCast,Int.cast_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true] at az
  have frac : b j = Rat.divInt z f.d := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]
    apply (eq_div_iff (by exact_mod_cast f.positive.ne' : (f.d:ℚ) ≠ 0)).mpr
    simpa [mul_comm] using az
  rw [frac]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z f.d)

/-- At every recursive call of the actual short-cone run, the reduced
numerator of each target coordinate is at most the product of the original
capacity bound and the initial determinant. Its denominator divides the
current determinant. -/
theorem pivot_target (S : Start G c l p) {f b P} (v : Visit S f b P) {B H : ℕ}
    (cap : ∀ e, c e ≤ 2^B) (height : S.f.d ≤ 2^H) (j : Fin p) :
    (b j).den ∣ f.d ∧ Fits (B+H) (b j) := by
  obtain ⟨small,same,hh⟩ := visit_invariant S v cap
  have dvd := target_den_dvd f b (same ▸ S.lattice) j
  have den := Nat.le_of_dvd f.positive dvd
  obtain ⟨nn,bound⟩ := hh j
  have reduced : (b j)*(b j).den = (b j).num :=
    (eq_div_iff (by exact_mod_cast (b j).den_pos.ne' : ((b j).den:ℚ) ≠ 0)).mp (b j).num_div_den.symm
  have numerator : ((b j).num:ℚ) ≤ (2:ℚ)^(B+H) := by
    rw [←reduced,pow_add]
    exact ((mul_le_mul_of_nonneg_left (by exact_mod_cast den) nn).trans bound).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast height) (by positivity))
  refine ⟨dvd,?_,((den.trans small).trans height).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  rw [abs_of_nonneg (Rat.num_nonneg.mpr nn)]
  exact_mod_cast numerator

private theorem cast_fits {k a : ℕ} (small : a ≤ 2^k) : Fits k (a:ℚ) := by
  constructor
  · simpa using (show (a:ℤ) ≤ 2^k by exact_mod_cast small)
  · simpa using (Nat.one_le_two_pow (n:=k))

/-- Values compared in the pivot scan, the two products in the change of
coordinates, and the resulting coefficient. All bounds restart at every pivot. -/
theorem pivot_target_arithmetic (S : Start G c l p) {f b P} (v : Visit S f b P)
    {B H : ℕ} (cap : ∀ e, c e ≤ 2^B) (height : S.f.d ≤ 2^H) (large : 1<f.d) (j : Fin p) :
    let s := ShortCone.step f large P b
    let t := b s.i/(s.W s.i:ℚ)
    Fits (B+H+H) (b j/(s.W j:ℚ)) ∧
      Fits (H+(B+H+H)) ((s.W j:ℚ)*t) ∧ Fits (H+(B+H+H)) ((f.d:ℚ)*t) ∧
      Fits (B+H) (nextCoords b s.W s.i f.d j) := by
  let s := ShortCone.step f large P b
  have dh := (visit_invariant S v cap).1.trans height
  have ratio (k : Fin p) := Fits.quotient (pivot_target S v cap height k).2
    (cast_fits ((s.bounded k).trans dh))
  have child := Visit.child v large s rfl
  have next := (pivot_target S child cap height j).2
  exact ⟨ratio j,Fits.product (cast_fits ((s.bounded j).trans dh)) (ratio s.i),
    Fits.product (cast_fits dh) (ratio s.i),by simpa only [Fin.getElem_fin,Vector.getElem_ofFn] using next⟩

private theorem return_coordinate {f : Frame p} {x : Coords p} (out : ShortCone.Result f x)
    {H : ℕ} (height : f.d ≤ 2^H) (i j : Fin p) : Fits (4*p*H+H) (out.rayCoords i j) := by
  have log := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp height
  have pivots := (out.rounds _ _).trans (Nat.mul_le_mul_left _ log)
  have den := target_den_dvd f (out.rayCoords i) ⟨fun k => out.frame.A k i,out.rays i⟩ j
  exact fits_of_height (out.rays_nn i j)
    ((out.ray_upper i j).trans (pow_le_pow_right₀ (by decide) pivots))
    ((Nat.le_of_dvd f.positive den).trans height)

/-- The return from recursion also uses a division and a product before
summing into the old rays. This holds for the child result of every visited
pivot and consequently for every coordinate of its returned table. -/
theorem pivot_lift_arithmetic (S : Start G c l p) {f b P} (v : Visit S f b P)
    {H : ℕ} (height : S.f.d ≤ 2^H) (large : 1<f.d) {x : Coords p}
    (out : ShortCone.Result (ShortCone.step f large P b).frame x) (i j : Fin p) :
    let s := ShortCone.step f large P b
    let R := 4*p*H+H
    let t := out.rayCoords i s.i/(f.d:ℚ)
    Fits R (out.rayCoords i j) ∧ Fits (R+H) t ∧ Fits (H+(R+H)) ((s.W j:ℚ)*t) ∧
      Fits (R+(H+(R+H))+1) (liftCoords (out.rayCoords i) s.W s.i f.d j) := by
  let s := ShortCone.step f large P b
  have dh := (modulus_le S v).trans height
  have coord := return_coordinate out (s.smaller.le.trans dh) i
  have div := Fits.quotient (coord s.i) (cast_fits dh)
  have prod := Fits.product (cast_fits ((s.bounded j).trans dh)) div
  refine ⟨coord j,div,prod,?_⟩
  apply Fits.addends _ prod
  change Fits (4*p*H+H) (if j=s.i then 0 else out.rayCoords i j)
  by_cases eq : j=s.i
  · simp only [eq,if_pos rfl]
    exact_mod_cast (cast_fits (Nat.zero_le (2^(4*p*H+H))))
  · simpa only [if_neg eq] using coord j

/-- The exponent uses the number of initial columns and the bit bound for the
initial lattice index. The original edge capacities do not enter it. -/
theorem ray_coordinate (S : Start G c l p) {H : ℕ} (height : S.f.d ≤ 2^H)
    (i j : Fin p) : Fits (4*p*H+H) (S.run.rayCoords i j) :=
  return_coordinate S.run height i j

private theorem column_fits (r : Ray G) (e : Fin G.nE) : Fits 1 (r.column e : ℚ) := by
  cases r with
  | path route => by_cases h : route.uses e = true <;> norm_num [Ray.column,h,Fits]
  | slack j => by_cases h : j=e <;> norm_num [Ray.column,h,Fits]

/-- This includes every prefix and suffix in the sum of physical edge contributions. -/
theorem partial_edge_sum (S : Start G c l p) {H : ℕ} (height : S.f.d ≤ 2^H)
    (i : Fin p) (e : Fin G.nE) (part : Pool G) (sub : part.Sublist (S.rows i)) :
    Fits ((4*p*H+H+2)*p) (represented part e) := by
  have bound (z : Ray G × ℚ) (hz : z ∈ part) :
      Fits (4*p*H+H+1) (z.2 * (z.1.column e : ℚ)) := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (sub.subset hz : z ∈ S.rows i)
    exact Fits.product (ray_coordinate S height i j) (column_fits _ _)
  have len : part.length ≤ p := by simpa [Start.rows] using sub.length_le
  exact Fits.widen (Fits.listSum part _ _ bound) (Nat.mul_le_mul_left _ len)

/-- Fractional prices and arbitrarily large integer capacities are allowed in the
actual checked call that constructs the starting frame. -/
theorem prepared_generator_bits (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (a : CapacityReduction.Fractional G) (ok : a.check c = true)
    (i j : Fin G.nE) (e : Fin G.nE) :
    let S := (SparseCapacityReduction.prepareCone c even a ok).setup.value
    let H := G.nE*(1+Nat.clog 2 G.nE)
    Fits (4*G.nE*H+H) (S.run.rayCoords i j) ∧
      ∀ part : Pool G, part.Sublist (S.rows i) →
        Fits ((4*G.nE*H+H+2)*G.nE) (represented part e) := by
  let S := (SparseCapacityReduction.prepareCone c even a ok).setup.value
  have height : S.f.d ≤ 2^(G.nE*(1+Nat.clog 2 G.nE)) :=
    CapacityReduction.frameReport_modulus c even a ok
  exact ⟨ray_coordinate S height i j,partial_edge_sum S height i e⟩

/-- The explicit capacity and graph exponents at the entry point used by the
checked large-capacity reduction, for every coordinate at every pivot. -/
theorem prepared_pivot_target (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (a : CapacityReduction.Fractional G) (ok : a.check c = true)
    {B : ℕ} (cap : ∀e, c e ≤ 2^B) {f b P}
    (v : Visit (SparseCapacityReduction.prepareCone c even a ok).setup.value f b P) (j : Fin G.nE) :
    (b j).den ∣ f.d ∧ Fits (B + G.nE*(1+Nat.clog 2 G.nE)) (b j) :=
  pivot_target _ v cap (CapacityReduction.frameReport_modulus c even a ok) j

private theorem commonDen_sublist {xs ys : List (Route G × ℚ)} (sub : xs.Sublist ys) :
    commonDen xs ∣ commonDen ys := by
  induction sub with
  | slnil => exact dvd_refl _
  | cons a _ ih => exact ih.trans (Nat.dvd_lcm_right _ _)
  | cons₂ a _ ih =>
    exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (ih.trans (Nat.dvd_lcm_right _ _))

/-- At a recursive LCM step the implementation multiplies before dividing by
the GCD. This bounds that actual temporary as well as both Euclidean inputs. -/
theorem reserve_lcm_product (S : Start G c l p) {H : ℕ} (height : S.f.d ≤ 2^H)
    (w : WeightedPiece S) (a : Route G × ℚ) (xs : List (Route G × ℚ))
    (sub : (a::xs).Sublist (rationalStock w.piece.rays)) :
    a.2.den ≤ 2^H ∧ (denReport xs).den ≤ 2^H ∧
      a.2.den*(denReport xs).den ≤ 2^(H+H) := by
  have all : w.piece.den ∣ S.f.d := by
    rw [w.piece_eq]
    exact S.generator_den_dvd w.index w.positive
  have thisList : commonDen (a::xs) ∣ S.f.d := (commonDen_sublist sub).trans all
  have first := (Nat.le_of_dvd S.f.positive
    ((Nat.dvd_lcm_left a.2.den (commonDen xs)).trans thisList)).trans height
  have rest := (Nat.le_of_dvd S.f.positive
    ((Nat.dvd_lcm_right a.2.den (commonDen xs)).trans thisList)).trans height
  rw [(denReport xs).exactDen,pow_add]
  exact ⟨first,rest,Nat.mul_le_mul first rest⟩

private theorem mem_path {xs : Pool G} (a : Route G × ℚ) (h : a ∈ rationalStock xs) :
    (Ray.path a.1,a.2) ∈ xs := by
  induction xs with
  | nil => simp [rationalStock] at h
  | cons head xs ih =>
    obtain ⟨r,q⟩ := head
    cases r with
    | path r =>
      rcases List.mem_cons.mp h with eq | tail
      · subst a; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tail)
    | slack _ => exact List.mem_cons_of_mem _ (ih h)

/-- The integers actually formed by `splitPaths` for every generator path:
the units on the common grid, their quotient and remainder, and the units
reserved on the output grid of size `k`. -/
theorem reserve_path_units (S : Start G c l p) {H : ℕ} (height : S.f.d ≤ 2^H)
    (w : WeightedPiece S) (k : ℕ) (a : Route G × ℚ) (row : a ∈ rationalStock w.piece.rays) :
    let D := (denReport (rationalStock w.piece.rays)).den
    let units := a.2.num.natAbs*(D/a.2.den)
    units ≤ 2^(4*p*H+H+H) ∧ units/D ≤ 2^(4*p*H+H+H) ∧
      units%D < 2^H ∧ k*(units/D) ≤ k*2^(4*p*H+H+H) := by
  have member := mem_path a row
  rw [w.piece_eq] at member
  change (Ray.path a.1,a.2) ∈ S.rows w.index at member
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp member
  have coord : S.run.rayCoords w.index j = a.2 := congrArg Prod.snd eq
  have fit := ray_coordinate S height w.index j
  rw [coord] at fit
  have mag : a.2.num.natAbs ≤ 2^(4*p*H+H) := by
    have im := fit.1
    rw [←Int.natCast_natAbs] at im
    exact_mod_cast im
  have den : w.piece.den ≤ 2^H := by
    rw [w.piece_eq]
    exact (Nat.le_of_dvd S.f.positive (S.generator_den_dvd w.index w.positive)).trans height
  let D := (denReport (rationalStock w.piece.rays)).den
  have de : D = w.piece.den := (denReport _).exactDen
  have dpos : 0<D := de ▸ commonDen_pos _
  have dh : D ≤ 2^H := de ▸ den
  have unit : a.2.num.natAbs*(D/a.2.den) ≤ 2^(4*p*H+H+H) := by
    rw [pow_add]
    exact Nat.mul_le_mul mag ((Nat.div_le_self _ _).trans dh)
  have whole := (Nat.div_le_self (a.2.num.natAbs*(D/a.2.den)) D).trans unit
  exact ⟨unit,whole,(Nat.mod_lt _ dpos).trans_le dh,Nat.mul_le_mul_left k whole⟩

/-- Recombining selected integral multiplicities never exceeds the original
input capacity of that edge, even for capacities given with many binary digits. -/
theorem partial_recombination (S : Start G c l p) (I : Finset (Fin p)) (e : Fin G.nE) :
    ∑ i ∈ I, FrameSolver.copies S i * S.capacity i e ≤ c e := by
  have total : ∑ i, FrameSolver.copies S i * S.capacity i e = c e := by
    have eq := S.recombine e
    simp_rw [←FrameSolver.copies_eq] at eq
    exact_mod_cast eq
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun _ _ _ => Nat.zero_le _)).trans total.le

end Multiflow.DoubleClique.CapacityDecompositionBits
