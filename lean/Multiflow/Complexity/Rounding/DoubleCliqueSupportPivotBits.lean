import Multiflow.Complexity.Registers.DoubleCliqueSupportTableBits
import Multiflow.Complexity.Rounding.DoubleCliqueRepairStateBits

/-! Minimum-ratio pivots performed when the compact solution is reduced
to an independent support. Rewriting the step with the attained ratio
shows that the old common denominator occurs only once. -/
namespace Multiflow.DoubleClique.SupportPivotBits

open Multiflow.AlgorithmArithmetic.InitialBox
open Multiflow.AlgorithmArithmetic.InitialBox.Physical
open Multiflow.AlgorithmArithmetic.InitialBox.Physical.SupportElimination
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open RepairStateBits (Bound)
open SupportReduction (ratioWork)
open private augmented nonzeroRow from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialDependence
open private Qrows Qrow from Multiflow.Complexity.Registers.DoubleCliqueSupportTableBits
open private sys rows row from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisWeights
open private positivePivot from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSupport
open private times plus from Multiflow.Complexity.Rounding.DoubleCliqueRepairStateBits

variable {n E : ℕ}

private def augZ (C : KernelSnap.ZMatrix E n) (x : Vec n) : List (Fin n → ℤ) :=
  List.ofFn C ++ (((List.finRange n).filter fun i => decide (x i = 0)).map fun i => Pi.single i 1)

private theorem aug_cast (C : KernelSnap.ZMatrix E n) (x : Vec n) :
    augmented (rows C) x = Qrows (augZ C x) := by
  unfold augmented augZ rows row Qrows Qrow
  simp only [List.map_append,List.map_map,List.map_ofFn]
  congr 1
  · rw [List.finRange, List.map_ofFn]
    rfl
  · congr 1
    funext i j
    by_cases h : j=i <;> simp [Pi.single_apply,Function.comp_def,h,eq_comm]

private theorem aug_size (C : KernelSnap.ZMatrix E n) (x : Vec n) : (augZ C x).length ≤ E+n := by
  simp only [augZ,List.length_append,List.length_ofFn,List.length_map]
  exact Nat.add_le_add_left (by simpa using (List.length_filter_le
    (p := fun i => decide (x i = 0)) (l := List.finRange n))) _

private theorem aug_unit (C : KernelSnap.ZMatrix E n) (unit : ∀ i j, |C i j|≤1)
    (x : Vec n) : ∀ z ∈ augZ C x, ∀ j, |z j| ≤ 1 := by
  intro z hz j
  rcases List.mem_append.mp hz with old | pin
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp old
    exact unit _ _
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp pin
    by_cases h : j=i <;> simp [Pi.single_apply,h,eq_comm]

def directionBits (E n : ℕ) := SupportTableBits.tableBits (E+n) n

theorem direction_fits (C : KernelSnap.ZMatrix E n) (unit : ∀ i j, |C i j|≤1)
    (x w : Vec n) (found : findDependency (rows C) x = some w) (j : Fin n) :
    Fits (directionBits E n) (w j) := by
  let T := table (augmented (rows C) x)
  change (nonzeroRow T).map (fun i => T i) = some w at found
  cases hi : nonzeroRow T with
  | none => simp [hi] at found
  | some i =>
    have eq : T i = w := by simpa [hi] using found
    rw [←eq]
    change Fits _ (table (augmented (rows C) x) i j)
    rw [aug_cast]
    apply (SupportTableBits.table_fits _ (aug_unit C unit x) i j).widen
    unfold directionBits SupportTableBits.tableBits CompactRecoveryBits.weightBits
    have len := aug_size C x
    exact Nat.mul_le_mul_right _ (by omega)

theorem search_trace (C : KernelSnap.ZMatrix E n) (unit : ∀ i j, |C i j|≤1) (x : Vec n) :
    SupportTableBits.During (augZ C x) (SupportTableBits.stepBits (E+n) n) :=
  SupportTableBits.during _ (aug_unit C unit x) _ (aug_size C x)

private theorem attained (S : SupportReduction.System n) (x w : Vec n) (hx : S.feasible x)
    (nn : ∀ i, 0 ≤ x i) (hw : S.null w) (inc : Included w x) (nz : Nonzero w) :
    ∃ p : Fin n, w p ≠ 0 ∧
      (SupportReduction.supportPivotWithWork S x w hx nn hw inc nz).value.point =
        fun i => x i - (x p) * (w i / w p) := by
  unfold SupportReduction.supportPivotWithWork
  dsimp only
  split
  · rename_i h
    have pos : ∃ i, 0 < w i := by simpa using h
    let q := ratioWork x w pos
    obtain ⟨p,hp,eq⟩ := q.attained
    refine ⟨p,hp.ne',?_⟩
    funext i
    change coordinates (Vector.ofFn _) i = _
    simp only [coordinates,Fin.getElem_fin,Vector.getElem_ofFn]
    change x i - q.value*w i = _
    rw [←eq]
    ring
  · rename_i h
    let v := coordinates (Vector.ofFn (fun i => -w i))
    have orient (i) : v i = -w i := by simp [v,coordinates]
    have pos : ∃ i,0<v i := by
      obtain ⟨i,hn⟩ := nz
      have neg : ¬∃ i,0<w i := by simpa using h
      exact ⟨i,(orient i) ▸ neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (fun pp => neg ⟨i,pp⟩)) hn)⟩
    let q := ratioWork x v pos
    obtain ⟨p,hp,eq⟩ := q.attained
    refine ⟨p,fun z => hp.ne' (by simp [orient,z]),?_⟩
    funext i
    change coordinates (Vector.ofFn _) i = _
    simp only [coordinates,Fin.getElem_fin,Vector.getElem_ofFn]
    change x i - q.value*(-w i) = _
    rw [←eq,orient]
    ring

def denStep (E n : ℕ) := n*(2*directionBits E n)
def magStep (E n : ℕ) := 2*directionBits E n + 1

theorem pivot_bound (C : KernelSnap.ZMatrix E n) (unit : ∀ i j, |C i j|≤1)
    (b : Fin E → ℕ) (x w : Vec n) (hx : (sys C b).feasible x) (nn : ∀ i,0≤x i)
    (found : (sys C b).find x = some w) (D A : ℕ) (old : Bound D A x) :
    let good := (sys C b).some_spec found
    let y := (SupportReduction.supportPivotWithWork _ x w hx nn good.1 good.2.1 good.2.2).value.point
    ∃ U : ℕ, 0<U ∧ U≤2^denStep E n ∧ Bound (D*U) (A+magStep E n) y := by
  dsimp only
  let S := sys C b
  have g := S.some_spec found
  obtain ⟨p,_,eq⟩ := attained S x w hx nn g.1 g.2.1 g.2.2
  have ratio (i) : Fits (2*directionBits E n) (w i / w p) := by
    simpa only [two_mul] using Fits.quotient (direction_fits C unit x w found i) (direction_fits C unit x w found p)
  obtain ⟨U,upos,size,fr⟩ := RepairStateBits.common_of_fits ratio
  refine ⟨U,upos,size,?_⟩
  rw [eq]
  constructor
  · intro i
    rw [sub_eq_add_neg]
    apply plus ((old.common i).trans (dvd_mul_right D U))
    simpa using times (old.common p) (fr.common i)
  · intro i
    let L := 2*directionBits E n
    have cross : |x p*(w i/w p)| ≤ (2:ℚ)^(A+L) := by
      rw [abs_mul,pow_add]
      exact mul_le_mul (old.magnitude p) (fr.magnitude i) (abs_nonneg _) (by positivity)
    have left : |x i| ≤ (2:ℚ)^(A+L) := (old.magnitude i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    change |x i-x p*(w i/w p)| ≤ (2:ℚ)^(A+(L+1))
    rw [←Nat.add_assoc,pow_succ]
    linarith only [abs_sub (x i) (x p*(w i/w p)),left,cross]


/-- Points reached by the same direction search and minimum-ratio pivot
as the support serializer. The index counts its successful pivots. -/
inductive Visits (C : KernelSnap.ZMatrix E n) (b : Fin E → ℕ) (x₀ : Vec n) : ℕ → Vec n → Prop
  | start : Visits C b x₀ 0 x₀
  | next {t x w} (before : Visits C b x₀ t x) (hx : (sys C b).feasible x)
      (nn : ∀ i,0≤x i) (found : (sys C b).find x = some w) :
      Visits C b x₀ (t+1) (SupportReduction.supportPivotWithWork _ x w hx nn
        ((sys C b).some_spec found).1 ((sys C b).some_spec found).2.1 ((sys C b).some_spec found).2.2).value.point

theorem visited_stored (C : KernelSnap.ZMatrix E n) (unit : ∀ i j, |C i j|≤1)
    (b : Fin E → ℕ) (x₀ : Vec n) (B A : ℕ)
    (start : ∃ D : ℕ, 0<D ∧ D≤2^B ∧ Bound D A x₀) {t x} (v : Visits C b x₀ t x) :
    t+(activeColumns x).card ≤ (activeColumns x₀).card ∧
      ∃ D : ℕ, 0<D ∧ D≤2^(B+t*denStep E n) ∧ Bound D (A+t*magStep E n) x := by
  induction v with
  | start => simpa using start
  | @next t x w prev hx nn found ih =>
    obtain ⟨hN,D,dpos,dh,hx0⟩ := ih
    obtain ⟨U,upos,ub,hy⟩ := pivot_bound C unit b x w hx nn found D _ hx0
    have g := (sys C b).some_spec found
    have drop := (SupportReduction.supportPivotWithWork _ x w hx nn g.1 g.2.1 g.2.2).value.drop
    refine ⟨by omega,D*U,Nat.mul_pos dpos upos,?_,?_⟩
    · simpa only [←pow_add,Nat.succ_mul,Nat.add_assoc] using Nat.mul_le_mul dh ub
    · simpa only [Nat.succ_mul,Nat.add_assoc] using hy

/-- The result of the metered recursive driver is one of the bounded
prefixes, after exactly the pivot count stored in the actual output. -/
theorem result_visited (C : KernelSnap.ZMatrix E n) (b : Fin E → ℕ) (cap : ℕ)
    (find : (x : Vec n) → Multiflow.AlgorithmArithmeticCG.BoundedWork (Option (Vec n)) cap)
    (agree : ∀ x,(find x).value = (sys C b).find x) (x₀ : Vec n) (t : ℕ) (x : Vec n)
    (hx : (sys C b).feasible x) (nn : ∀ i,0≤x i) (visit : Visits C b x₀ t x) :
    let r := (SupportReduction.reduceWithWork (sys C b) cap find agree x hx nn).value
    Visits C b x₀ (t+r.pivots) r.point := by
  rw [SupportReduction.reduceWithWork]
  dsimp only
  split
  · exact visit
  · rename_i w eq
    have found := (agree x).symm.trans eq
    have g := (sys C b).some_spec found
    let p := (SupportReduction.supportPivotWithWork (sys C b) x w hx nn g.1 g.2.1 g.2.2).value
    have h := result_visited C b cap find agree x₀ (t+1) p.point p.affine p.nonnegative
      (Visits.next visit hx nn found)
    simpa only [Nat.add_assoc,Nat.add_comm 1] using h
termination_by (activeColumns x).card
decreasing_by exact p.drop

/-- Every division evaluated in the minimum-ratio scan and every
multiply/subtract evaluated for either orientation of its chosen row. -/
theorem ratio_operands (C : KernelSnap.ZMatrix E n) (unit : ∀ i j, |C i j|≤1)
    (b : Fin E → ℕ) (x₀ : Vec n) (B A : ℕ)
    (start : ∃ D : ℕ,0<D ∧ D≤2^B ∧ Bound D A x₀) {t x} (v : Visits C b x₀ t x)
    (w : Vec n) (found : (sys C b).find x = some w) (p i : Fin n) :
    let L := directionBits E n
    let H := (A+n*magStep E n)+(B+n*denStep E n)
    let F := 2*(H+2*L)+1
    Fits F (x p/w p) ∧ Fits F (x p/(-w p)) ∧ Fits F ((x p/w p)*w i) ∧
      Fits F ((x p/(-w p))*(-w i)) ∧ Fits F (x i-(x p/w p)*w i) := by
  obtain ⟨ht,D,pos,small,hx⟩ := visited_stored C unit b x₀ B A start v
  have width : (activeColumns x₀).card ≤ n := by simpa using (activeColumns x₀).card_le_univ
  have nt : t ≤ n := by omega
  let H := (A+n*magStep E n)+(B+n*denStep E n)
  let L := directionBits E n
  have coord (j) : Fits H (x j) := (hx.fits pos small j).widen (by dsimp [H]; gcongr)
  have dir (j) : Fits L (w j) := direction_fits C unit x w found j
  have negdir (j) : Fits L (- w j) := (dir j).opposite
  have u := Fits.quotient (coord p) (dir p)
  have negu := Fits.quotient (coord p) (negdir p)
  have prod := Fits.product u (dir i)
  have negprod := Fits.product negu (negdir i)
  have sub := Fits.addends (coord i) prod.opposite
  dsimp only
  refine ⟨u.widen (by omega),negu.widen (by omega),prod.widen (by omega),negprod.widen (by omega),?_⟩
  simpa only [sub_eq_add_neg] using sub.widen (b:=2*(H+2*L)+1) (by omega)

end Multiflow.DoubleClique.SupportPivotBits
