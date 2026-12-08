import Multiflow.Optimization.SupportReduction.DoubleCliqueTightBasisSolve
import Multiflow.Algorithm.Certificates.DoubleCliqueLengthCheckComplete
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorCore
import Multiflow.Algorithm.Certificates.DoubleCliqueCertifiedValue

/-! Serialize a tight physical basis and a pinned label as an answer accepted
by the integer primal/dual checker. The rows retain their original physical
edge sequences and zero multiplicities are omitted before serialization. -/
namespace Multiflow.DoubleClique.BasisAnswer
open CapacityRays TightBasisSolve GeneratorAssembly Island Island.EdgePriceQuery OutputCheck
open private weight_eq from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorCore
variable {n m : ℕ} {G : Network n m}

private def denominator (xs : List (Route G × ℚ)) := (xs.map fun x => x.2.den).prod

private theorem denominator_pos (xs : List (Route G × ℚ)) : 0 < denominator xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih => exact Nat.mul_pos x.2.den_pos ih

private theorem divides (xs : List (Route G × ℚ)) {x : Route G × ℚ} (h : x ∈ xs) :
    x.2.den ∣ denominator xs := by
  induction xs with
  | nil => simp at h
  | cons y xs ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih tail) _

private def scaled (d : ℕ) (xs : List (Route G × ℚ)) : Counts G :=
  xs.map fun x => (x.1,x.2.num.natAbs * (d / x.2.den))

private def positive (ps : Counts G) := ps.filter fun p => 0 < p.2

private theorem positive_spec (ps : Counts G) :
    (∀ p ∈ positive ps, 0 < p.2) ∧
    (∀ e, RawPaths.loadUnits (positive ps) e = RawPaths.loadUnits ps e) ∧
    RawPaths.rewardUnits (positive ps) = RawPaths.rewardUnits ps := by
  refine ⟨fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,?_⟩
  induction ps with
  | nil => exact ⟨fun _ => rfl,rfl⟩
  | cons p ps ih =>
    by_cases ok : 0 < p.2
    · simp [positive,ok,RawPaths.loadUnits,RawPaths.rewardUnits] at ih ⊢
      exact ih
    · have zero := Nat.eq_zero_of_not_pos ok
      simpa [positive,zero,RawPaths.loadUnits,RawPaths.rewardUnits] using ih

/-- Form the common denominator with one multiplication per rational row,
then convert each multiplicity by exact division and multiplication. -/
def ofCounts (c : Fin G.nE → ℕ) (f : Pinned G) (d : ℕ) (ps : Counts G) : Answer G :=
  ⟨bill c f,d,(positive ps).map RawPaths.render,2,edgeLength f⟩

def answer {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c) (f : Pinned G) : Answer G :=
  let xs := rationalStock s.pool
  let d := denominator xs
  ofCounts c f d (scaled d xs)

/-- Share the primal/dual checks for any exact integer representation of
the nonnegative path weights, with a positive common denominator. -/
theorem ofCounts_check (c : Fin G.nE → ℕ) (f : Pinned G) (d : ℕ) (ps : Counts G)
    (pos : 0 < d) (feasible : Feasible G c (interpret d ps))
    (eqn : value (interpret d ps) = dualCost G c (lengthOf (G := G) f.val)) :
    (ofCounts c f d ps).check c = true := by
  have adm := pinned_admissible f.val f.property
  obtain ⟨allpos,loads,reward⟩ := positive_spec ps
  have parse := RawPaths.parse_of_render (positive ps) allpos
  have cap : RawPaths.checkCapacity c d (positive ps) = true := by
    apply decide_eq_true
    refine ⟨pos,fun e => ?_⟩
    have h := feasible.2 e
    rw [RawPaths.load_interpret,div_le_iff₀ (by exact_mod_cast pos : 0 < (d:ℝ)),mul_comm] at h
    rw [loads]
    exact_mod_cast h
  have numerator_eq : numerator G c (edgeLength f) = bill c f := by
    simp only [numerator,bill,Nat.mul_comm]
  have obj : RawPaths.rewardUnits (positive ps) * 2 = numerator G c (edgeLength f) * d := by
    rw [reward,numerator_eq]
    have val : (bill c f : ℝ) = 2 * ((RawPaths.rewardUnits ps : ℝ)/d) := by
      rw [bill_cast,←RawPaths.value_interpret,eqn]
      rfl
    have h := (eq_div_iff (by exact_mod_cast pos.ne' : (d:ℝ) ≠ 0)).mp
      (show (bill c f : ℝ) = (2*(RawPaths.rewardUnits ps : ℝ))/d by rwa [mul_div_assoc])
    rw [Nat.mul_comm _ 2]
    exact_mod_cast h.symm
  have lengths := checkLengths_complete (G := G) 2 (by decide) (edgeLength f) adm
  change (OutputCheck.check G c d ((positive ps).map RawPaths.render) 2 (edgeLength f) &&
    decide (bill c f * 2 = 2 * numerator G c (edgeLength f))) = true
  simp [OutputCheck.check,parse,cap,obj,lengths,numerator_eq,Nat.mul_comm]

/-- The raw rows, capacity checker, distance checker, objective equality and
doubled-value check all pass on the original network. -/
theorem answer_check {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c) (f : Pinned G)
    (tight : ∀ r ∈ rs, r.Tight (lengthOf (G := G) f.val)) : (answer s f).check c = true := by
  let xs := rationalStock s.pool
  let d := denominator xs
  let ps := scaled d xs
  have pos : 0 < d := denominator_pos xs
  have nn : ∀ z ∈ xs, 0 ≤ z.2 := by
    intro z hz
    have h := stock_nonnegative s.pool s.pool_spec.2.1 (z.1,(z.2:ℝ)) (List.mem_map.mpr ⟨z,hz,rfl⟩)
    change (0:ℝ) ≤ (z.2:ℝ) at h
    exact_mod_cast h
  have same : interpret d ps = stock s.pool := by
    change (scaled d xs).map _ = xs.map _
    simp only [scaled,List.map_map]
    apply List.map_congr_left
    intro z hz
    exact Prod.ext rfl (weight_eq _ _ pos (nn z hz) (divides xs hz))
  have adm := pinned_admissible f.val f.property
  obtain ⟨_,opt,eqn⟩ := s.physical _ adm tight
  rw [←same] at opt eqn
  exact ofCounts_check c f d ps pos opt.1 eqn

theorem answer_size {rs : List (Ray G)} {c : Fin G.nE → ℕ} (s : Solution rs c) (f : Pinned G) :
    (answer s f).paths.length ≤ rs.length := by
  have same := congrArg List.length s.pool_spec.1
  have h := List.length_filter_le (fun p : Route G × ℕ => decide (0 < p.2))
    (scaled (denominator (rationalStock s.pool)) (rationalStock s.pool))
  simpa [answer,ofCounts,positive,scaled] using
    h.trans ((by simpa [scaled] using stock_count s.pool : (scaled _ _).length ≤ s.pool.length).trans_eq
      (by simpa using same))

end Multiflow.DoubleClique.BasisAnswer
