import Mathlib.Algebra.BigOperators.Field
import Multiflow.Algorithm.PathRecovery.DoubleCliqueGridAuxPrep

/-! One supplied positive denominator is shared by all integer coordinate
flows. Peeling, deleting private-leaf rows, and recovering physical paths
pass the integral multiplicities straight through to the caller. -/
namespace Multiflow.DoubleClique.GridProjection
open GeneratorAssembly RawPaths LeakDecomposition OptimizedPricing
open private pay_cast from Multiflow.Existence.Reassembly.DoubleCliqueLeakDecomposition
open private outputRows outputRow output_load price_rows pay used axisPrice axis_leaf from
  Multiflow.Existence.Reassembly.DoubleCliqueLeakProjection

variable {n m : ℕ} {G : Network n m}

/-- Preparation and reverse peeling of the same cached signed edge table. -/
def rawWithWork (G : Network n m) (J : Fin G.nE → ℤ) :
    LineFlow.SignedPeeling (augment G) (extend G J) (16*(1+(augment G).nE+(augment G).nV)^2) × ℕ :=
  let setup := GridAuxPrep.prepare G J
  let read (a : Fin (G.nE+G.nV)) := setup.value[a.val]
  have eq : read = extend G J := funext (GridAuxPrep.prepare_get G J)
  let run := ReverseSupport.decompose (augment G) read (eq.symm ▸ conserved G J)
  (eq ▸ run,setup.ops + GridAuxPrep.directedSetup G)

private def raw (G : Network n m) (J : Fin G.nE → ℤ) := (rawWithWork G J).1

private def keep (a : Route (augment G) × ℕ) : Option (Route G × ℕ) :=
  (LeakProjection.read a.1).map (fun r => (r,a.2))

/-- Original physical routes with positive integer multiplicities. -/
def axisRows (G : Network n m) (J : Fin G.nE → ℤ) : Counts G := (raw G J).val.filterMap keep

/-- Return the search counter from the very same peeling pass. -/
def axisReport (G : Network n m) (J : Fin G.nE → ℤ) : Counts G × ℕ :=
  let run := raw G J
  (run.val.filterMap keep,run.searchOps)

theorem axisReport_spec (G : Network n m) (J : Fin G.nE → ℤ) :
    (axisReport G J).1 = axisRows G J ∧ (axisReport G J).2 ≤
      (G.nE+G.nV+1)*(16*(1+G.nE+3*G.nV)^2) := by
  refine ⟨rfl,?_⟩
  have h := (raw G J).search_cost.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (raw G J).property.2.2.1 1))
  change (raw G J).searchOps ≤ _
  convert h using 1
  change _ = (G.nE+G.nV+1)*(16*(1+(G.nE+G.nV)+(G.nV+G.nV))^2)
  ring

private def asRat {a b : ℕ} {H : Network a b} (xs : Counts H) :
    List (Route H × ℚ) := xs.map fun v => (v.1,(v.2:ℚ))

private theorem keep_commutes (xs : Counts (augment G)) :
    asRat (xs.filterMap keep) = outputRows (asRat xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : LeakProjection.read a.1 <;> simp [keep,asRat,outputRows,outputRow,h] at ih ⊢ <;> exact ih

private theorem asRat_nn {a b : ℕ} {H : Network a b} (xs : Counts H) :
    ∀ r ∈ asRat xs, 0 ≤ r.2 := by
  intro r hr
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
  exact Nat.cast_nonneg _

private theorem asRat_load {a b : ℕ} {H : Network a b} (xs : Counts H) (e : Fin H.nE) :
    ((asRat xs).map (fun r => CoordinateStock.use r e)).sum = (loadUnits xs e : ℚ) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases hit : a.1.uses e <;> simp [asRat,CoordinateStock.use,loadUnits,hit] at ih ⊢ <;> exact ih

private theorem asRat_reward (xs : Counts G) :
    ((asRat xs).map CoordinateStock.reward).sum = (rewardUnits xs : ℚ) := by
  simp [asRat,CoordinateStock.reward,rewardUnits,List.map_map,Function.comp_def,Nat.cast_list_sum]

private theorem raw_load (G : Network n m) (J : Fin G.nE → ℤ) (e : Fin (G.nE+G.nV)) :
    ((asRat (raw G J).val).map (fun r => CoordinateStock.use r e)).sum ≤
      |((extend G J e : ℤ) : ℚ)| := by
  rw [asRat_load]
  have h := (raw G J).property.1 e
  rw [load_interpret] at h
  simp only [Nat.cast_one,div_one] at h
  exact_mod_cast h

theorem axisRows_load (G : Network n m) (J : Fin G.nE → ℤ) (e : Fin G.nE) :
    (loadUnits (axisRows G J) e : ℚ) ≤ |(J e : ℚ)| := by
  rw [← asRat_load,axisRows,keep_commutes]
  apply (output_load _ e (asRat_nn _)).trans
  simpa [CoordinateStock.use,extend_physical] using raw_load G J (physicalEdge G e)

theorem axisRows_positive (G : Network n m) (J : Fin G.nE → ℤ) :
    ∀ r ∈ axisRows G J, 0 < r.2 := by
  intro r hr
  obtain ⟨a,ha,keepEq⟩ := List.mem_filterMap.mp hr
  obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp keepEq
  exact (raw G J).property.2.2.2 a ha

theorem axisRows_length (G : Network n m) (J : Fin G.nE → ℤ) :
    (axisRows G J).length ≤ G.nE + G.nV :=
  (List.length_filterMap_le _ _).trans (raw G J).property.2.2.1

private theorem raw_endpoint (G : Network n m) (J : Fin G.nE → ℤ) (i : Coordinate n m) :
    ((asRat (raw G J).val).map (pay i)).sum = ∑ e,
      ((startPotential G i (G.edge e).2 : ℚ) - startPotential G i (G.edge e).1)*(J e : ℚ) := by
  let xs := (raw G J).val
  let p := axisPrice G i
  let H := augment G
  let z := extend G J
  have h := (raw G J).property.2.1 (fun v => (p v : ℝ))
  change _ = ((interpret 1 xs).map fun a => ((p (H.terminal a.1.dst) : ℝ) -
    (p (H.terminal a.1.src) : ℝ))*a.2).sum at h
  rw [←pay_cast xs p] at h
  have eq : ((asRat xs).map (pay i)).sum =
      ∑ e, (p (H.edge e).2 - p (H.edge e).1) * (z e : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [asRat,pay,List.map_map,Function.comp_def,p,H,z,Rat.cast_sum,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_intCast,LineFlow.gradient] using h.symm
  rw [eq]
  change (∑ e : Fin (G.nE+G.nV), (p ((augment G).edge e).2 - p ((augment G).edge e).1) *
    ((extend G J e : ℤ) : ℚ)) = _
  rw [←finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  change (∑ e, (p (((augment G).edge (physicalEdge G e)).2)-p (((augment G).edge (physicalEdge G e)).1)) *
      ((extend G J (physicalEdge G e) : ℤ) : ℚ)) +
    (∑ v, (p (((augment G).edge (leafEdge G v)).2)-p (((augment G).edge (leafEdge G v)).1)) *
      ((extend G J (leafEdge G v) : ℤ) : ℚ)) = _
  have phys (v) : p (physicalVertex G v) = (startPotential G i v : ℚ) := by
    unfold p axisPrice physicalVertex
    rw [Equiv.symm_apply_apply]
  have leaf (v) : p (leafVertex G v) = 0 := axis_leaf i v
  simp only [physical_edge,leaf_edge,phys,leaf,extend_physical,extend_leaf]
  suffices (∑ v, (0 - (startPotential G i v : ℚ)) * ((if SparseNewton.fixed G v then 0
      else imbalance G J v : ℤ) : ℚ)) = 0 by rw [this,add_zero]
  apply Finset.sum_eq_zero
  intro v _
  by_cases yes : ∃ t, G.terminal t = v
  · simp [SparseNewton.fixed,yes]
  · have low : startPotential G i v = 0 :=
      Finset.sum_eq_zero fun t _ => if_neg (fun ht => yes ⟨t,ht⟩)
    simp [low]

private theorem units_payoff (G : Network n m) (J : Fin G.nE → ℤ) (i : Coordinate n m) :
    (∑ e, ((startPotential G i (G.edge e).2 : ℚ) - startPotential G i (G.edge e).1)*(J e : ℚ)) ≤
      (rewardUnits (axisRows G J) : ℚ) + ∑ v,
        (if SparseNewton.fixed G v then 0 else |((imbalance G J v : ℤ) : ℚ)|) := by
  rw [←raw_endpoint,←asRat_reward,axisRows,keep_commutes]
  apply (price_rows i _ (asRat_nn _)).trans
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro v _
  have h := raw_load G J (leafEdge G v)
  rw [extend_leaf] at h
  simpa only [used,CoordinateStock.use,apply_ite Int.cast,Int.cast_zero,apply_ite abs,abs_zero] using h

private theorem div_imbalance (G : Network n m) (J : Fin G.nE → ℤ) (K : ℕ) (v : Fin G.nV) :
    imbalance G (fun e => (J e : ℚ)/K) v = ((imbalance G J v : ℤ) : ℚ)/K := by
  simp only [imbalance,Int.cast_sum,Int.cast_mul,Int.cast_sub,apply_ite Int.cast,Int.cast_one,
    Int.cast_zero,Finset.sum_div,mul_div_assoc]

theorem axisRows_spec (G : Network n m) (J : Fin G.nE → ℤ) (i : Coordinate n m) (K : ℕ)
    (hK : 0 < K) :
    let rs := axisRows G J
    (∀ a ∈ rs, 0 < a.2) ∧ rs.length ≤ G.nE + G.nV ∧
      (∀ e, (loadUnits rs e : ℚ)/K ≤ |(J e : ℚ)/K|) ∧
      (∑ e, ((startPotential G i (G.edge e).2 : ℚ) - startPotential G i (G.edge e).1) *
        ((J e : ℚ)/K)) ≤ (rewardUnits rs : ℚ)/K +
          ∑ v, (if SparseNewton.fixed G v then 0 else
            |imbalance G (fun e => (J e : ℚ)/K) v|) := by
  have pos : 0 ≤ (K : ℚ) := by exact_mod_cast hK.le
  refine ⟨axisRows_positive G J,axisRows_length G J,?_,?_⟩
  · intro e
    rw [abs_div,abs_of_nonneg pos]
    exact div_le_div_of_nonneg_right (axisRows_load G J e) pos
  · have h := div_le_div_of_nonneg_right (units_payoff G J i) pos
    simp only [Finset.sum_div,add_div,mul_div_assoc] at h
    simp only [div_imbalance,abs_div,abs_of_nonneg pos]
    convert h using 2
    apply Finset.sum_congr rfl
    intro v _
    split <;> simp

end Multiflow.DoubleClique.GridProjection
