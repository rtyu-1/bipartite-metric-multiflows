import Multiflow.Optimization.Pricing.DoubleCliqueRowDualGap

/-! Read arc loads and vertex imbalances from the actual rows of the sparse
coordinate LP. Every row index is summed independently, including the two
directions of a loop and parallel edges with identical endpoint labels. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual
open Multiflow.AlgorithmArithmeticSparse
open Barrier (RowIndex row)
variable {n m : ℕ} {G : Network n m}

def atEdge (e : Fin G.nE) : Kind G → Bool
  | .arc _ j _ _ => decide (j=e)
  | _ => false

def atSource (i : Coordinate n m) (v : Fin G.nV) : Kind G → Bool
  | .arc a _ u _ => decide (a=i ∧ u=v)
  | _ => false

def atTarget (i : Coordinate n m) (v : Fin G.nV) : Kind G → Bool
  | .arc a _ _ u => decide (a=i ∧ u=v)
  | _ => false

def atLower (slot : Fin (dim G)) : Kind G → Bool
  | .lower j => decide (j=slot)
  | _ => false

def atUpper (slot : Fin (dim G)) : Kind G → Bool
  | .upper j => decide (j=slot)
  | _ => false

def arcLoad (G : Network n m) (w : RowIndex G → ℚ) (e : Fin G.nE) :=
  mass G w (atEdge e)

def imbalance (G : Network n m) (w : RowIndex G → ℚ) (i : Coordinate n m) (v : Fin G.nV) :=
  mass G w (atSource i v) - mass G w (atTarget i v)

private def unitVector (j : Fin (dim G)) : Vec (dim G) :=
  Vector.ofFn fun k => if k=j then 1 else 0

private def unitAt (k j : Fin (dim G)) : ℚ := if k=j then 1 else 0

private def freeAt (G : Network n m) (i : Coordinate n m) (v : Fin G.nV) (j : Fin (dim G)) : ℚ :=
  if fixed G v then 0 else unitAt (index G (.inr (i,v))) j

private theorem basis_read (k j : Fin (dim G)) :
    (unitVector (G:=G) j)[k.val] = unitAt k j := by
  simp [unitVector,unitAt]

private theorem arc_test (G : Network n m) (a : Coordinate n m) (e : Fin G.nE)
    (u v : Fin G.nV) (j : Fin (dim G)) :
    rowDot (edgeRow G a e u v).terms (unitVector j) =
      unitAt (index G (.inl e)) j + freeAt G a u j - freeAt G a v j := by
  cases hu : fixed G u <;> cases hv : fixed G v <;>
    simp [edgeRow,freeTerms,rowDot,hu,hv,freeAt,scalar,basis_read] <;> ring

private theorem free_ordinary (G : Network n m) (i a : Coordinate n m) (v u : Fin G.nV)
    (ordinary : fixed G v = false) :
    freeAt G a u (index G (.inr (i,v))) = if a=i ∧ u=v then 1 else 0 := by
  by_cases eq : a=i ∧ u=v
  · obtain ⟨rfl,rfl⟩ := eq
    simp [freeAt,ordinary,unitAt]
  · cases h : fixed G u <;> simp [freeAt,h,unitAt,eq]

private theorem free_edge (G : Network n m) (a : Coordinate n m) (u : Fin G.nV) (e : Fin G.nE) :
    freeAt G a u (index G (.inl e)) = 0 := by
  cases h : fixed G u <;> simp [freeAt,h,unitAt]

private theorem edge_test (G : Network n m) (e : Fin G.nE) (a : Kind G) :
    let j := index G (.inl e)
    rowDot (toRow G a).terms (unitVector j) =
      (if atEdge e a then 1 else 0) + (if atLower j a then 1 else 0) -
      (if atUpper j a then 1 else 0) := by
  cases a with
  | arc i f u v => simp [toRow,arc_test,free_edge,unitAt,atEdge,atLower,atUpper]
  | lower i => simp [toRow,lower,rowDot,scalar,basis_read,unitAt,atEdge,atLower,atUpper]
  | upper i =>
    simp [toRow,upper,rowDot,scalar,basis_read,unitAt,atEdge,atLower,atUpper]
    split <;> simp_all

private theorem vertex_test (G : Network n m) (i : Coordinate n m) (v : Fin G.nV)
    (ordinary : fixed G v = false) (a : Kind G) :
    let j := index G (.inr (i,v))
    rowDot (toRow G a).terms (unitVector j) =
      (if atSource i v a then 1 else 0) - (if atTarget i v a then 1 else 0) +
      (if atLower j a then 1 else 0) - (if atUpper j a then 1 else 0) := by
  cases a with
  | arc k e u z =>
    simp [toRow,arc_test,free_ordinary G i _ v _ ordinary,unitAt,atSource,atTarget,atLower,atUpper]
  | lower j => simp [toRow,lower,rowDot,scalar,basis_read,unitAt,atSource,atTarget,atLower,atUpper]
  | upper j =>
    simp [toRow,upper,rowDot,scalar,basis_read,unitAt,atSource,atTarget,atLower,atUpper]
    split <;> simp_all

/-- The tested stationarity identity on the actual sparse rows. -/
def IsStationary (G : Network n m) (c : Fin G.nE → ℕ) (w : RowIndex G → ℚ) : Prop :=
  ∀ z, ∑ j, rowDot (row G j).terms z * w j = SparseValue.cost c z

theorem mass_nonneg (G : Network n m) (w : RowIndex G → ℚ) (nn : ∀ j, 0 ≤ w j)
    (pick : Kind G → Bool) : 0 ≤ mass G w pick :=
  Finset.sum_nonneg fun j _ => by split <;> first | apply nn | exact le_rfl

private theorem indicator_mul (b : Bool) (x : ℚ) :
    (if b then 1 else 0)*x = if b then x else 0 := by cases b <;> simp

/-- Arc mass plus the lower-box multiplier, less the upper-box multiplier,
is exactly the physical input capacity. -/
theorem edge_balance (G : Network n m) (c : Fin G.nE → ℕ) (w : RowIndex G → ℚ)
    (station : IsStationary G c w) (e : Fin G.nE) :
    let j := index G (.inl e)
    arcLoad G w e + mass G w (atLower j) - mass G w (atUpper j) = c e := by
  let t := index G (.inl e)
  have test := station (unitVector t)
  have term (j : RowIndex G) : rowDot (row G j).terms (unitVector t) =
      (if atEdge e (kind G j) then 1 else 0) + (if atLower t (kind G j) then 1 else 0) -
      (if atUpper t (kind G j) then 1 else 0) := by
    rw [←kind_row G j]
    exact edge_test G e _
  have obs : SparseValue.cost c (unitVector t) = c e := by
    simp [SparseValue.cost,length,t,basis_read,unitAt,ite_mul]
  simpa only [term,sub_mul,add_mul,indicator_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    obs,arcLoad,mass,t] using test

/-- At an ordinary vertex the outflow minus the inflow equals the upper
box multiplier minus the lower box multiplier at its coordinate slot. -/
theorem ordinary_balance (G : Network n m) (c : Fin G.nE → ℕ) (w : RowIndex G → ℚ)
    (station : IsStationary G c w) (i : Coordinate n m) (v : Fin G.nV) (ordinary : fixed G v = false) :
    let j := index G (.inr (i,v))
    imbalance G w i v = mass G w (atUpper j) - mass G w (atLower j) := by
  let t := index G (.inr (i,v))
  have test := station (unitVector t)
  have term (j : RowIndex G) : rowDot (row G j).terms (unitVector t) =
      (if atSource i v (kind G j) then 1 else 0) - (if atTarget i v (kind G j) then 1 else 0) +
      (if atLower t (kind G j) then 1 else 0) - (if atUpper t (kind G j) then 1 else 0) := by
    rw [←kind_row G j]
    exact vertex_test G i v ordinary _
  have obs : SparseValue.cost c (unitVector t) = 0 := by
    simp [SparseValue.cost,length,t,basis_read,unitAt]
  simp only [term,sub_mul,add_mul,indicator_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,obs] at test
  change mass G w (atSource i v) - mass G w (atTarget i v) = mass G w (atUpper t) - mass G w (atLower t)
  unfold mass
  linarith only [test]

theorem arcLoad_le (G : Network n m) (c : Fin G.nE → ℕ) (w : RowIndex G → ℚ)
    (nn : ∀ j, 0 ≤ w j) (station : IsStationary G c w) (e : Fin G.nE) :
    arcLoad G w e ≤ c e + mass G w (atUpper (index G (.inl e))) := by
  have h := edge_balance G c w station e
  have lo := mass_nonneg G w nn (atLower (index G (.inl e)))
  linarith

theorem ordinary_imbalance_le (G : Network n m) (c : Fin G.nE → ℕ) (w : RowIndex G → ℚ)
    (nn : ∀ j, 0 ≤ w j) (station : IsStationary G c w) (i : Coordinate n m) (v : Fin G.nV)
    (ordinary : fixed G v = false) :
    let j := index G (.inr (i,v))
    |imbalance G w i v| ≤ mass G w (atUpper j) + mass G w (atLower j) := by
  rw [ordinary_balance G c w station i v ordinary]
  apply abs_le.mpr
  have lo := mass_nonneg G w nn (atLower (index G (.inr (i,v))))
  have hi := mass_nonneg G w nn (atUpper (index G (.inr (i,v))))
  constructor <;> linarith

private theorem length_boxes (G : Network n m) (a : Kind G) (w : ℚ) :
    (∑ e, if atUpper (index G (.inl e)) a then w else 0) =
      if highLength G a then w else 0 := by
  cases a with
  | arc | lower => simp [highLength,atUpper]
  | upper j =>
    obtain ⟨slot,rfl⟩ := (index G).surjective j
    cases slot <;> simp [atUpper,highLength]

private theorem coordinate_boxes (G : Network n m) (a : Kind G) (w : ℚ) :
    (∑ i, ∑ v, ((if atUpper (index G (.inr (i,v))) a then w else 0) +
      (if atLower (index G (.inr (i,v))) a then w else 0))) =
      if potentialBox G a then w else 0 := by
  cases a with
  | arc => simp [potentialBox,atLower,atUpper]
  | lower j | upper j =>
    obtain ⟨slot,rfl⟩ := (index G).surjective j
    rcases slot with e|⟨i,v⟩
    · simp [atUpper,atLower,potentialBox]
    · simp [atUpper,atLower,potentialBox,Finset.sum_ite_irrel,ite_and]

theorem total_length_boxes (G : Network n m) (w : RowIndex G → ℚ) :
    ∑ e, mass G w (atUpper (index G (.inl e))) = mass G w (highLength G) := by
  unfold mass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => length_boxes G _ _)

theorem total_coordinate_boxes (G : Network n m) (w : RowIndex G → ℚ) :
    (∑ i, ∑ v, (mass G w (atUpper (index G (.inr (i,v)))) +
      mass G w (atLower (index G (.inr (i,v)))))) = mass G w (potentialBox G) := by
  unfold mass
  simp_rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ i, ∑ j : RowIndex G, ∑ v, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => coordinate_boxes G _ _)

/-- The sum of the positive overloads costs at most the upper-length mass,
with every row multiplier charged once. -/
theorem total_overload (G : Network n m) (c : Fin G.nE → ℕ) (w : RowIndex G → ℚ)
    (nn : ∀ j, 0 ≤ w j) (station : IsStationary G c w) :
    ∑ e, max 0 (arcLoad G w e-c e) ≤ mass G w (highLength G) := by
  rw [←total_length_boxes]
  apply Finset.sum_le_sum
  intro e _
  exact max_le (mass_nonneg G w nn _) (by linarith only [arcLoad_le G c w nn station e])

/-- Aggregate absolute divergence at ordinary sites over all coordinates.
The size of the graph does not multiply the potential-box error budget. -/
theorem total_ordinary_imbalance (G : Network n m) (c : Fin G.nE → ℕ) (w : RowIndex G → ℚ)
    (nn : ∀ j, 0 ≤ w j) (station : IsStationary G c w) :
    (∑ i, ∑ v, if fixed G v then 0 else |imbalance G w i v|) ≤ mass G w (potentialBox G) := by
  rw [←total_coordinate_boxes]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro v _
  cases h : fixed G v with
  | false => simpa using ordinary_imbalance_le G c w nn station i v h
  | true => simpa using add_nonneg (mass_nonneg G w nn _) (mass_nonneg G w nn _)

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual
