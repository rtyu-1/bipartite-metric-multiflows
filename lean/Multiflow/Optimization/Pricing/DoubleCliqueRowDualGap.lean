import Multiflow.Optimization.Pricing.DoubleCliqueSparseValue
import Batteries.Tactic.OpenPrivate

/-! What the dual multipliers of the binary-coordinate LP pay for on the
physical graph. Row names preserve multiplicity, including the two rows
of a loop and distinct parallel edges. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual

open Multiflow.AlgorithmArithmeticSparse
open Barrier (RowIndex row multiplier dualValue)
open Island EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

inductive Kind (G : Network n m)
  | arc (i : Coordinate n m) (e : Fin G.nE) (u v : Fin G.nV)
  | lower (j : Fin (dim G))
  | upper (j : Fin (dim G))

def toRow (G : Network n m) : Kind G → Constraint (dim G)
  | .arc i e u v => edgeRow G i e u v
  | .lower j => AlgorithmArithmeticSparse.lower j
  | .upper j => AlgorithmArithmeticSparse.upper j

private def names (G : Network n m) : List (Kind G) :=
  ((List.finRange (k n m)).flatMap fun j =>
    (List.finRange G.nE).flatMap fun e =>
      let i : Coordinate n m := number.symm j
      [.arc i e (G.edge e).1 (G.edge e).2,.arc i e (G.edge e).2 (G.edge e).1]) ++
    (List.finRange (dim G)).flatMap fun j => [.lower j,.upper j]

private theorem names_rows (G : Network n m) : (names G).map (toRow G) = rows G := by
  simp [names,rows,List.map_flatMap,Function.comp_def,toRow]
  rfl

private theorem names_length (G : Network n m) : (names G).length = (rows G).length := by
  simpa using congrArg List.length (names_rows G)

def kind (G : Network n m) (j : RowIndex G) : Kind G :=
  (names G)[j.val]'((names_length G).symm ▸ j.isLt)

theorem kind_row (G : Network n m) (j : RowIndex G) :
    toRow G (kind G j) = row G j := by
  change toRow G ((names G)[j.val]'_) = (rows G)[j.val]
  have h : j.val < ((names G).map (toRow G)).length := (names_rows G).symm ▸ j.isLt
  rw [← List.getElem_map (f := toRow G) (h:=h)]
  exact getElem_congr_coll (c := (names G).map (toRow G)) (d := rows G) (i := j.val) (w := h) (names_rows G)

/-- Every named arc row has the endpoints of its own physical edge. -/
theorem arc_joins (G : Network n m) {j : RowIndex G} {i : Coordinate n m}
    {e : Fin G.nE} {u v : Fin G.nV} (h : kind G j = .arc i e u v) : G.Joins e u v := by
  have mem : kind G j ∈ names G := List.getElem_mem _
  rw [h] at mem
  rcases List.mem_append.mp mem with geo|boxes
  · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp geo
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
    rcases List.mem_cons.mp hb with eq|hb
    · cases eq; exact Or.inl rfl
    · obtain eq := List.mem_singleton.mp hb
      cases eq; exact Or.inr rfl
  · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp boxes
    simp at ha

/-- Physical lengths zero and free potentials zero. The pinned terminal
values still appear in every incident arc row. -/
private def origin (G : Network n m) : Vec (dim G) := encode G (fun _ => 0) (fun _ _ => 0)

def terminalPotential (i : Coordinate n m) (v : Fin G.nV) : ℚ :=
  OptimizedPricing.startPotential G i v

private theorem origin_potential (G : Network n m) (i : Coordinate n m) (v : Fin G.nV) :
    potential G (origin G) i v = terminalPotential (G:=G) i v := by
  by_cases h : ∃ t, G.terminal t = v
  · obtain ⟨t,rfl⟩ := h
    simp [terminalPotential,start_pin]
  · have zero : OptimizedPricing.startPotential G i v = 0 :=
      Finset.sum_eq_zero fun t _ => if_neg (fun hv => h ⟨t,hv⟩)
    simp [origin,terminalPotential,zero,potential,offset,fixed,h,encode]

private theorem origin_slot (G : Network n m) (j : Fin (dim G)) :
    (origin G)[j.val] = match (index G).symm j with | .inl _ => 0 | .inr _ => 4 := by
  obtain ⟨a,rfl⟩ := (index G).surjective j
  cases a <;> simp [origin,encode]

/-- Net signed contribution at the pinned ends of one directed arc.
An ordinary end contributes zero. -/
def boundary (G : Network n m) : Kind G → ℚ
  | .arc i _ u v => terminalPotential (G:=G) i v - terminalPotential (G:=G) i u
  | _ => 0

def highLength (G : Network n m) : Kind G → Bool
  | .upper j => ((index G).symm j).isLeft
  | _ => false

def potentialBox (G : Network n m) : Kind G → Bool
  | .upper j | .lower j => ((index G).symm j).isRight
  | _ => false

private theorem physical_row (G : Network n m) (a : Kind G) :
    -slack (toRow G a) (origin G) = boundary G a -
      (if highLength G a then 8 else 0) - (if potentialBox G a then 4 else 0) := by
  cases a with
  | arc i e u v =>
    rw [toRow,edge_slack,origin_potential,origin_potential]
    simp [origin,highLength,potentialBox,boundary,sub_eq_add_neg]
  | lower j =>
    rw [toRow,lower_slack,origin_slot]
    cases h : (index G).symm j <;> norm_num [potentialBox,highLength,boundary,h]
  | upper j =>
    rw [toRow,upper_slack,origin_slot]
    cases h : (index G).symm j <;> norm_num [potentialBox,highLength,boundary,h]

def mass (G : Network n m) (y : RowIndex G → ℚ) (pick : Kind G → Bool) : ℚ :=
  ∑ j, if pick (kind G j) then y j else 0

/-- The objective of an arbitrary row dual, with the physical capacity
scaling chosen by the caller. -/
def rowValue (G : Network n m) (y : RowIndex G → ℚ) :=
  ∑ j, (row G j).rhs*y j

/-- Exact terminal boundary contributions and box penalties for every
stationary row vector. The two dummy potential boxes at a terminal are
included. The equality itself does not require positivity. -/
theorem physical_objective_of_stationary (G : Network n m) (c : Fin G.nE → ℕ)
    (y : RowIndex G → ℚ)
    (station : ∀ z : Vec (dim G), (∑ j, rowDot (row G j).terms z * y j) = SparseValue.cost c z) :
    rowValue G y = (∑ j, boundary G (kind G j)*y j) -
      8*mass G y (highLength G) - 4*mass G y (potentialBox G) := by
  have point : (∑ j, rowDot (row G j).terms (origin G)*y j) = 0 := by
    rw [station]; simp [SparseValue.cost,origin]
  have term (j : RowIndex G) :
      -(slack (row G j) (origin G) * y j) = boundary G (kind G j)*y j -
        8*(if highLength G (kind G j) then y j else 0) -
        4*(if potentialBox G (kind G j) then y j else 0) := by
    have h := physical_row G (kind G j)
    rw [kind_row] at h
    rw [←neg_mul,h]
    split_ifs <;> ring
  calc
    rowValue G y = - ∑ j, slack (row G j) (origin G)*y j := by
      simp only [slack,sub_mul,Finset.sum_sub_distrib,point,zero_sub,neg_neg,rowValue]
    _ = _ := by
      rw [←Finset.sum_neg_distrib]
      simp only [term,Finset.sum_sub_distrib,←Finset.mul_sum,mass]

/-- The mass bound also holds for normalized stationary weights on an
arbitrary set of physical row indices, even one copy of a duplicated row. -/
theorem subset_mass_of_stationary (G : Network n m) (c : Fin G.nE → ℕ)
    (y : RowIndex G → ℚ) (nonneg : ∀ j, 0 ≤ y j)
    (station : ∀ z : Vec (dim G), (∑ j, rowDot (row G j).terms z * y j) = SparseValue.cost c z)
    (w : Vec (dim G)) (feas : ∀ r ∈ rows G, 0 ≤ slack r w) (S : Finset (RowIndex G))
    (a : ℚ) (pos : 0 < a) (margin : ∀ j ∈ S, a ≤ slack (row G j) w) :
    (∑ j ∈ S, y j) ≤ (SparseValue.cost c w - rowValue G y)/a := by
  apply (le_div_iff₀ pos).mpr
  have identity : SparseValue.cost c w - rowValue G y = ∑ j, slack (row G j) w*y j := by
    rw [←station w]
    simp only [rowValue,slack,sub_mul,Finset.sum_sub_distrib]
  rw [identity,Finset.sum_mul]
  apply (Finset.sum_le_sum (fun j hj => show y j*a ≤ slack (row G j) w*y j by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (margin j hj) (nonneg j))).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => mul_nonneg (feas _ (List.getElem_mem _)) (nonneg j))

/-- A uniform positive slack on any selected row family pays for its total
multiplier mass. This applies to any feasible comparison point. -/
theorem mass_le_gap (G : Network n m) {x : Vec (dim G)} (inside : Barrier.interior G x)
    (q w : Vec (dim G)) (feas : ∀ r ∈ rows G, 0 ≤ slack r w)
    (nonneg : ∀ j, 0 ≤ multiplier G x q j) (pick : Kind G → Bool) (a : ℚ) (pos : 0 < a)
    (margin : ∀ j, pick (kind G j) = true → a ≤ slack (row G j) w) :
    mass G (multiplier G x q) pick ≤ (pairing w q - dualValue G x q)/a := by
  apply (le_div_iff₀ pos).mpr
  rw [Barrier.gap_identity G inside,mass,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  cases h : pick (kind G j) with
  | false =>
    simp only [h,Bool.false_eq_true,↓reduceIte,zero_mul]
    exact mul_nonneg (feas _ (List.getElem_mem _)) (nonneg j)
  | true =>
    simpa [h,mul_comm] using mul_le_mul_of_nonneg_right (margin j h) (nonneg j)

open private Multiflow.DoubleClique.OptimizedPricing.SparseValue.cone
  Multiflow.DoubleClique.OptimizedPricing.SparseValue.names
  Multiflow.DoubleClique.OptimizedPricing.SparseValue.extend from Multiflow.Optimization.Pricing.DoubleCliqueSparseValue

private theorem comparison_band (hn : 0 < n) (f : Pinned G) (i : Coordinate n m) (v : Fin G.nV) :
    3 ≤ (SparseValue.comparison hn f)[(index G (.inr (i,v))).val] ∧
    (SparseValue.comparison hn f)[(index G (.inr (i,v))).val] ≤ 7 := by
  obtain ⟨t,_,val⟩ := Finset.exists_mem_eq_inf' (Multiflow.DoubleClique.OptimizedPricing.SparseValue.names hn)
    (Multiflow.DoubleClique.OptimizedPricing.SparseValue.cone i (f.val v))
  change Multiflow.DoubleClique.OptimizedPricing.SparseValue.extend hn i (f.val v) = Multiflow.DoubleClique.OptimizedPricing.SparseValue.cone i (f.val v) t at val
  have b := terminalValue_bound i t
  have lo : (-1 : ℚ) ≤ terminalValue i t := by exact_mod_cast b.1
  have hi : (terminalValue i t : ℚ) ≤ 1 := by exact_mod_cast b.2
  have diam (a b : Site n m) : siteDist a b ≤ 4 := by
    cases a <;> cases b <;> simp [siteDist,leftPrice,rightPrice] <;> split_ifs <;> decide
  have dd : (siteDist (natural t) (f.val v) : ℚ) ≤ 4 := by exact_mod_cast diam _ _
  have nn := Nat.cast_nonneg (α:=ℚ) (siteDist (natural t) (f.val v))
  have slot : (SparseValue.comparison hn f)[(index G (.inr (i,v))).val] =
      4 + Multiflow.DoubleClique.OptimizedPricing.SparseValue.extend hn i (f.val v) := by simp [SparseValue.comparison,encode]
  rw [slot,val]
  unfold Multiflow.DoubleClique.OptimizedPricing.SparseValue.cone
  constructor <;> linarith only [lo,hi,dd,nn]

private theorem box_margin (hn : 0 < n) (f : Pinned G) (a : Kind G)
    (selected : highLength G a || potentialBox G a) :
    1 ≤ slack (toRow G a) (SparseValue.comparison hn f) := by
  cases a with
  | arc i e u v => contradiction
  | lower j =>
    obtain ⟨e|⟨i,v⟩,rfl⟩ := (index G).surjective j
    · simp [highLength,potentialBox] at selected
    · rw [toRow,lower_slack]
      exact (by norm_num : (1:ℚ) ≤ 3).trans (comparison_band hn f i v).1
  | upper j =>
    obtain ⟨e|⟨i,v⟩,rfl⟩ := (index G).surjective j
    · rw [toRow,upper_slack]
      have price : (edgeLength f e : ℚ) ≤ 4 := by exact_mod_cast edgeLength_le_four f e
      change 1 ≤ 8 - length G (SparseValue.comparison hn f) e
      rw [SparseValue.comparison,encode_length]
      linarith only [price]
    · rw [toRow,upper_slack]
      linarith only [(comparison_band hn f i v).2]

/-- The combined mass of all artificial potential bounds and physical upper
length bounds is paid for by the row dual's deficit against any physical
labeling. In particular one may take an optimal labeling. -/
theorem artificial_mass (G : Network n m) (hn : 0 < n) (f : Pinned G)
    {x : Vec (dim G)} (inside : Barrier.interior G x) (c : Fin G.nE → ℕ) (t : ℚ)
    (central : Barrier.energy G x (Barrier.direction G x
      (Newton.scale t (SparseValue.objectiveVector G c))).value ≤ 1/64) :
    let q := Newton.scale t (SparseValue.objectiveVector G c)
    mass G (multiplier G x q) (fun a => highLength G a || potentialBox G a) ≤
      t*(bill c f : ℚ) - dualValue G x q := by
  let q := Newton.scale t (SparseValue.objectiveVector G c)
  have nonneg := (Barrier.gap_certificate G inside q (δ:=1/8) (by norm_num) (by norm_num)
    (by norm_num at *; exact central)).1
  have cap := mass_le_gap G inside q (SparseValue.comparison hn f)
    (SparseValue.comparison_feasible hn f) nonneg (fun a => highLength G a || potentialBox G a) 1 (by norm_num)
    (fun j h => (kind_row G j) ▸ box_margin hn f (kind G j) h)
  have scale (a b : Vec (dim G)) : pairing a (Newton.scale t b) = t * pairing a b := by
    simp only [pairing,Newton.scale,Vector.getElem_ofFn,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  simpa only [q,div_one,scale,SparseValue.pairing_cost,SparseValue.comparison_cost] using cap

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.RowDual
