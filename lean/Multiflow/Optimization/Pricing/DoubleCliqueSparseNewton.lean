import Multiflow.Optimization.Pricing.DoubleCliqueOptimizedPricing
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticSparseNewton

/-! The actual sparse rows and a metered exact rational Newton solve for the
binary-coordinate pricing LP. Terminal potentials are constants in the edge
rows. Unused terminal slots are retained in the box to keep indexing simple. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton

open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticCG (SPD coordinates)
variable {n m : ℕ}

def k (n m : ℕ) := 1 + ((n.log2+1)+(m.log2+1))

def number : Coordinate n m ≃ Fin (k n m) :=
  (Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) finSumFinEquiv).trans finSumFinEquiv

def dim (G : Network n m) := G.nE + k n m * G.nV

def index (G : Network n m) : (Fin G.nE ⊕ (Coordinate n m × Fin G.nV)) ≃ Fin (dim G) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr number (Equiv.refl _)).trans
    finProdFinEquiv)).trans finSumFinEquiv

def fixed (G : Network n m) (v : Fin G.nV) := decide (∃ t, G.terminal t = v)

def freeTerms (G : Network n m) (i : Coordinate n m) (v : Fin G.nV) (pos : Bool) :
    Terms (dim G) := if fixed G v then [] else [(index G (.inr (i,v)),pos)]

/-- In the common (0,8) box the unpinned potential variable encodes 4+φ.
At a pinned vertex the entire value goes into the constant term. -/
def offset (G : Network n m) (i : Coordinate n m) (v : Fin G.nV) : ℚ :=
  if fixed G v then OptimizedPricing.startPotential G i v else -4

def potential (G : Network n m) (x : Vec (dim G)) (i : Coordinate n m) (v : Fin G.nV) : ℚ :=
  offset G i v + if fixed G v then 0 else x[(index G (.inr (i,v))).val]

def length (G : Network n m) (x : Vec (dim G)) (e : Fin G.nE) : ℚ :=
  x[(index G (.inl e)).val]

@[simp] theorem potential_pin (G : Network n m) (x : Vec (dim G)) (i) (t) :
    potential G x i (G.terminal t) = terminalValue i t := by
  have h : fixed G (G.terminal t) = true := by simp [fixed,show ∃ u, G.terminal u = G.terminal t from ⟨t,rfl⟩]
  simp [potential,offset,h,start_pin]

def edgeRow (G : Network n m) (i : Coordinate n m) (e : Fin G.nE) (u v : Fin G.nV) :
    Constraint (dim G) :=
  ⟨(index G (.inl e),true) :: freeTerms G i u true ++ freeTerms G i v false,
    offset G i v - offset G i u⟩

theorem edge_slack (G : Network n m) (x : Vec (dim G)) (i) (e) (u v) :
    slack (edgeRow G i e u v) x = length G x e + potential G x i u - potential G x i v := by
  cases hu : fixed G u <;> cases hv : fixed G v <;>
    simp [slack,edgeRow,freeTerms,length,potential,rowDot,scalar,hu,hv] <;> ring

def both (G : Network n m) (i : Coordinate n m) (e : Fin G.nE) :=
  [edgeRow G i e (G.edge e).1 (G.edge e).2,edgeRow G i e (G.edge e).2 (G.edge e).1]

def rows (G : Network n m) : List (Constraint (dim G)) :=
  ((List.finRange (k n m)).flatMap fun j =>
    (List.finRange G.nE).flatMap (both G (number.symm j))) ++
    (List.finRange (dim G)).flatMap fun j => [lower j,upper j]

private theorem edge_mem (G : Network n m) (i : Coordinate n m) (e : Fin G.nE)
    (r : Constraint (dim G)) (h : r ∈ both G i e) : r ∈ rows G := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨number i,List.mem_finRange _,?_⟩
  simp only [Equiv.symm_apply_apply]
  exact List.mem_flatMap.mpr ⟨e,List.mem_finRange _,h⟩

private theorem lower_mem (G : Network n m) (i : Fin (dim G)) : lower i ∈ rows G :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by simp⟩)

/-- Any weakly feasible rational LP iterate provides the actual terminal
coordinates used by the exact finite-label recovery procedure. -/
theorem prices (G : Network n m) (x : Vec (dim G)) (ok : ∀ r ∈ rows G, 0 ≤ slack r x) :
    FeasiblePrices G (fun e => (length G x e : ℝ)) (fun i v => (potential G x i v : ℝ)) := by
  refine ⟨fun e => ?_,fun i t => ?_,fun i e => ?_⟩
  · dsimp only
    exact_mod_cast (show 0 ≤ length G x e by simpa [length] using ok _ (lower_mem G (index G (.inl e))))
  · simp
  · have f := ok _ (edge_mem G i e _ (List.mem_cons_self : _ ∈ both G i e))
    have b := ok _ (edge_mem G i e _ (by simp [both] : edgeRow G i e (G.edge e).2 (G.edge e).1 ∈ _))
    rw [edge_slack] at f b
    dsimp only
    exact_mod_cast (show |potential G x i (G.edge e).1 - potential G x i (G.edge e).2| ≤ length G x e
      from abs_le.mpr ⟨by linarith,by linarith⟩)

/-- Insert the physical lengths and a rational pinned coordinate table into
the common box. Unused terminal slots may store the shifted terminal value. -/
def encode (G : Network n m) (l : Fin G.nE → ℚ) (φ : Coordinate n m → Fin G.nV → ℚ) :
    Vec (dim G) := Vector.ofFn fun j => match (index G).symm j with
  | .inl e => l e
  | .inr (i,v) => 4 + φ i v

@[simp] theorem encode_length (G : Network n m) (l : Fin G.nE → ℚ)
    (φ : Coordinate n m → Fin G.nV → ℚ) (e : Fin G.nE) :
    length G (encode G l φ) e = l e := by simp [length,encode]

theorem encode_potential (G : Network n m) (l : Fin G.nE → ℚ)
    (φ : Coordinate n m → Fin G.nV → ℚ)
    (pin : ∀ i t, φ i (G.terminal t) = terminalValue i t) (i : Coordinate n m) (v : Fin G.nV) :
    potential G (encode G l φ) i v = φ i v := by
  by_cases h : ∃ t, G.terminal t = v
  · obtain ⟨t,rfl⟩ := h
    rw [potential_pin,pin]
  · simp [potential,offset,fixed,h,encode]

theorem encode_feasible (G : Network n m) (l : Fin G.nE → ℚ)
    (φ : Coordinate n m → Fin G.nV → ℚ) (hl : ∀ e, 0 ≤ l e ∧ l e ≤ 8)
    (box : ∀ i v, -4 ≤ φ i v ∧ φ i v ≤ 4)
    (pin : ∀ i t, φ i (G.terminal t) = terminalValue i t)
    (lip : ∀ i e, |φ i (G.edge e).1-φ i (G.edge e).2| ≤ l e) :
    ∀ r ∈ rows G, 0 ≤ slack r (encode G l φ) := by
  intro r hr
  rcases List.mem_append.mp hr with geo|boxes
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp geo
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hj
    let i : Coordinate n m := number.symm j
    have gap := abs_le.mp (lip i e)
    rcases List.mem_cons.mp he with rfl|he
    · rw [edge_slack,encode_length,encode_potential G l φ pin,encode_potential G l φ pin]
      change 0 ≤ l e + φ i (G.edge e).1 - φ i (G.edge e).2
      linarith only [gap.1]
    · obtain rfl := List.mem_singleton.mp he
      rw [edge_slack,encode_length,encode_potential G l φ pin,encode_potential G l φ pin]
      change 0 ≤ l e + φ i (G.edge e).2 - φ i (G.edge e).1
      linarith only [gap.2]
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp boxes
    have bounded : 0 ≤ (encode G l φ)[j.val] ∧ (encode G l φ)[j.val] ≤ 8 := by
      obtain ⟨u,rfl⟩ := (index G).surjective j
      rcases u with e|⟨i,v⟩
      · simpa [encode] using hl e
      · have slot : (encode G l φ)[(index G (.inr (i,v))).val] = 4 + φ i v := by simp [encode]
        rw [slot]
        have h := box i v
        constructor <;> linarith only [h.1,h.2]
    rcases List.mem_cons.mp hj with rfl|hj
    · simpa using bounded.1
    · obtain rfl := List.mem_singleton.mp hj
      rw [upper_slack]
      linarith only [bounded.2]

/-- The all-fours iterate assigns zero potential to ordinary vertices. -/
def start (G : Network n m) := Vector.replicate (dim G) (4 : ℚ)

private theorem start_range (G : Network n m) (i) (v) :
    -1 ≤ potential G (start G) i v ∧ potential G (start G) i v ≤ 1 := by
  by_cases h : ∃ t, G.terminal t = v
  · obtain ⟨t,rfl⟩ := h
    rw [potential_pin]
    have b := (start_margin G).2.1 i (G.terminal t)
    rw [start_pin] at b
    constructor
    · exact_mod_cast (by omega : -1 ≤ terminalValue i t)
    · exact_mod_cast (by omega : terminalValue i t ≤ 1)
  · simp [potential,offset,start,fixed,h]

theorem start_slack (G : Network n m) : ∀ r ∈ rows G, 1 ≤ slack r (start G) := by
  intro r hr
  rcases List.mem_append.mp hr with geo|box
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp geo
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hj
    let i : Coordinate n m := number.symm j
    have f (u v : Fin G.nV) : 1 ≤ slack (edgeRow G i e u v) (start G) := by
      rw [edge_slack]
      have h : length G (start G) e = 4 := by simp [length,start]
      rw [h]
      have a := start_range G i u
      have b := start_range G i v
      linarith only [a.1,b.2]
    rcases List.mem_cons.mp he with rfl|he
    · exact f _ _
    · obtain rfl := List.mem_singleton.mp he; exact f _ _
  · obtain ⟨j,_,h⟩ := List.mem_flatMap.mp box
    rcases List.mem_cons.mp h with rfl|h
    · simp [start]
    · obtain rfl := List.mem_singleton.mp h; norm_num [start]

theorem start_interior (G : Network n m) : ∀ r ∈ rows G, 0 < slack r (start G) :=
  fun r hr => lt_of_lt_of_le (by norm_num) (start_slack G r hr)

theorem row_width (G : Network n m) (r : Constraint (dim G)) (hr : r ∈ rows G) : r.terms.length ≤ 3 := by
  rcases List.mem_append.mp hr with geo|box
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp geo
    obtain ⟨e,_,hr⟩ := List.mem_flatMap.mp hj
    have width (u v : Fin G.nV) : (edgeRow G (number.symm j) e u v).terms.length ≤ 3 := by
      unfold edgeRow freeTerms
      split_ifs <;> simp
    rcases List.mem_cons.mp hr with rfl|hr
    · exact width _ _
    · obtain rfl := List.mem_singleton.mp hr; exact width _ _
  · obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp box
    rcases List.mem_cons.mp hr with rfl|hr
    · change 1 ≤ 3; decide
    · obtain rfl := List.mem_singleton.mp hr; change 1 ≤ 3; decide

private theorem length_flat {α β : Type} (f : α → List β) (xs : List α) (count : ℕ)
    (h : ∀ a, (f a).length = count) : (xs.flatMap f).length = xs.length*count := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

theorem row_count (G : Network n m) :
    (rows G).length = k n m * (2*G.nE) + 2*dim G := by
  unfold rows
  rw [List.length_append,length_flat _ _ (G.nE*2),length_flat _ _ 2]
  · simp [Nat.mul_comm]
  · intro j; rfl
  · intro j
    rw [length_flat _ _ 2 (fun _ => rfl),List.length_finRange]

theorem widths (G : Network n m) :
    ((rows G).map fun r => r.terms.length).sum ≤ 3*(rows G).length := by
  have aux (xs : List (Constraint (dim G))) (h : ∀ r ∈ xs, r.terms.length ≤ 3) :
      (xs.map fun r => r.terms.length).sum ≤ 3 * xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have b := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
      have c := h a List.mem_cons_self
      simp; omega
  exact aux _ (row_width G)

def solve (G : Network n m) (x rhs : Vec (dim G)) : Work (Vec (dim G)) :=
  (prepare x (rows G)).bind fun rs =>
    let ans := AlgorithmArithmeticCG.solve (Newton.realize rs) rhs
    ⟨ans.value,ans.ops⟩

private abbrev table (G : Network n m) (x : Vec (dim G)) :=
  (rows G).map (weighted x)

private theorem positive_energy (G : Network n m) (x p : Vec (dim G))
    (inside : ∀ r ∈ rows G, 0 < slack r x) (i : Fin (dim G)) (nz : p[i.val] ≠ 0) :
    0 < pairing p (product (table G x) p).value := by
  rw [pairing_product]
  let r := weighted x (lower i)
  have member : r ∈ table G x := List.mem_map_of_mem (lower_mem G i)
  have term : 0 < contribution p p r := by
    have lo := inside _ (lower_mem G i)
    change 0 < rowDot (lower i).terms p * rowDot (lower i).terms p /
      (slack (lower i) x * slack (lower i) x)
    simp only [lower,rowDot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      scalar,if_true,one_mul,add_zero]
    exact div_pos (mul_self_pos.mpr nz) (mul_pos lo lo)
  have one : contribution p p r ∈ (table G x).map (contribution p p) :=
    List.mem_map_of_mem member
  apply term.trans_le
  apply List.single_le_sum _ _ one
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact div_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem matrix_spd (G : Network n m) (x : Vec (dim G))
    (inside : ∀ r ∈ rows G, 0 < slack r x) : SPD (Newton.operator (table G x)) := by
  let rs := table G x
  have ofArray (a : Fin (dim G) → ℚ) : coordinates (Vector.ofFn a) = a := by
    funext i; simp [coordinates]
  constructor
  · intro a b
    have hab := pairing_symmetric rs (Vector.ofFn b) (Vector.ofFn a)
    change dotProduct (coordinates (Vector.ofFn b)) (coordinates (Newton.realize rs (Vector.ofFn a)).value) =
      dotProduct (coordinates (Vector.ofFn a)) (coordinates (Newton.realize rs (Vector.ofFn b)).value) at hab
    rw [Newton.realizes,Newton.realizes,ofArray,ofArray] at hab
    rw [dotProduct_comm]
    exact hab
  · intro a nonzero
    have nz : ∃ i, a i ≠ 0 := by
      by_contra! all
      exact nonzero (funext all)
    obtain ⟨i,hi⟩ := nz
    have pos := positive_energy G x (Vector.ofFn a) inside i (by simpa using hi)
    change 0 < dotProduct (coordinates (Vector.ofFn a))
      (coordinates (Newton.realize rs (Vector.ofFn a)).value) at pos
    rwa [Newton.realizes,ofArray] at pos

/-- The metered CG result solves the physical boxed LP's Newton system
for every rational right-hand side at every strict interior iterate. -/
theorem solve_exact (G : Network n m) (x rhs : Vec (dim G))
    (inside : ∀ r ∈ rows G, 0 < slack r x) :
    Newton.operator ((rows G).map (weighted x)) (coordinates (solve G x rhs).value) =
      coordinates rhs := by
  simp only [solve,Work.bind,(prepare_spec x (rows G)).1]
  exact AlgorithmArithmeticCG.solve_exact _ _ (Newton.realizes _) (matrix_spd G x inside) rhs

theorem solve_ops (G : Network n m) (x rhs : Vec (dim G)) :
    let d := dim G
    let r := (rows G).length
    (solve G x rhs).ops ≤ 4*r + 2*d + d*(8*r + 10*d + 3) := by
  have width := widths G
  have bound (v : Vec (dim G)) : (Newton.realize (table G x) v).ops ≤ 8*(rows G).length := by
    change (product _ v).ops ≤ _
    rw [product_ops]
    simp only [table,entries,List.map_map,Function.comp_def,weighted,List.length_map]
    omega
  have cost := AlgorithmArithmeticCG.solve_within _ bound rhs
  unfold table at cost
  simp only [solve,Work.bind,(prepare_spec x (rows G)).1,(prepare_spec x (rows G)).2]
  omega

/-- A single direction costs at most a quadratic number of field operations
in graph size times the number of terminal coordinates. The count includes
forming all slacks and the products used by CG. -/
theorem solve_quadratic (G : Network n m) (x rhs : Vec (dim G)) :
    (solve G x rhs).ops ≤ 64*((1+k n m)*(1+G.nV+G.nE))^2 := by
  let b := (1+k n m)*(1+G.nV+G.nE)
  have bd : dim G ≤ b := by dsimp [b,dim]; nlinarith
  have bk : k n m * G.nE ≤ b := by dsimp [b]; nlinarith
  have br : (rows G).length ≤ 4*b := by rw [row_count]; nlinarith only [bd,bk]
  have one : 1 ≤ b := by dsimp [b]; nlinarith
  have estimate : 8*(rows G).length+10*dim G+3 ≤ 45*b := by omega
  have cross := Nat.mul_le_mul bd estimate
  have b2 : b ≤ b*b := by simpa using Nat.mul_le_mul_left b one
  have op := solve_ops G x rhs
  dsimp only at op
  change _ ≤ 64*b^2
  nlinarith only [bd,br,cross,b2,op]

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton
