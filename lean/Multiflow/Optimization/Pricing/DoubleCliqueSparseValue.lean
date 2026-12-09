import Multiflow.Algorithm.PathRecovery.DoubleCliqueSparseWitness
import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! An additive-gap certificate on the actual boxed sparse LP suffices for
the exact doubled free-flow value and a minimizing physical labeling. The
comparison points below are used only in the proof, not in the value query. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseValue
open Island EdgePriceQuery AlgorithmArithmeticSparse SparseNewton
variable {n m : ℕ} {G : Network n m}

private def names (hn : 0<n) : (Finset.univ : Finset (Terminal n m)).Nonempty :=
  ⟨.inl ⟨0,hn⟩,Finset.mem_univ _⟩

private def cone (i : Coordinate n m) (p : Site n m) (t : Terminal n m) : ℚ :=
  terminalValue i t + (siteDist (natural t) p : ℚ)/2

/-- Extend each terminal coordinate to all finite labels by taking the
minimum of the corresponding distance cones on the label metric. -/
private def extend (hn : 0<n) (i : Coordinate n m) (p : Site n m) : ℚ :=
  Finset.univ.inf' (names hn) (cone i p)

private theorem extend_eq (hn : 0<n) (i : Coordinate n m) (t : Terminal n m) :
    extend hn i (natural t) = terminalValue i t := by
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ t)).trans_eq (by simp [cone,natural_self])
  · apply Finset.le_inf'
    intro s _
    have h : (terminalValue i t : ℚ) - terminalValue i s ≤ dist s t := by
      have a := (abs_le.mp (terminalValue_le i s t)).1
      exact_mod_cast (show terminalValue i t - terminalValue i s ≤ (dist s t : ℤ) by omega)
    simp only [cone,natural_distance,Nat.cast_mul,Nat.cast_ofNat]
    linarith

private theorem short (hn : 0<n) (i : Coordinate n m) (p q : Site n m) :
    |extend hn i p - extend hn i q| ≤ (siteDist p q : ℚ)/2 := by
  have oriented (a b : Site n m) : extend hn i a ≤ extend hn i b + (siteDist b a : ℚ)/2 := by
    obtain ⟨t,_,val⟩ := Finset.exists_mem_eq_inf' (names hn) (cone i b)
    have h := Finset.inf'_le (cone i a) (Finset.mem_univ t)
    have tri : (siteDist (natural t) a : ℚ) ≤ siteDist (natural t) b + siteDist b a := by
      exact_mod_cast siteDist_triangle (natural t) b a
    change extend hn i a ≤ cone i a t at h
    change extend hn i b = cone i b t at val
    rw [val]
    unfold cone at h ⊢
    linarith
  have f := oriented p q
  rw [siteDist_symm q p] at f
  have b := oriented q p
  apply abs_le.mpr
  constructor <;> linarith

private theorem box (hn : 0<n) (i : Coordinate n m) (p : Site n m) :
    -4 ≤ extend hn i p ∧ extend hn i p ≤ 4 := by
  obtain ⟨t,_,val⟩ := Finset.exists_mem_eq_inf' (names hn) (cone i p)
  change extend hn i p = cone i p t at val
  have bounds := terminalValue_bound i t
  have lo : (-1 : ℚ) ≤ terminalValue i t := by exact_mod_cast bounds.1
  have hi : (terminalValue i t : ℚ) ≤ 1 := by exact_mod_cast bounds.2
  have diam (a b : Site n m) : siteDist a b ≤ 4 := by
    cases a <;> cases b <;> simp [siteDist,leftPrice,rightPrice] <;> split_ifs <;> decide
  have dd : (siteDist (natural t) p : ℚ) ≤ 4 := by exact_mod_cast diam (natural t) p
  rw [val]
  unfold cone
  constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) (siteDist (natural t) p)]

def comparison (hn : 0<n) (f : Pinned G) : Vec (dim G) :=
  encode G (fun e => (edgeLength f e : ℚ)/2) (fun i v => extend hn i (f.val v))

theorem comparison_feasible (hn : 0<n) (f : Pinned G) :
    ∀ r ∈ rows G, 0 ≤ slack r (comparison hn f) := by
  apply encode_feasible
  · intro e
    have hi : (edgeLength f e : ℚ) ≤ 4 := by exact_mod_cast edgeLength_le_four f e
    constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) (edgeLength f e)]
  · exact fun i v => box hn i _
  · intro i t
    rw [f.property]
    exact extend_eq hn i t
  · exact fun i e => short hn i _ _

/-- The objective uses the same half-distance convention as the primal. -/
def cost (c : Fin G.nE → ℕ) (x : Vec (dim G)) : ℚ := ∑ e, length G x e * c e

theorem comparison_cost (hn : 0<n) (c : Fin G.nE → ℕ) (f : Pinned G) :
    2 * cost c (comparison hn f) = (bill c f : ℚ) := by
  unfold cost comparison bill
  simp only [encode_length,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Pinned entries are constants. Ordinary coordinates are translated from
the box by four. Looking up the cached owner takes one indexed read. -/
private def decode (owners : Vector (Option (Terminal n m)) G.nV) (x : Vec (dim G))
    (i : Coordinate n m) (v : Fin G.nV) : ℚ :=
  match owners[v.val] with
  | some t => terminalValue i t
  | none => x[(index G (.inr (i,v))).val] - 4

private theorem decode_spec (x : Vec (dim G)) (i : Coordinate n m) (v : Fin G.nV) :
    decode (Prepared.owners G) x i v = potential G x i v := by
  cases h : (Prepared.owners G)[v.val] with
  | some t =>
    obtain rfl := (Prepared.owner_some G v t).mp h
    simp [decode,h]
  | none =>
    simp [decode,h,potential,offset,fixed,(Prepared.owner_none G v).mp h]
    ring

/-- Materialize the signed coordinates once, so their use in the
root-distance and threshold scans only requires indexed reads. -/
def readPrices (x : Vec (dim G)) (ok : ∀ r ∈ rows G, 0 ≤ slack r x) : SparseWitness.Prices G :=
  let owners := Prepared.owners G
  let tab := Vector.ofFn fun a : Fin (k n m) =>
    Vector.ofFn (decode owners x (number.symm a))
  ⟨length G x, fun i v => tab[number i][v], by
    simpa [tab,owners,decode_spec] using prices G x ok⟩

theorem read_minimizes (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (x : Vec (dim G)) (ok : ∀ r ∈ rows G, 0 ≤ slack r x)
    (gap : ∀ y : Vec (dim G), (∀ r ∈ rows G, 0 ≤ slack r y) → 2*(cost c x - cost c y)<1) :
    (readPrices x ok).witness hn hm c ∈ minimizers G c := by
  apply SparseWitness.Prices.witness_minimizes
  intro f
  have small := gap _ (comparison_feasible hn f)
  have eq := comparison_cost hn c f
  have h : 2 * cost c x < (bill c f : ℚ) + 1 := by linarith
  dsimp only [readPrices]
  unfold cost at h
  exact_mod_cast h

/-- The two unit scales meet here: one unit in the lattice of integer
labeling bills is half a unit in the compact LP's ordinary flow objective. -/
def objectiveVector (G : Network n m) (c : Fin G.nE → ℕ) : Vec (dim G) :=
  Vector.ofFn fun j => match (index G).symm j with
    | .inl e => 2 * (c e : ℚ)
    | .inr _ => 0

theorem pairing_cost (c : Fin G.nE → ℕ) (x : Vec (dim G)) :
    pairing x (objectiveVector G c) = 2 * cost c x := by
  unfold pairing
  rw [← (index G).sum_comp]
  simp [Fintype.sum_sum_type, objectiveVector, cost, length, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Read an exact minimizing physical labeling from the metered Newton
direction's squared-decrement certificate, with no prior optimum supplied. -/
theorem read_centered (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (x : Vec (dim G)) (inside : Barrier.interior G x)
    (t : ℚ) (large : 2 * ((rows G).length : ℚ) < t)
    (center : Barrier.energy G x
      (Barrier.direction G x (Newton.scale t (objectiveVector G c))).value ≤ 1/64) :
    (readPrices x (fun r hr => (inside r hr).le)).witness hn hm c ∈ minimizers G c := by
  apply read_minimizes
  intro w feasible
  have gap := Barrier.scaled_gap_lt_one G inside (objectiveVector G c) w feasible t large center
  rw [pairing_cost, pairing_cost] at gap
  linarith

end Multiflow.DoubleClique.OptimizedPricing.SparseValue
