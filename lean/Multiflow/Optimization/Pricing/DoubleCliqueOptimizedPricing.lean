import Multiflow.Model.TerminalMetrics.DoubleCliqueTerminalDistances
import Mathlib.Data.Fintype.Sum

/-! Logarithmic-size potential formulation for pricing the free double-clique
metric. Each signed potential has one scalar per vertex and two inequalities
per physical edge. Projection to the edge-length variables is exact. -/
namespace Multiflow.DoubleClique.OptimizedPricing

variable {n m : ℕ}

abbrev Coordinate (n m : ℕ) :=
  Unit ⊕ (Fin (n.log2 + 1) ⊕ Fin (m.log2 + 1))

private def sign (b : Bool) : ℤ := if b then 1 else -1

/-- The bank coordinate separates opposite banks. Within a bank, one differing
bit separates two terminal names by distance two. -/
def terminalValue : Coordinate n m → Terminal n m → ℤ
  | .inl _, .inl _ => 0
  | .inl _, .inr _ => 1
  | .inr (.inl bit), .inl a => sign (a.val.testBit bit.val)
  | .inr (.inr bit), .inr b => sign (b.val.testBit bit.val)
  | _, _ => 0

private theorem bit_diff {k : ℕ} {a b : Fin k} (h : a ≠ b) :
    ∃ i : Fin (k.log2+1), a.val.testBit i.val ≠ b.val.testBit i.val := by
  by_contra! equal
  apply h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k.log2+1
  · exact equal ⟨i,hi⟩
  · have bound : k < 2^i := Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow (a.isLt.trans bound),
      Nat.testBit_lt_two_pow (b.isLt.trans bound)]

private theorem sign_diff {a b : Bool} (h : a ≠ b) : |sign a - sign b| = 2 := by
  cases a <;> cases b <;> simp_all [sign]

theorem terminalValue_le (i : Coordinate n m) (s t : Terminal n m) :
    |terminalValue i s - terminalValue i t| ≤ (dist s t : ℤ) := by
  rcases i with _ | (b|b) <;> cases s <;> cases t <;>
    simp only [terminalValue, dist, sign] <;> (try split_ifs) <;> simp_all

theorem terminalValue_attains (s t : Terminal n m) :
    ∃ i : Coordinate n m, |terminalValue i s - terminalValue i t| = (dist s t : ℤ) := by
  cases s with
  | inl a =>
    cases t with
    | inl b =>
      by_cases h : a = b
      · subst b; exact ⟨.inl (), by simp [terminalValue, dist]⟩
      · obtain ⟨j,hj⟩ := bit_diff h
        exact ⟨.inr (.inl j), by simpa [terminalValue, dist, h] using sign_diff hj⟩
    | inr b => exact ⟨.inl (), by norm_num [terminalValue,dist]⟩
  | inr a =>
    cases t with
    | inl b => exact ⟨.inl (), by norm_num [terminalValue,dist]⟩
    | inr b =>
      by_cases h : a = b
      · subst b; exact ⟨.inl (), by simp [terminalValue, dist]⟩
      · obtain ⟨j,hj⟩ := bit_diff h
        exact ⟨.inr (.inr j), by simpa [terminalValue, dist, h] using sign_diff hj⟩

/-- In an edge row the only variables are its two endpoint potentials and
its physical length. Terminal equalities may be eliminated by substitution. -/
def FeasiblePrices (G : Network n m) (l : Fin G.nE → ℝ)
    (φ : Coordinate n m → Fin G.nV → ℝ) : Prop :=
  (∀ e, 0 ≤ l e) ∧
  (∀ i t, φ i (G.terminal t) = terminalValue i t) ∧
  ∀ i e, |φ i (G.edge e).1 - φ i (G.edge e).2| ≤ l e

/-- The sparse potential LP has exactly the same possible physical lengths
as the path dual, also on disconnected multigraphs. -/
theorem admissible_iff (G : Network n m) (hn : 0 < n) (l : Fin G.nE → ℝ) :
    Admissible G l ↔ ∃ φ, FeasiblePrices G l φ := by
  constructor
  · intro adm
    classical
    obtain ⟨d,_,_,own,sep,edge,_,_⟩ := exists_terminal_distances adm
    let entry (i : Coordinate n m) (v : Fin G.nV) (t : Terminal n m) :=
      (terminalValue i t : ℝ) + d t v
    have ne : (Finset.univ : Finset (Terminal n m)).Nonempty :=
      ⟨.inl ⟨0,hn⟩, Finset.mem_univ _⟩
    have minimum (i) (v) : ∃ a, ∀ t, entry i v a ≤ entry i v t := by
      obtain ⟨a,_,least⟩ := Finset.univ.exists_min_image (entry i v) ne
      exact ⟨a, fun t => least t (Finset.mem_univ _)⟩
    choose a least using minimum
    let φ (i) (v) := entry i v (a i v)
    refine ⟨φ,adm.1,?_,?_⟩
    · intro i t
      have upper := least i (G.terminal t) t
      have lower := terminalValue_le i t (a i (G.terminal t))
      have sym : dist t (a i (G.terminal t)) = dist (a i (G.terminal t)) t := by
        cases t <;> cases a i (G.terminal _) <;> simp [dist, eq_comm]
      rw [sym] at lower
      have lower' : (terminalValue i t : ℝ) - terminalValue i (a i (G.terminal t)) ≤
          dist (a i (G.terminal t)) t := by
        exact_mod_cast (abs_le.mp lower).2
      dsimp [φ,entry] at upper ⊢
      rw [own t, add_zero] at upper
      exact upper.antisymm (by linarith only [lower', sep (a i (G.terminal t)) t])
    · intro i e
      have leanTo (u v : Fin G.nV) (h : ∀ t, d t u - d t v ≤ l e) :
          φ i u - φ i v ≤ l e := by
        have le := least i u (a i v)
        dsimp [φ,entry] at le ⊢
        linarith only [le, h (a i v)]
      apply abs_le.mpr
      exact ⟨by linarith only [leanTo (G.edge e).2 (G.edge e).1 (fun t => by linarith only [(abs_le.mp (edge t e)).1])],
        leanTo _ _ (fun t => (abs_le.mp (edge t e)).2)⟩
  · rintro ⟨φ,nn,pin,edge⟩
    refine ⟨nn,fun p => ?_⟩
    obtain ⟨i,attains⟩ := terminalValue_attains p.src p.dst
    have path (f : Fin G.nV → ℝ)
        (hf : ∀ e u v, G.Joins e u v → f v - f u ≤ l e) :
        f (G.terminal p.dst) - f (G.terminal p.src) ≤ pathLength l p := by
      rw [pathLength_eq_steps]
      exact potential_bound l f hf _ p.walksTo
    have lip (e u v) (h : G.Joins e u v) : |φ i v - φ i u| ≤ l e := by
      rcases h with h|h
      · simpa [h,abs_sub_comm] using edge i e
      · simpa [h] using edge i e
    have pos := path (φ i) (fun e u v h => (abs_le.mp (lip e u v h)).2)
    have neg := path (fun v => -φ i v) (fun e u v h => by
      dsimp; linarith only [(abs_le.mp (lip e u v h)).1])
    simp only [pin] at pos neg
    have eq : |(terminalValue i p.src : ℝ) - terminalValue i p.dst| =
        (dist p.src p.dst : ℝ) := by exact_mod_cast attains
    rw [← eq]
    apply abs_le.mpr
    constructor <;> linarith only [pos,neg]

theorem terminalValue_bound (i : Coordinate n m) (t : Terminal n m) :
    -1 ≤ terminalValue i t ∧ terminalValue i t ≤ 1 := by
  rcases i with _ | (b|b) <;> cases t <;> simp only [terminalValue,sign] <;>
    (try split_ifs) <;> decide

private noncomputable def clip (x : ℝ) := max (min x 1) (-1)

private theorem clip_bounds (x : ℝ) : -1 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_right _ _,max_le (min_le_right _ _) (by norm_num)⟩

private theorem clip_nonexpanding (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] using
    abs_min_sub_min_le_max x 1 y 1

/-- Every admissible length vector can be capped at two, without increasing
the nonnegative capacity objective. A feasible potential then lies in [-1,1]
even on components with no terminals. -/
theorem bounded_prices (G : Network n m) (hn : 0 < n) (l : Fin G.nE → ℝ)
    (adm : Admissible G l) :
    ∃ φ, FeasiblePrices G (fun e => min (l e) 2) φ ∧
      ∀ i v, -1 ≤ φ i v ∧ φ i v ≤ 1 := by
  obtain ⟨φ,nn,pin,edge⟩ := (admissible_iff G hn l).mp adm
  refine ⟨fun i v => clip (φ i v),⟨fun e => le_min (nn e) (by norm_num),?_,?_⟩,
    fun i v => clip_bounds _⟩
  · intro i t
    change clip (φ i (G.terminal t)) = _
    rw [pin]
    have lo : (-1 : ℝ) ≤ terminalValue i t := by exact_mod_cast (terminalValue_bound i t).1
    have hi : (terminalValue i t : ℝ) ≤ 1 := by exact_mod_cast (terminalValue_bound i t).2
    simp [clip,min_eq_left hi,max_eq_left lo]
  · intro i e
    apply le_min ((clip_nonexpanding _ _).trans (edge i e))
    have u := clip_bounds (φ i (G.edge e).1)
    have v := clip_bounds (φ i (G.edge e).2)
    apply abs_le.mpr
    constructor <;> linarith only [u.1,u.2,v.1,v.2]

/-- Ordinary vertices start at zero. The terminal lookup uses the original
injective terminal numbering, including on graphs with isolated terminals. -/
def startPotential (G : Network n m) (i : Coordinate n m) (v : Fin G.nV) : ℤ :=
  ∑ t : Terminal n m, if G.terminal t = v then terminalValue i t else 0

theorem start_pin (G : Network n m) (i : Coordinate n m) (t : Terminal n m) :
    startPotential G i (G.terminal t) = terminalValue i t := by
  simp [startPotential, G.terminal_injective.eq_iff]

private theorem start_bounds (G : Network n m) (i : Coordinate n m) (v : Fin G.nV) :
    -1 ≤ startPotential G i v ∧ startPotential G i v ≤ 1 := by
  by_cases term : ∃ t, G.terminal t = v
  · obtain ⟨t,rfl⟩ := term
    simpa only [start_pin] using terminalValue_bound i t
  · have zero : startPotential G i v = 0 := Finset.sum_eq_zero fun t _ =>
      if_neg (fun h => term ⟨t,h⟩)
    rw [zero]; decide

/-- With edge lengths three, the integer starting point has at least one unit
of slack in every edge row and every box row (lengths in [0,4], potentials in
[-2,2]). The terminal equalities hold exactly. -/
theorem start_margin (G : Network n m) :
    (∀ i t, startPotential G i (G.terminal t) = terminalValue i t) ∧
    (∀ i v, -2 + 1 ≤ startPotential G i v ∧ startPotential G i v + 1 ≤ 2) ∧
    (∀ i e, |startPotential G i (G.edge e).1 - startPotential G i (G.edge e).2| + 1 ≤ 3) := by
  refine ⟨start_pin G,?_,?_⟩
  · intro i v
    have := start_bounds G i v
    omega
  · intro i e
    have u := start_bounds G i (G.edge e).1
    have v := start_bounds G i (G.edge e).2
    have h : |startPotential G i (G.edge e).1 - startPotential G i (G.edge e).2| ≤ 2 :=
      abs_le.mpr ⟨by omega,by omega⟩
    omega

/-- Counts prior to eliminating terminal equalities. Each absolute edge
inequality stands for its two linear orientations. -/
theorem size (G : Network n m) :
    let k := 1 + (n.log2+1) + (m.log2+1)
    Fintype.card (Fin G.nE ⊕ (Coordinate n m × Fin G.nV)) = G.nE + k*G.nV ∧
    Fintype.card (Coordinate n m × Fin G.nE × Bool) = 2*k*G.nE ∧
    Fintype.card (Coordinate n m × Terminal n m) = k*(n+m) := by
  simp [Coordinate, Terminal, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm]

end Multiflow.DoubleClique.OptimizedPricing
