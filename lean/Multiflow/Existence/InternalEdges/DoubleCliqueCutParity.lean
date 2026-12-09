import Multiflow.Existence.InternalEdges.DoubleCliqueIslandRows
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! Physical cuts and the integer row constants at an island in the free
double-clique metric proof. Edge sums range over the original edge identifiers,
so a loop contributes twice to its vertex degree and zero to a cut. -/
namespace Multiflow.DoubleClique.CutParity

variable {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

/-- Capacity of the exposed stub of one edge. -/
def stub (U : Finset (Fin G.nV)) (e : Fin G.nE) : ℕ :=
  if (G.edge e).1 ∈ U then
    (if (G.edge e).2 ∈ U then 0 else c e)
  else if (G.edge e).2 ∈ U then c e else 0

def cut (U : Finset (Fin G.nV)) : ℕ := ∑ e, stub G c U e

def internal (U : Finset (Fin G.nV)) : ℕ :=
  ∑ e, if (G.edge e).1 ∈ U ∧ (G.edge e).2 ∈ U then c e else 0

/-- Weighted handshaking for a vertex set of the physical multigraph. -/
theorem degree_sum (U : Finset (Fin G.nV)) :
    ∑ v ∈ U, degree G c v = 2 * internal G c U + cut G c U := by
  classical
  unfold degree internal cut
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib]
  by_cases h : (G.edge e).1 ∈ U <;> by_cases k : (G.edge e).2 ∈ U <;>
    simp [stub, h, k, two_mul]

/-- Every vertex of an island is ordinary before cutting out its stubs. -/
theorem even_cut (U : Finset (Fin G.nV)) (hG : InnerEuler G c)
    (hU : ∀ v ∈ U, ∀ t, v ≠ G.terminal t) : Even (cut G c U) := by
  classical
  have hs : ∀ (S : Finset (Fin G.nV)),
      (∀ v ∈ S, Even (degree G c v)) → Even (∑ v ∈ S, degree G c v) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a S)).add (ih fun v hv => h v (Finset.mem_insert_of_mem hv))
  obtain ⟨k, hk⟩ := hs U (fun v hv => hG v (hU v hv))
  rw [degree_sum] at hk
  exact ⟨k - internal G c U, by omega⟩

/-- At zero red sleeve share, each physical boundary stub has one root
label. True terminal stubs retain their labels and sleeves take their blue label. -/
def rootLoad {p q : ℕ} (U : Finset (Fin G.nV)) (label : Fin G.nE → Terminal p q)
    (t : Terminal p q) : ℕ :=
  ∑ e, if label e = t then stub G c U e else 0

theorem sum_rootLoad {p q : ℕ} (U : Finset (Fin G.nV)) (label : Fin G.nE → Terminal p q) :
    (∑ i, rootLoad G c U label (.inl i)) + (∑ j, rootLoad G c U label (.inr j)) =
      cut G c U := by
  classical
  rw [← Fintype.sum_sum_type]
  unfold rootLoad cut
  rw [Finset.sum_comm]
  simp

/-- The integer constant of the red or blue dominance row, total stub mass
minus twice the mass of its chosen root. -/
def signedRow {k : ℕ} (load : Fin k → ℕ) (i : Fin k) : ℤ :=
  ((∑ j, load j : ℕ) : ℤ) - 2 * (load i : ℤ)

theorem signedRow_real {k : ℕ} (load : Fin k → ℕ) (i : Fin k) :
    (signedRow load i : ℝ) = Island.dominance (fun j => (load j : ℝ)) i := by
  simp [signedRow, Island.dominance]

/-- Both row transformations (and the pure midpoint difference) have integral
right-hand sides because their two source rows have the same parity. -/
theorem integral_row_halves {p q : ℕ} (U : Finset (Fin G.nV)) (hG : InnerEuler G c)
    (hU : ∀ v ∈ U, ∀ t, v ≠ G.terminal t) (label : Fin G.nE → Terminal p q)
    (i : Fin p) (j : Fin q) :
    let R := signedRow (fun a => rootLoad G c U label (.inl a)) i
    let B := signedRow (fun b => rootLoad G c U label (.inr b)) j
    ∃ p q : ℤ, R + B = 2 * p ∧ R - B = 2 * q := by
  obtain ⟨d, hd⟩ := even_cut G c U hG hU
  have hmass := sum_rootLoad G c U label
  rw [hd] at hmass
  let L := fun a : Fin p => rootLoad G c U label (.inl a)
  let M := fun b : Fin q => rootLoad G c U label (.inr b)
  have hz : ((∑ a, L a : ℕ) : ℤ) + ((∑ b, M b : ℕ) : ℤ) = (d : ℤ) + d := by
    exact_mod_cast hmass
  change ∃ p q : ℤ, signedRow L i + signedRow M j = 2*p ∧
    signedRow L i - signedRow M j = 2*q
  refine ⟨(d : ℤ) - L i - M j, (d : ℤ) - (∑ b, M b : ℕ) - L i + M j, ?_, ?_⟩ <;>
    unfold signedRow <;> omega

section SleeveRows

variable {E : Type*} [Fintype E]

def rootSign {k : ℕ} (owner assigned : Fin k) : ℝ :=
  if assigned = owner then -1 else 1

/-- Reassign an amount at each labeled sleeve to its assigned root. The amount
is negative when withdrawing blue share. -/
noncomputable def shift {k : ℕ} (base : Fin k → ℕ) (assign : E → Fin k)
    (amount : E → ℝ) (i : Fin k) : ℝ :=
  (base i : ℝ) + ∑ e, if assign e = i then amount e else 0

theorem shifted_dominance {k : ℕ} (base : Fin k → ℕ) (assign : E → Fin k)
    (amount : E → ℝ) (i : Fin k) :
    Island.dominance (shift base assign amount) i =
      (signedRow base i : ℝ) + ∑ e, rootSign i (assign e) * amount e := by
  classical
  rw [signedRow_real]
  unfold Island.dominance shift
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset E))]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have contribution (e : E) : rootSign i (assign e) * amount e =
      amount e - 2 * (if assign e = i then amount e else 0) := by
    by_cases h : assign e = i <;> simp [rootSign, h]
    ring
  simp_rw [contribution]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The plus row is the half-sum of red and blue dominance rows. The other
row is the half-difference. Because the two shares sum to one, the blue
sleeve coefficient has the opposite sign of its blue root sign. -/
noncomputable def transformed {p q : ℕ} (plus : Bool) (a i : Fin p) (b j : Fin q)
    (weight : ℝ) : ℝ :=
  if plus then (rootSign a i - rootSign b j) / 2 * weight
  else (rootSign a i + rootSign b j) / 2 * weight

theorem transformed_columns {p q : ℕ} (a i : Fin p) (b j : Fin q) (w : ℝ) :
    (transformed true a i b j w = 0 ∧
      (transformed false a i b j w = w ∨ transformed false a i b j w = -w)) ∨
    (transformed false a i b j w = 0 ∧
      (transformed true a i b j w = w ∨ transformed true a i b j w = -w)) := by
  by_cases h : i = a <;> by_cases k : j = b <;> simp [transformed, rootSign, h, k]
  all_goals ring_nf
  all_goals simp

/-- For any common zero of the two dominance rows, each transformed row
evaluates to an integer. In particular this supplies the integer RHS used by
the incidence rank argument at the all-half profile. Amounts are physical
stub capacities times the red fractions on the selected sleeves. -/
theorem tight_rows_integerRhs {p q : ℕ} (U : Finset (Fin G.nV))
    (hG : InnerEuler G c) (hU : ∀ v ∈ U, ∀ t, v ≠ G.terminal t)
    (sleeve : Fin G.nE → Bool) (fixed : Fin G.nE → Terminal p q)
    (red : Fin G.nE → Fin p) (blue : Fin G.nE → Fin q)
    (a : Fin p) (b : Fin q) (x : Fin G.nE → ℝ) :
    let zero := fun e => if sleeve e then Sum.inr (blue e) else fixed e
    let L := fun i => rootLoad G c U zero (.inl i)
    let M := fun j => rootLoad G c U zero (.inr j)
    let w := fun e => if sleeve e then (stub G c U e : ℝ) else 0
    Island.dominance (shift L red (fun e => w e * x e)) a = 0 →
    Island.dominance (shift M blue (fun e => -(w e * x e))) b = 0 →
    ∀ plus, ∃ z : ℤ, ∑ e, transformed plus a (red e) b (blue e) (w e) * x e = (z : ℝ) := by
  dsimp only
  let zero := fun e => if sleeve e then Sum.inr (blue e) else fixed e
  let L := fun i => rootLoad G c U zero (.inl i)
  let M := fun j => rootLoad G c U zero (.inr j)
  let w := fun e => if sleeve e then (stub G c U e : ℝ) else 0
  intro hL hM plus
  rw [shifted_dominance] at hL hM
  change (signedRow L a : ℝ) + (∑ e, rootSign a (red e) * (w e * x e)) = 0 at hL
  change (signedRow M b : ℝ) + (∑ e, rootSign b (blue e) * -(w e * x e)) = 0 at hM
  obtain ⟨u,v,hu,hv⟩ := integral_row_halves G c U hG hU zero a b
  change signedRow L a + signedRow M b = 2*u at hu
  change signedRow L a - signedRow M b = 2*v at hv
  have hsum : (signedRow L a : ℝ) + (signedRow M b : ℝ) = 2*(u : ℝ) := by exact_mod_cast hu
  have hdiff : (signedRow L a : ℝ) - (signedRow M b : ℝ) = 2*(v : ℝ) := by exact_mod_cast hv
  change ∃ z : ℤ, ∑ e, transformed plus a (red e) b (blue e) (w e) * x e = (z : ℝ)
  cases plus
  · refine ⟨-v,?_⟩
    have each (e) : transformed false a (red e) b (blue e) (w e) * x e =
        (rootSign a (red e) * (w e * x e) - rootSign b (blue e) * -(w e * x e)) / 2 := by
      simp only [transformed, Bool.false_eq_true, if_false]
      ring
    simp_rw [each]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Int.cast_neg]
    linarith
  · refine ⟨-u,?_⟩
    have each (e) : transformed true a (red e) b (blue e) (w e) * x e =
        (rootSign a (red e) * (w e * x e) + rootSign b (blue e) * -(w e * x e)) / 2 := by
      simp only [transformed, if_true]
      ring
    simp_rw [each]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Int.cast_neg]
    linarith

end SleeveRows

section DoubledIsland

variable {p q : ℕ}

abbrev LocalVertex (U : Finset (Fin G.nV)) (p q : ℕ) :=
  (↥U) ⊕ Terminal p q

/-- Consecutive IDs retain both physical copies of every edge. -/
def copyNumber : (Fin G.nE × Bool) ≃ Fin (Fintype.card (Fin G.nE × Bool)) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (by simp))

/-- Number ordinary island vertices in their original order, then the
red and blue terminal roots in their given orders. -/
def vertexNumber (U : Finset (Fin G.nV)) (p q : ℕ) :
    LocalVertex G U p q ≃ Fin (Fintype.card (LocalVertex G U p q)) :=
  ((Equiv.sumCongr (U.orderIsoOfFin rfl).symm.toEquiv finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by simp [LocalVertex,Terminal]))

def endpoint (U : Finset (Fin G.nV)) (t : Terminal p q) (v : Fin G.nV) :
    LocalVertex G U p q :=
  if h : v ∈ U then .inl ⟨v, h⟩ else .inr t

private theorem endpoint_eq (U : Finset (Fin G.nV)) (t : Terminal p q)
    (v : Fin G.nV) (u : ↥U) :
    endpoint G U t v = .inl u ↔ v = u.val := by
  by_cases h : v ∈ U
  · simp [endpoint, h, Subtype.ext_iff]
  · have hn : v ≠ u.val := by
      rintro rfl
      exact h u.property
    simp [endpoint, h, hn]

/-- Split each doubled edge into two named copies. If an endpoint is outside
the island, its copy goes to the assigned stub root. The two sleeve copies
can go to different roots, including roots formed by merging several labels. -/
def localNetwork (U : Finset (Fin G.nV))
    (label : Fin G.nE → Bool → Terminal p q) : Network p q where
  nV := Fintype.card (LocalVertex G U p q)
  nE := Fintype.card (Fin G.nE × Bool)
  edge k :=
    let a := (copyNumber G).symm k
    let f := vertexNumber G U p q
    (f (endpoint G U (label a.1 a.2) (G.edge a.1).1),
     f (endpoint G U (label a.1 a.2) (G.edge a.1).2))
  terminal t := (vertexNumber G U p q) (.inr t)
  terminal_injective := (vertexNumber G U p q).injective.comp Sum.inr_injective

/-- Both copies have the original capacity, except for discarded edges lying
entirely outside the island, which have zero capacity. -/
def localCap (U : Finset (Fin G.nV))
    (label : Fin G.nE → Bool → Terminal p q) (k : Fin (localNetwork G U label).nE) : ℕ :=
  let e := ((copyNumber G).symm k).1
  if (G.edge e).1 ∈ U ∨ (G.edge e).2 ∈ U then c e else 0

private theorem sum_copies (U : Finset (Fin G.nV))
    (label : Fin G.nE → Bool → Terminal p q) (f : Fin (localNetwork G U label).nE → ℕ) :
    ∑ k, f k = ∑ e, ∑ b, f ((copyNumber G) (e,b)) := by
  calc
    _ = ∑ a, f ((copyNumber G) a) :=
      ((copyNumber G).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- The degree at each ordinary vertex is exactly its doubled physical
degree even after sleeve splitting and arbitrary boundary-root merging. -/
theorem doubled_local_degree (U : Finset (Fin G.nV))
    (label : Fin G.nE → Bool → Terminal p q) (u : ↥U) :
    degree (localNetwork G U label) (localCap G c U label)
        ((vertexNumber G U p q) (.inl u)) =
      2 * degree G c u.val := by
  classical
  unfold degree
  rw [sum_copies G U label]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [localNetwork, localCap, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq,
    endpoint_eq, Fintype.sum_bool]
  by_cases h : (G.edge e).1 = u.val <;> by_cases k : (G.edge e).2 = u.val <;>
    simp [h, k, u.property, two_mul]

theorem doubled_local_innerEuler (U : Finset (Fin G.nV))
    (label : Fin G.nE → Bool → Terminal p q) :
    InnerEuler (localNetwork G U label) (localCap G c U label) := by
  intro v hv
  obtain ⟨z, rfl⟩ := (vertexNumber G U p q).surjective v
  cases z with
  | inl u =>
    rw [doubled_local_degree, two_mul]
    exact ⟨_, rfl⟩
  | inr t => exact (hv t rfl).elim

/-- A local root sees exactly its assigned copies of the boundary stubs.
This counts true-terminal arms twice when both copies take the same label,
and counts one copy on each side of a split sleeve. -/
theorem doubled_root_degree (U : Finset (Fin G.nV))
    (label : Fin G.nE → Bool → Terminal p q) (t : Terminal p q) :
    degree (localNetwork G U label) (localCap G c U label)
        ((localNetwork G U label).terminal t) =
      rootLoad G c U (fun e => label e true) t +
      rootLoad G c U (fun e => label e false) t := by
  classical
  unfold degree rootLoad
  rw [sum_copies G U label, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : (G.edge e).1 ∈ U <;> by_cases hv : (G.edge e).2 ∈ U <;>
    simp [localNetwork, localCap, endpoint, Fintype.sum_bool, stub, hu, hv]

end DoubledIsland

end Multiflow.DoubleClique.CutParity
