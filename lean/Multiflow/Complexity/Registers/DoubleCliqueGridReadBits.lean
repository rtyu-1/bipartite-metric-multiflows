import Multiflow.Complexity.Rounding.DoubleCliqueCompactDecodeBits

/-! The original solver first tries to express its certified rows on the
half-integral grid. It tests a common multiplier, then tests row weights
separately if needed. The certificate bit bound controls every product
used in those tests, including candidates that fail. -/
namespace Multiflow.GridReadPrivate
open private scale from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
private abbrev scaleCounts {n m : ℕ} {G : DoubleClique.Network n m} (q : ℕ)
    (ps : DoubleClique.GeneratorAssembly.Counts G) := scale q ps
end Multiflow.GridReadPrivate

namespace Multiflow.DoubleClique.GridReadBits
open Multiflow.GridReadPrivate
open CompactTightSystem CompactTightRead CompactBasisRead Island Island.EdgePriceQuery
open GeneratorAssembly RawPaths
open private multiple boundedRows parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight

variable {n m : ℕ} {G : Network n m}

private theorem multiple_le (d x k q : ℕ) (found : (multiple d x k).value=some q) : q≤k := by
  induction k with
  | zero =>
    simp only [multiple] at found
    split at found <;> simp_all
  | succ i ih =>
    simp only [multiple] at found
    split at found
    · exact (Option.some.inj found) ▸ le_rfl
    · exact (ih found).trans (Nat.le_succ i)

private theorem scale_le (q K : ℕ) (ps : Counts G) (bounded : ∀ p∈ps,p.2≤K) :
    ∀ p∈(scaleCounts (G:=G) q ps).value,p.2≤q*K := by
  induction ps with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons p ps ih =>
    intro r mem
    rcases List.mem_cons.mp mem with h|h
    · exact h ▸ Nat.mul_le_mul_left q (bounded p List.mem_cons_self)
    · exact ih (fun s h => bounded s (.tail _ h)) r h

private theorem per_row_le (d k : ℕ) (ps qs : Counts G) (ok : (boundedRows d k ps).value=some qs) :
    ∀ p∈qs,p.2≤k := by
  induction ps generalizing qs with
  | nil => simp [boundedRows] at ok; subst qs; simp
  | cons p ps ih =>
    cases chk : (multiple d (k*p.2) k).value with
    | none => simp [boundedRows,chk] at ok
    | some w =>
      cases tail : (boundedRows d k ps).value with
      | none => simp [boundedRows,chk,tail] at ok
      | some zs =>
        simp [boundedRows,chk,tail] at ok
        subst qs
        intro r hr
        rcases List.mem_cons.mp hr with h|h
        · exact h ▸ multiple_le _ _ _ _ chk
        · exact ih _ tail r h

/-- When the common test succeeds the scale factor is at most the requested
grid. Otherwise each surviving per-row candidate is itself at most the grid. -/
theorem rows_le (d k K : ℕ) (pos : 0<K) (ps qs : Counts G) (small : ∀ p∈ps,p.2≤K)
    (ok : (GridReweight.rows d k ps).value=some qs) : ∀ p∈qs,p.2≤k*K := by
  cases common : (multiple d k k).value with
  | none =>
    simp only [GridReweight.rows,common] at ok
    intro p mem
    exact (per_row_le d k ps qs ok p mem).trans (Nat.le_mul_of_pos_right _ pos)
  | some q =>
    simp only [GridReweight.rows,common,Option.some.injEq] at ok
    subst qs
    intro p mem
    exact (scale_le q K ps small p mem).trans (Nat.mul_le_mul_right _ (multiple_le _ _ _ _ common))

/-- Numeric inputs, comparison and scale products, and the output of the
actual grid attempt. Every tested multiplier lies in the indicated range. -/
def Registers (k K : ℕ) (hk : 0<k) (c : E G → ℕ) (a : Answer G) (ok : a.check c=true) : Prop :=
  let ps := (parsed c a ok).value.val
  a.pathDen≤K ∧
    (∀ p∈ps, p.2≤K ∧ k*p.2≤k*K) ∧
    (∀ q≤k,q*a.pathDen≤k*K ∧ ∀ p∈ps,q*p.2≤k*K) ∧
    ∀ qs, (GridReweight.attempt hk c a ok).value=some qs → ∀ p∈qs.val,p.2≤k*K

private theorem registers (k K : ℕ) (hk : 0<k) (pos : 0<K) (c : E G → ℕ) (a : Answer G)
    (ok : a.check c=true) (den : a.pathDen≤K) (small : ∀ p∈(parsed c a ok).value.val,p.2≤K) :
    Registers k K hk c a ok := by
  refine ⟨den,fun p mem => ⟨small p mem,Nat.mul_le_mul_left _ (small p mem)⟩,
    fun q hq => ⟨Nat.mul_le_mul hq den,fun p hp => Nat.mul_le_mul hq (small p hp)⟩,?_⟩
  intro qs hit
  unfold GridReweight.attempt at hit
  dsimp only at hit
  split at hit
  · cases hit
  · rename_i ts gr
    cases hit
    exact rows_le _ _ _ pos _ _ small gr

/-- Every parsed path carries the units of its own serialized record.
This connects the integer comparison loop directly to the certificate. -/
theorem checked_registers (k K : ℕ) (hk : 0<k) (pos : 0<K) (c : E G → ℕ) (a : Answer G)
    (ok : a.check c=true) (den : a.pathDen≤K) (small : ∀ r∈a.paths,r.units≤K) :
    Registers k K hk c a ok := by
  apply registers _ _ hk pos _ _ _ den
  intro p mem
  have renderEq := RawPaths.parse_render _ (parsed c a ok).value.property.1
  exact small (render p) (renderEq ▸ List.mem_map_of_mem mem)

theorem physical_registers (hn : 0<n) (hm : 0<m) (c : E G → ℕ) (k : ℕ) (hk : 0<k) :
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) (Finset.univ.sup c).size
    let cert := RoundedOriginalSolver.certificate hn hm c
    Registers k (2^H) hk c cert.val cert.property := by
  obtain ⟨pos,den,rows⟩ := CompactDecodeBits.physical_weights hn hm c
  exact checked_registers _ _ hk (pos.trans_le den) _ _ _ den (fun r hr => (rows r hr).1)

/-- The product tests in the general solver use grid two on the exact doubled
table. Hence they add only one exponent to the original rational-weight bound. -/
theorem general_registers (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) ((Finset.univ.sup c).size+1)
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let cert := RoundedOriginalSolver.certificate hn hm d
    Registers 2 (2^H) (by decide) d cert.val cert.property := by
  obtain ⟨pos,den,rows⟩ := CompactDecodeBits.general_weights hn hm c
  exact checked_registers _ _ (by decide) (pos.trans_le den) _ _ _ den (fun r hr => (rows r hr).1)

end Multiflow.DoubleClique.GridReadBits
