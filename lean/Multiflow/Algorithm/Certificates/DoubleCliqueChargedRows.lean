import Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal

/-! Bound the number of rows in the actual original-capacity answer by
the charge of the same call. On an immediate return the grid converter
handled every returned row. On a generator return the output writer did. -/
namespace Multiflow.DoubleClique.ChargedRows

open GeneratorAssembly ClassifiedOriginal CapacityRays SparseCapacityReduction Island.EdgePriceQuery
open private GridReweight.scale GridReweight.multiple GridReweight.boundedRows
  GridReweight.parsed GridReweight.attempt_ops from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
open private ClassifiedOriginal.assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction

variable {n m : ℕ} {G : Network n m}

private theorem scale_length (q : ℕ) (xs : Counts G) :
    (GridReweight.scale q xs).value.length = (GridReweight.scale q xs).ops := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [GridReweight.scale,List.length_cons,ih]

private theorem bounded_length (d k : ℕ) (xs : Counts G) :
    ∀ ys, (GridReweight.boundedRows d k xs).value=some ys →
      ys.length≤(GridReweight.boundedRows d k xs).ops := by
  induction xs with
  | nil =>
    intro ys hit
    obtain rfl := Option.some.inj hit
    exact Nat.zero_le _
  | cons a xs ih =>
    intro ys hit
    cases first : (GridReweight.multiple d (k*a.2) k).value with
    | none => simp [GridReweight.boundedRows,first] at hit
    | some w =>
      cases tail : (GridReweight.boundedRows d k xs).value with
      | none => simp [GridReweight.boundedRows,first,tail] at hit
      | some zs =>
        simp only [GridReweight.boundedRows,first,tail] at hit
        change some ((a.1,w)::zs)=some ys at hit
        have eq := Option.some.inj hit
        subst ys
        have paid := ih zs tail
        simp only [GridReweight.boundedRows,first,List.length_cons]
        omega

private theorem rows_length (d k : ℕ) (xs ys : Counts G)
    (hit : (GridReweight.rows d k xs).value=some ys) :
    ys.length≤(GridReweight.rows d k xs).ops := by
  cases den : (GridReweight.multiple d k k).value with
  | none =>
    simp only [GridReweight.rows,den] at hit ⊢
    exact (bounded_length d k xs ys hit).trans (Nat.le_add_left ..)
  | some q =>
    simp only [GridReweight.rows,den,Option.some.injEq] at hit
    subst ys
    simp only [GridReweight.rows,den,scale_length]
    exact Nat.le_add_left ..

private theorem attempt_length {k : ℕ} (hk : 0<k) (c : Fin G.nE→ℕ)
    (a : Answer G) (ok : a.check c=true) (out : GridReweight.Output G c k)
    (found : (GridReweight.attempt hk c a ok).value=some out) :
    out.val.length≤(GridReweight.attempt hk c a ok).ops := by
  rw [GridReweight.attempt_ops]
  simp only [GridReweight.attempt] at found
  split at found
  · contradiction
  · rename_i ys hit
    cases found
    exact (rows_length _ _ _ ys hit).trans (Nat.le_add_left ..)

private theorem join_length {α : Type*} (w : α→ℕ) (paths : α→Counts G) (xs : List α) :
    (WeightedOutput.join w paths xs).1.length≤(WeightedOutput.join w paths xs).2 := by
  obtain ⟨same,paid⟩ := WeightedOutput.join_spec w paths xs
  rw [same,paid]
  let raw := xs.flatMap fun a => multiply (w a) (paths a)
  change (raw.filter _).length≤2*raw.length
  exact (List.length_filter_le ..).trans (by omega)

private theorem assembled_length {p : ℕ} {c : Fin G.nE→ℕ} {l : Fin G.nE→ℝ}
    (solve : UnitMethod n m) {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    let out := ClassifiedOriginal.assembleWith solve r adm
    out.answer.val.length≤out.outputOps := by
  apply join_length

/-- The early grid test or the final writer accounts for every returned row. -/
theorem euler_charges (solve : UnitMethod n m) (G : Network n m) (c : Fin G.nE→ℕ)
    (even : InnerEuler G c) :
    let out := ClassifiedOriginal.eulerWith solve G c even
    out.answer.val.length≤out.initialOps+out.outputOps := by
  let cert := StrongBackendDispatch.certified G c
  let check := GridReweight.attempt (by decide : 0<2) c cert.value.val cert.value.property
  dsimp only
  unfold ClassifiedOriginal.eulerWith
  dsimp only
  cases hit : (GridReweight.attempt (by decide : 0<2) c cert.value.val cert.value.property).value with
  | some out =>
    change out.val.length≤cert.ops+check.ops+0
    have bound := attempt_length (by decide : 0<2) c cert.value.val cert.value.property out hit
    change out.val.length≤check.ops at bound
    omega
  | none =>
    let a := initial G cert.value.val
    let ok := check_initial G c _ cert.value.property
    let pieces := prepareCone c even a ok
    let assembled := ClassifiedOriginal.assembleWith (S:=pieces.setup.value) solve
      pieces.generators (admissible a ok)
    change assembled.answer.val.length≤cert.ops+check.ops+assembled.outputOps
    exact (assembled_length solve pieces.generators (admissible a ok)).trans (Nat.le_add_left ..)

theorem euler (solve : UnitMethod n m) (G : Network n m) (c : Fin G.nE→ℕ) (even : InnerEuler G c) :
    let out := ClassifiedOriginal.eulerWith solve G c even
    out.answer.val.length≤out.toCharges.ops := by
  have paid := euler_charges solve G c even
  dsimp only at paid ⊢
  unfold Charges.ops
  omega

theorem general (solve : UnitMethod n m) (G : Network n m) (c : Fin G.nE→ℕ) :
    let out := ClassifiedOriginal.generalWith solve G c
    out.answer.val.length≤out.toCharges.ops := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have eq : d = doubleCapacity (G:=G) c := StrongSparseSpectrum.doubledTable_eq c
  have even : InnerEuler G d := by
    rw [eq]
    exact innerEuler_doubleCapacity c
  let r := ClassifiedOriginal.eulerWith solve G d even
  have paid : r.answer.val.length≤r.initialOps+r.outputOps := euler_charges solve G d even
  change r.answer.val.length≤r.initialOps+r.prepareOps+r.generatorPrepOps+r.unitOps+
    r.originalReadOps+r.switchOps+r.outputOps+G.nE
  omega

end Multiflow.DoubleClique.ChargedRows
