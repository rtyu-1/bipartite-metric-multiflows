import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactActiveLanes
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongOutputSize
import Multiflow.Optimization.Rounding.DoubleCliqueGridReweight

/-! Count the paths actually returned by the original-network grid fast path. -/
namespace Multiflow.DoubleClique
open Finset CompactTightSystem Island Island.EdgePriceQuery GeneratorAssembly
open private positive from Multiflow.Optimization.SupportReduction.DoubleCliqueBasisAnswer
open private get_table from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisRead
open private parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
variable {n m : ℕ} {G : Network n m}

private theorem no_routes_of_zero {j : Fin G.nE → ℤ} {lim : ℕ}
    (d : LineFlow.SignedPeeling G j lim) (zero : ∀ e, j e = 0) : d.val = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  have uses : ∃ e, z.1.uses e = true := by
    cases h : z.1.steps with
    | nil =>
      have same := z.1.walksTo
      rw [h] at same
      exact (z.1.distinct (G.terminal_injective same)).elim
    | cons step rest => exact ⟨step.1,by simp [Route.uses,h]⟩
  obtain ⟨e,he⟩ := uses
  have le : z.2 ≤ RawPaths.loadUnits d.val e := by
    apply List.le_sum_of_mem
    exact List.mem_map.mpr ⟨z,hz,by simp [he]⟩
  have h := d.property.1 e
  rw [RawPaths.load_interpret,Nat.cast_one,div_one,zero e,Int.cast_zero,abs_zero] at h
  have h' : RawPaths.loadUnits d.val e ≤ 0 := by exact_mod_cast h
  exact (Nat.not_lt_of_ge (le.trans h')) (d.property.2.2.2 z hz)

private theorem sparse_assemble_length {k : ℕ} (j : Fin k → Fin G.nE → ℤ)
    (conserved : ∀ i, LineFlow.Conserved G (fun e => (j i e : ℝ)))
    (A : Finset (Fin k)) (inactive : ∀ i ∉ A, ∀ e, j i e = 0) :
    (SparseLaneStock.assemble G j conserved).rows.length ≤ A.card*G.nE := by
  let len (i : Fin k) := (ReverseSupport.decompose G (j i) (conserved i)).val.length
  calc
    _ = ∑ i, len i := by
      simp only [SparseLaneStock.assemble,List.length_flatten,List.map_ofFn,Fin.sum_ofFn,
        Function.comp_apply,Vector.getElem_ofFn,len]
    _ = ∑ i ∈ A, len i := by
      symm
      apply Finset.sum_subset (subset_univ A)
      intro i _ ni
      simp [len,no_routes_of_zero _ (inactive i ni)]
    _ ≤ ∑ _i ∈ A, G.nE := sum_le_sum fun i _ =>
      (ReverseSupport.decompose G (j i) (conserved i)).property.2.2.1
    _ = _ := by simp

private theorem rows_cast {k : ℕ} {j l : Fin k → Fin G.nE → ℤ} (eq : j=l)
    (a : SparseLaneStock.Assembly G j) :
    (eq ▸ a : SparseLaneStock.Assembly G l).rows = a.rows := by
  cases eq
  rfl

theorem CompactBasisRead.assemble_length_sq {hn : 0<n} {f : Pinned G} {c : E G → ℕ}
    (C : Coeff G) (same : C=matrix hn f)
    (b : CompactBasisWeights.Basis C (CompactTightRead.rhs G c)) :
    (assemble C same b).rows.length ≤ G.nE^2 := by
  apply le_trans _ (by simpa [pow_two] using
    Nat.mul_le_mul_right G.nE (activeLanes_card_le C same b))
  unfold assemble
  simp only [rows_cast]
  apply sparse_assemble_length _ _ (activeLanes b)
  intro k ni e
  exact (get_table C same _ k e).trans (net_zero_of_not_active b ni e)

theorem CompactBasisRead.certified_length_sq {hn : 0<n} {f : Pinned G} {c : E G → ℕ}
    (C : Coeff G) (same : C=matrix hn f)
    (b : CompactBasisWeights.Basis C (CompactTightRead.rhs G c)) :
    (certified C same b).value.val.paths.length ≤ G.nE^2 := by
  let rows := (assemble C same b).rows
  change ((positive rows).map RawPaths.render).length ≤ _
  rw [List.length_map]
  exact (List.length_filter_le ..).trans (assemble_length_sq C same b)

theorem StrongOriginalBackend.atStoredLabel_length_sq (hn : 0<n) (hm : 0<m) (c : E G → ℕ)
    (f : Pinned G) (best : f∈minimizers G c) (t : SparseCoefficients.Table (rowCount G) (colCount G))
    (actual : t=SparseCoefficients.compact hn f) :
    (atStoredLabel hn hm c f best t actual).value.val.paths.length ≤ G.nE^2 := by
  unfold atStoredLabel
  dsimp only
  apply CompactBasisRead.certified_length_sq

theorem StrongOriginalBackend.solveCertified_length_sq (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    (solveCertified hn hm c).answer.paths.length ≤ G.nE^2 := by
  let p := OriginalPrimalPricing.prices hn hm c
  exact atStoredLabel_length_sq hn hm c p.label.val p.label.property
    (SparseCoefficients.compactMeasured hn p.label.val).value rfl

theorem StrongBackendDispatch.positive_length_sq (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    (solve G c).paths.length ≤ G.nE^2 := by
  rw [StrongBackendDispatch.positive G hn hm c]
  exact StrongOriginalBackend.solveCertified_length_sq hn hm c

theorem GridReweight.attempt_length_of_hit {k : ℕ} (hk : 0<k) (c : Fin G.nE → ℕ)
    (a : Answer G) (ok : a.check c=true) {out : Output G c k}
    (hit : (attempt hk c a ok).value = some out) : out.val.length = a.paths.length := by
  let r := parsed c a ok
  have hd := (OutputCheck.check_primal_dual G c a.pathDen a.paths a.dualDen a.lengths
    (Bool.and_eq_true_iff.mp ok).1).choose_spec.2.1
  have readLen : r.value.val.length = a.paths.length := by
    simpa using congrArg List.length (RawPaths.parse_render a.paths r.value.property.1)
  simp only [attempt] at hit
  split at hit
  · contradiction
  · rename_i qs h
    change (rows a.pathDen k r.value.val).value = some qs at h
    have hv : qs = out.val := congrArg Subtype.val (Option.some.inj hit)
    rw [←hv]
    apply Eq.trans _ readLen
    simpa [interpret] using congrArg List.length ((rows_spec hd hk r.value.val).1 qs h)

end Multiflow.DoubleClique
