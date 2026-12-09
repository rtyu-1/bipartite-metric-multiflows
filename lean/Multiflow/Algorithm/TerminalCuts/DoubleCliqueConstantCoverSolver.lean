import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCoverRows
import Multiflow.Model.Duality.RationalFourierMotzkinMax

/-! A concrete rational solver for the cover matrix. Eliminating the original
coordinates leaves one objective coordinate to maximize. Witnesses lift
through the eliminated rows in reverse order. -/
namespace Multiflow.DoubleClique.ConstantCover
open Island Island.EdgePriceQuery Island.BatchPriceQuery AlgorithmArithmeticSparse
open RationalFourierMotzkin

private def liftPhysical {d : ℕ} (r : Constraint d) : Row (d+1) :=
  ⟨Fin.lastCases 0 (coefficient r.terms),-r.rhs⟩

private def belowCost {d : ℕ} (obj : Vec d) : Row (d+1) :=
  ⟨Fin.lastCases (-1) (fun j => obj[j.val]),0⟩

private def pricedRows {d : ℕ} (rs : List (Constraint d)) (obj : Vec d) :=
  belowCost obj :: rs.map liftPhysical

private def physical {d : ℕ} (x : Fin (d+1) → ℚ) : Vec d := Vector.ofFn fun i => x i.castSucc

private theorem priced_iff {d : ℕ} (rs : List (Constraint d)) (obj : Vec d) (x : Fin (d+1) → ℚ) :
    (∀ r ∈ pricedRows rs obj, 0 ≤ r.value x) ↔
      (∀ r ∈ rs, 0 ≤ slack r (physical x)) ∧ x (Fin.last d) ≤ pairing (physical x) obj := by
  have orig (r : Constraint d) : (liftPhysical r).value x = slack r (physical x) := by
    simp [liftPhysical,Row.value,Fin.sum_univ_castSucc,slack,rowDot_eq,physical]; ring
  have cost : 0 ≤ (belowCost obj).value x ↔ x (Fin.last d) ≤ pairing (physical x) obj := by
    simp only [belowCost,Row.value,Fin.sum_univ_castSucc,Fin.lastCases_castSucc,Fin.lastCases_last,
      pairing,physical,Vector.getElem_ofFn,neg_one_mul,zero_add]
    rw [show (∑ i : Fin d, obj[i.val] * x i.castSucc) = ∑ i, x i.castSucc * obj[i.val] from
      Finset.sum_congr rfl fun _ _ => mul_comm ..]
    constructor <;> intro h <;> linarith
  simp only [pricedRows,List.mem_cons,List.mem_map]
  constructor
  · intro h; exact ⟨fun r hr => (orig r) ▸ h _ (Or.inr ⟨r,hr,rfl⟩),cost.1 (h _ (Or.inl rfl))⟩
  · rintro ⟨ok,up⟩ r (rfl|⟨r,hr,rfl⟩)
    · exact cost.2 up
    · rw [orig]; exact ok r hr

private def liftPrice {d : ℕ} (v obj : Vec d) : Fin (d+1) → ℚ :=
  Fin.lastCases (pairing v obj) (fun j => v[j.val])

private theorem physical_lift {d : ℕ} (v obj : Vec d) : physical (liftPrice v obj) = v := by
  apply Vector.ext; intro i hi; simp [physical,liftPrice]

/-- A solver for finite feasible bounded rational LPs, valid for any signed
row list and rational objective. The feasibility and boundedness proofs erase. -/
def solveMatrix {d : ℕ} (rs : List (Constraint d)) (obj : Vec d)
    (possible : Nonempty (MatrixAnswer rs obj)) : MatrixAnswer rs obj := by
  have lift (w : Vec d) (ok : ∀ r ∈ rs, 0 ≤ slack r w) :
      ∀ r ∈ pricedRows rs obj, 0 ≤ r.value (liftPrice w obj) := by
    apply (priced_iff ..).2
    rw [physical_lift]; exact ⟨ok,by simp [liftPrice]⟩
  have existsPoint : ∃ x, ∀ r ∈ pricedRows rs obj, 0 ≤ r.value x := by
    obtain ⟨w,ok,_⟩ := possible
    exact ⟨_,lift w ok⟩
  have bounded : ∃ K, ∀ x, (∀ r ∈ pricedRows rs obj, 0 ≤ r.value x) → x (Fin.last d) ≤ K := by
    obtain ⟨w,_,gap⟩ := possible
    refine ⟨pairing w obj + 1,fun x hx => ?_⟩
    obtain ⟨ok,up⟩ := (priced_iff ..).1 hx
    exact up.trans (gap _ ok).le
  let answer := maximizeLast (pricedRows rs obj) existsPoint bounded
  have ok := (priced_iff ..).1 answer.property.1
  refine ⟨physical answer.val,ok.1,fun w hw => ?_⟩
  have le := (answer.property.2 (liftPrice w obj) (lift w hw)).trans ok.2
  simp only [liftPrice,Fin.lastCases_last] at le
  linarith

variable {n m : ℕ} {G : Network n m}

/-- One concrete capped matrix solve followed by a rational common sweep. -/
def solveCover (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) : List (Pinned G) :=
  runMatrix solveMatrix hn hm c U

theorem solveCover_correct (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (U : Finset (Fin G.nE)) (live : ∀ e ∈ U, 0 < c e) :
    let fs := solveCover hn hm c U
    fs.length ≤ 2 * G.nV + 1 ∧ fs ≠ [] ∧ (∀ f ∈ fs, f ∈ minimizers G c) ∧
      ∀ e ∈ U, (e ∈ support c U ↔ ∃ f ∈ fs, 0 < edgeLength f e) :=
  runMatrix_correct solveMatrix hn hm c U live

end Multiflow.DoubleClique.ConstantCover
