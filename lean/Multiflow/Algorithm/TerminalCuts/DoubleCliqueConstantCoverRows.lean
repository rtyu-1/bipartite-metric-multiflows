import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCoverQuery
import Mathlib.Data.Finset.Sort

/-! Sparse matrix of the single cover query, in the same signed-row format
as the pricing solver. The new variable is yₑ = zₑ/(2k), so its coupling
row has coefficients +1 and -1 even when the candidate set is large. -/
namespace Multiflow.DoubleClique.ConstantCover
open Island Island.EdgePriceQuery Island.BatchPriceQuery OptimizedPricing
open AlgorithmArithmeticSparse OptimizedPricing.SparseNewton OptimizedPricing.SparseValue
variable {n m : ℕ} {G : Network n m}

abbrev Width (G : Network n m) (U : Finset (Fin G.nE)) := dim G + U.card
private def old (U : Finset (Fin G.nE)) (j : Fin (dim G)) : Fin (Width G U) := j.castAdd U.card
private def aux (U : Finset (Fin G.nE)) (i : Fin U.card) : Fin (Width G U) := i.natAdd (dim G)
private def eid (U : Finset (Fin G.nE)) := U.orderIsoOfFin rfl
private def factor (U : Finset (Fin G.nE)) : ℚ := 2 * U.card
private theorem factor_pos (U : Finset (Fin G.nE)) (e : U) : 0 < factor U := by
  have h : (0:ℚ) < U.card := by exact_mod_cast Finset.card_pos.mpr ⟨e.val,e.2⟩
  unfold factor; positivity

private def liftRow (U : Finset (Fin G.nE)) (r : Constraint (dim G)) : Constraint (Width G U) :=
  ⟨r.terms.map (fun a => (old U a.1,a.2)),r.rhs⟩

private def extra (U : Finset (Fin G.nE)) (i : Fin U.card) : List (Constraint (Width G U)) :=
  [⟨[(aux U i,true)],0⟩,
   ⟨[(aux U i,false)], -(1 / factor U)⟩,
   ⟨[(old U (index G (.inl (eid U i).val)),true),(aux U i,false)],0⟩]

def matrix (U : Finset (Fin G.nE)) : List (Constraint (Width G U)) :=
  ((rows G).map (liftRow U)) ++ (List.finRange U.card).flatMap (extra U)

theorem matrix_size (U : Finset (Fin G.nE)) :
    (matrix U).length = (rows G).length + 3 * U.card := by
  simp [matrix,List.length_flatMap,extra,Nat.mul_comm]

theorem matrix_width (U : Finset (Fin G.nE)) (r : Constraint (Width G U)) (hr : r ∈ matrix U) :
    r.terms.length ≤ 3 := by
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    simpa [liftRow] using row_width G b hb
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> norm_num

def decode (U : Finset (Fin G.nE)) (v : Vec (Width G U)) : Point G U :=
  ⟨Vector.ofFn (fun j => v[(old U j).val]),fun e => factor U * v[(aux U ((eid U).symm e)).val]⟩

private theorem lift_slack (U : Finset (Fin G.nE)) (v : Vec (Width G U)) (r : Constraint (dim G)) :
    slack (liftRow U r) v = slack r (decode U v).x := by
  simp [slack,rowDot,liftRow,decode,List.map_map,Function.comp_def]

theorem matrix_iff (U : Finset (Fin G.nE)) (v : Vec (Width G U)) :
    (∀ r ∈ matrix U, 0 ≤ slack r v) ↔ Feasible (decode U v) := by
  have ext (i : Fin U.card) :
      (∀ r ∈ extra U i, 0 ≤ slack r v) ↔
        0 ≤ (decode U v).z (eid U i) ∧ (decode U v).z (eid U i) ≤ 1 ∧
          (decode U v).z (eid U i) ≤ U.card * doubled (decode U v).x (eid U i) := by
    let y := v[(aux U i).val]
    let x := v[(old U (index G (.inl (eid U i).val))).val]
    have hp := factor_pos U (eid U i)
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      slack,rowDot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,scalar,if_true,if_false,
      Bool.false_eq_true,ite_false,one_mul,neg_one_mul,add_zero,sub_zero,sub_neg_eq_add,
      decode,OrderIso.symm_apply_apply,doubled,length,Vector.getElem_ofFn]
    change (0 ≤ y ∧ 0 ≤ -y + 1 / factor U ∧ 0 ≤ x + -y) ↔
      0 ≤ factor U * y ∧ factor U * y ≤ 1 ∧ factor U * y ≤ U.card * (2 * x)
    have j : U.card * (2*x) = factor U * x := by unfold factor; ring
    rw [j,mul_le_mul_left hp]
    have qual : y ≤ 1 / factor U ↔ factor U * y ≤ 1 := by
      rw [le_div_iff₀ hp,mul_comm]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨mul_nonneg hp.le h₁,qual.mp (by linarith),by linarith⟩
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨nonneg_of_mul_nonneg_right h₁ hp,by linarith [qual.mpr h₂],by linarith⟩
  constructor
  · intro h
    refine ⟨fun r hr => (lift_slack U v r) ▸ h _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)),?_⟩
    intro e
    obtain ⟨i,rfl⟩ := (eid U).surjective e
    exact (ext i).1 fun r hr => h r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,by simp,hr⟩))
  · rintro ⟨oldok,newok⟩ r hr
    rcases List.mem_append.mp hr with h|h
    · obtain ⟨r,hr₀,rfl⟩ := List.mem_map.mp h
      rw [lift_slack]; exact oldok r hr₀
    · obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp h
      exact (ext i).2 (newok (eid U i)) r hr

/-- Embedding of every capped-LP competitor, including boundary points. -/
def encode {U : Finset (Fin G.nE)} (a : Point G U) : Vec (Width G U) :=
  Vector.ofFn (Fin.append (fun j : Fin (dim G) => a.x[j.val]) (fun i => a.z (eid U i) / factor U))

theorem decode_encode {U : Finset (Fin G.nE)} (a : Point G U) : decode U (encode a) = a := by
  cases a with
  | mk x z =>
    unfold decode
    congr 1
    · apply Vector.ext; intro i hi
      simp only [encode,Vector.getElem_ofFn]
      change Fin.append _ _ (Fin.castAdd U.card ⟨i,hi⟩) = _
      rw [Fin.append_left]
    · funext e
      simp only [encode,Vector.getElem_ofFn]
      change factor U * Fin.append _ _ (Fin.natAdd (dim G) ((eid U).symm e)) = _
      rw [Fin.append_right,OrderIso.apply_symm_apply]
      field_simp [ne_of_gt (factor_pos U e)]

def weights (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) : Vec (Width G U) :=
  Vector.ofFn (Fin.append
    (fun j : Fin (dim G) => -(8 * penalty U.card) * (objectiveVector G c)[j.val])
    (fun _ => 8 * factor U))

theorem weights_spec (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) (v : Vec (Width G U)) :
    pairing v (weights c U) = objective c (decode U v) := by
  have hc : pairing (decode U v).x (objectiveVector G c) = rawCost c (decode U v).x := by
    rw [SparseValue.pairing_cost,rawCost,SparseValue.cost,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by unfold doubled; ring
  have rewrite_reward : (∑ e, (decode U v).z e) = ∑ i, factor U * v[(aux U i).val] := by
    rw [← (eid U).toEquiv.sum_comp (fun e => (decode U v).z e)]
    simp [decode]
  rw [objective,← hc,rewrite_reward]
  unfold pairing
  rw [Fin.sum_univ_add]
  simp only [weights,Vector.getElem_ofFn,Fin.append_left,Fin.append_right,Fin.eta,decode]
  simp only [Finset.mul_sum,mul_sub]
  unfold old aux
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib,add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- Generic additive-one sparse maximization contract. Its input consists
only of signed rows and an ordinary rational objective vector. -/
def MatrixAnswer {d : ℕ} (rs : List (Constraint d)) (obj : Vec d) :=
  {v : Vec d // (∀ r ∈ rs, 0 ≤ slack r v) ∧ ∀ w : Vec d, (∀ r ∈ rs, 0 ≤ slack r w) →
      pairing w obj < pairing v obj + 1}

theorem matrix_answer_exists (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) :
    Nonempty (MatrixAnswer (matrix U) (weights c U)) := by
  obtain ⟨a,ok,gap⟩ := answer_exists hn hm c U
  refine ⟨encode a,(matrix_iff ..).2 (by simpa only [decode_encode] using ok),?_⟩
  intro w hw
  simpa only [weights_spec,decode_encode] using gap (decode U w) ((matrix_iff ..).1 hw)

/-- Call a generic matrix solver exactly once. The final argument to the
solver certifies that this particular bounded query admits an answer. -/
def runMatrix
    (solve : ∀ {d} (rs : List (Constraint d)) (obj : Vec d), Nonempty (MatrixAnswer rs obj) → MatrixAnswer rs obj)
    (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) : List (Pinned G) :=
  let reply := solve (matrix U) (weights c U) (matrix_answer_exists hn hm c U)
  let a := decode U reply.val
  sweep (readPrices a.x ((matrix_iff ..).1 reply.property.1).1) hn hm c

theorem runMatrix_correct
    (solve : ∀ {d} (rs : List (Constraint d)) (obj : Vec d), Nonempty (MatrixAnswer rs obj) → MatrixAnswer rs obj)
    (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE))
    (live : ∀ e ∈ U, 0 < c e) :
    let fs := runMatrix solve hn hm c U
    fs.length ≤ 2 * G.nV + 1 ∧ fs ≠ [] ∧ (∀ f ∈ fs, f ∈ minimizers G c) ∧
      ∀ e ∈ U, (e ∈ support c U ↔ ∃ f ∈ fs, 0 < edgeLength f e) := by
  let reply := solve (matrix U) (weights c U) (matrix_answer_exists hn hm c U)
  have ok := (matrix_iff U reply.val).1 reply.property.1
  refine ⟨sweep_length ..,sweep_correct hn hm c U live _ ok ?_⟩
  intro b hb
  have bound := reply.property.2 (encode b) ((matrix_iff ..).2 (by simpa only [decode_encode] using hb))
  simpa only [weights_spec,decode_encode] using bound


/-- The original coordinates start at four. Every new box is initialized
at its midpoint, with a rational inverse-polynomial slack margin. -/
def matrixStart (U : Finset (Fin G.nE)) : Vec (Width G U) :=
  Vector.ofFn (Fin.append (fun _ : Fin (dim G) => (4:ℚ)) (fun _ => 1/(2*factor U)))

theorem matrixStart_slack (U : Finset (Fin G.nE)) (r : Constraint (Width G U)) (hr : r ∈ matrix U) :
    1 / (4 * ((U.card:ℚ) + 1)) ≤ slack r (matrixStart U) := by
  have den : (0:ℚ) < 4 * ((U.card:ℚ) + 1) := by positivity
  have margin : 1 / (4 * ((U.card:ℚ) + 1)) ≤ 1 := by
    apply (div_le_iff₀ den).2; have := Nat.cast_nonneg (α:=ℚ) U.card; linarith
  rcases List.mem_append.mp hr with hr|hr
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    rw [lift_slack]
    have same : (decode U (matrixStart U)).x = SparseNewton.start G := by
      apply Vector.ext; intro i hi
      simp only [decode,matrixStart,Vector.getElem_ofFn,SparseNewton.start,Vector.getElem_replicate]
      change Fin.append _ _ (Fin.castAdd U.card ⟨i,hi⟩) = _
      rw [Fin.append_left]
    rw [same]; exact margin.trans (start_slack G b hb)
  · obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp hr
    have pos := factor_pos U (eid U i)
    have denom : 0 < 2 * factor U := by positivity
    have unit : 1 ≤ factor U := by
      have one : (1:ℚ) ≤ U.card := by exact_mod_cast Finset.card_pos.mpr ⟨(eid U i).val,(eid U i).2⟩
      unfold factor; linarith
    have middle : 1 / (4 * ((U.card:ℚ) + 1)) ≤ 1 / (2 * factor U) := by
      apply one_div_le_one_div_of_le denom
      unfold factor; linarith
    have tiny : 1 / (2*factor U) ≤ 1 := (div_le_iff₀ denom).2 (by linarith)
    have right : 1 / factor U - 1 / (2 * factor U) = 1 / (2 * factor U) := by
      field_simp
      ring
    have newget : (matrixStart U)[(aux U i).val] = 1/(2*factor U) := by
      simp only [matrixStart,Vector.getElem_ofFn]
      exact Fin.append_right ..
    have oldget (j : Fin (dim G)) : (matrixStart U)[(old U j).val] = 4 := by
      simp only [matrixStart,Vector.getElem_ofFn]
      exact Fin.append_left ..
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;>
      simp only [slack,rowDot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,scalar,if_true,
        Bool.false_eq_true,ite_false,one_mul,neg_one_mul,add_zero,sub_zero,sub_neg_eq_add,oldget,newget]
    · exact middle
    · linarith
    · linarith

end Multiflow.DoubleClique.ConstantCover
