import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveTagSelector

/-! Meter the actual bounded minimizer queries that discover the entire
frozen cut. Each perturbed capacity vector is prepared once, and all of the
edges exposed by its minimizing pin are removed together. -/
namespace Multiflow.DoubleClique.Island.BoundaryPriceWork
open OptimizedPricing PositiveSweepWork AlgorithmArithmeticSparse BatchPriceQuery
open private labelsReport labels_cost allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ} {G : Network n m}

private def probeTable (c : Fin G.nE→ℕ) (U : Finset (Fin G.nE)) : Vector ℕ G.nE :=
  let factor := BatchPriceQuery.scale U
  Vector.ofFn fun i => if i∈U then factor*c i-1 else factor*c i

private def label (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (U : Finset (Fin G.nE)) : Work (Pinned G) :=
  let t := probeTable c U
  labelsReport hn hm fun i => t[i.val]

private theorem tab_eq (c : Fin G.nE→ℕ) (U : Finset (Fin G.nE)) :
    (fun i : Fin G.nE => (probeTable c U)[i.val])=probe c U := by
  funext i
  exact Vector.getElem_ofFn i.isLt

private theorem label_eq (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (U : Finset (Fin G.nE)) :
    (label hn hm c U).value=BoundedQuery.labels hn hm (probe c U) := by unfold label;dsimp only;rw [tab_eq];rfl

def queryBudget (S : ℕ) := allowance S+12*(S+1)^2

private theorem label_le (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀ i,c i≤1)
    (U : Finset (Fin G.nE)) {S : ℕ} (room : 1+G.nV+G.nE≤S) :
    (label hn hm c U).ops+12*(G.nE+1)^2≤queryBudget S := by
  have card := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
  have scaleMax : BatchPriceQuery.scale U≤4*G.nE+1 := by unfold BatchPriceQuery.scale;omega
  have bounds (j) : probe c U j≤4*G.nE+1 := by
    have le := (Nat.mul_le_mul_left (BatchPriceQuery.scale U) (unit j)).trans_eq (Nat.mul_one _)
    unfold probe
    split <;> omega
  unfold label
  dsimp only
  rw [tab_eq]
  exact Nat.add_le_add ((labels_cost (G:=G) hn hm _ bounds).trans (allowance_mono room))
    (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega : G.nE+1≤S+1) 2))

private def aux (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) :
    ℕ → Finset (Fin G.nE) → Work (Finset (Fin G.nE) × ℕ)
  | 0,_ => ⟨(∅,0),0⟩
  | fuel+1,U =>
    if U=∅ then ⟨(∅,0),0⟩ else
      let run := label hn hm c U
      let charge := run.ops+12*(G.nE+1)^2
      let A := exposed U run.value
      if A=∅ then ⟨(∅,1),charge⟩ else
        let tail := aux hn hm c fuel (U \ A)
        ⟨(A∪tail.value.1,tail.value.2+1),charge+tail.ops⟩

private theorem aux_eq (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (fuel : ℕ) (U : Finset (Fin G.nE)) :
    (aux hn hm c fuel U).value=scanAux (BoundedQuery.labels hn hm) c fuel U := by
  induction fuel generalizing U with
  | zero => rfl
  | succ fuel ih =>
    by_cases empty : U=∅
    · simp [aux,scanAux,empty]
    · by_cases stop : exposed U (BoundedQuery.labels hn hm (probe c U))=∅ <;>
        simp [aux,scanAux,empty,label_eq,stop,ih]

private theorem aux_le (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀ i,c i≤1)
    {S : ℕ} (room : 1+G.nV+G.nE≤S) (fuel : ℕ) (U : Finset (Fin G.nE)) :
    (aux hn hm c fuel U).ops≤(aux hn hm c fuel U).value.2*queryBudget S := by
  induction fuel generalizing U with
  | zero => simp [aux]
  | succ fuel ih =>
    unfold aux
    split
    · simp
    · dsimp only
      split
      · simpa only [Nat.one_mul] using label_le hn hm c unit U room
      · dsimp only
        exact (Nat.add_le_add (label_le hn hm c unit U room) (ih _)).trans_eq (by ring)

def scan (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (U : Finset (Fin G.nE)) :=
  aux hn hm c U.card U

theorem scan_eq (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (U : Finset (Fin G.nE)) :
    (scan hn hm c U).value=BoundedQuery.scan hn hm c U := aux_eq hn hm c _ _

theorem scan_ops (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀ i,c i≤1)
    (U : Finset (Fin G.nE)) {S : ℕ} (room : 1+G.nV+G.nE≤S) :
    (scan hn hm c U).ops≤(scan hn hm c U).value.2*queryBudget S := aux_le hn hm c unit room _ _

end Multiflow.DoubleClique.Island.BoundaryPriceWork
