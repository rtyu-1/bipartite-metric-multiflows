import Multiflow.Existence.Reassembly.DoubleCliqueLeakProjection

/-! Prepare the signed physical and private-leaf edges once per coordinate.
The same lookup table supplies the reverse searches and the peeling proofs. -/
namespace Multiflow.DoubleClique.GridAuxPrep
open LeakDecomposition OptimizedPricing SparseNewton
open Multiflow.AlgorithmArithmeticSparse (Work)
variable {n m : ℕ}

private def leaf (G : Network n m) (J : Fin G.nE → ℤ)
    (owner : Option (Terminal n m)) (v : Fin G.nV) : ℤ × ℕ :=
  match owner with
  | some _ => (0,1)
  | none => (imbalance G J v,5*G.nE+1)

private theorem leaf_spec (G : Network n m) (J : Fin G.nE → ℤ) (v : Fin G.nV) :
    (leaf G J (Prepared.owners G)[v.val] v).1 = if fixed G v then 0 else imbalance G J v := by
  cases h : (Prepared.owners G)[v.val] with
  | none => simp [leaf,fixed,(Prepared.owner_none G v).mp h]
  | some t => simp [leaf,fixed,show ∃ t, G.terminal t=v from ⟨t,(Prepared.owner_some G v t).mp h⟩]

private theorem leaf_bound (G : Network n m) (J : Fin G.nE → ℤ) (o : Option (Terminal n m))
    (v : Fin G.nV) : (leaf G J o v).2 ≤ 5*G.nE+1 := by cases o <;> simp [leaf]

def prepare (G : Network n m) (J : Fin G.nE → ℤ) : Work (Vector ℤ (G.nE+G.nV)) :=
  let owners := Prepared.ownerTable G
  let leaves := Vector.ofFn fun v : Fin G.nV => leaf G J owners.value[v.val] v
  let arcs := Vector.ofFn fun a : Fin (G.nE+G.nV) =>
    match finSumFinEquiv.symm a with
    | .inl e => J e
    | .inr v => leaves[v.val].1
  ⟨arcs, n+m+G.nV+2*(G.nE+G.nV)+owners.ops+ ∑ v : Fin G.nV, leaves[v.val].2⟩

theorem prepare_get (G : Network n m) (J : Fin G.nE → ℤ) (a : Fin (G.nE+G.nV)) :
    (prepare G J).value[a.val] = extend G J a := by
  simp only [prepare,Vector.getElem_ofFn,Fin.eta,extend]
  cases h : finSumFinEquiv.symm a with
  | inl e => rfl
  | inr v => exact leaf_spec G J v

theorem prepare_bound (G : Network n m) (J : Fin G.nE → ℤ) :
    (prepare G J).ops ≤ 12*(1+G.nV+G.nE)^2 := by
  have t := QueryBudget.terminal_count G
  have owner := Prepared.owner_table_ops G
  have ss := Finset.sum_le_sum (s:=Finset.univ) (fun v _ =>
    leaf_bound G J (Prepared.owners G)[v.val] v)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at ss
  unfold prepare
  simp only [Vector.getElem_ofFn]
  have lim := Nat.mul_le_mul_left G.nV t
  nlinarith only [ss,owner,lim,t,Nat.zero_le (G.nV^2),Nat.zero_le (G.nV*G.nE),Nat.zero_le (G.nE^2)]

/-- The orientation pass in `peelWith` builds both directed endpoints and
the absolute amount together. Its first-terminal ownership table is shared
by all extractions. -/
def directedSetup (G : Network n m) :=
  let A := augment G
  4*A.nE+(n+m+G.nV)+A.nV+A.nV*(n+m+G.nV)

theorem owner_covered (G : Network n m) :
    let A := augment G
    4*A.nE+(n+m+G.nV)+A.nV+(Prepared.ownerTable A).ops ≤ directedSetup G := by
  exact Nat.add_le_add_left (Prepared.owner_table_ops (augment G)) _

theorem directedSetup_bound (G : Network n m) :
    directedSetup G ≤ 16*(1+G.nV+G.nE)^2 := by
  have t := QueryBudget.terminal_count G
  have lim := Nat.mul_le_mul_left (G.nV+G.nV) (Nat.add_le_add_right t G.nV)
  dsimp [directedSetup,augment]
  nlinarith only [lim,t,Nat.zero_le (G.nV^2),Nat.zero_le (G.nV*G.nE),Nat.zero_le (G.nE^2)]

end Multiflow.DoubleClique.GridAuxPrep
