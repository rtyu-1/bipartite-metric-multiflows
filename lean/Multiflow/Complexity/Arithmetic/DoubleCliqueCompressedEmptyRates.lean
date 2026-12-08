import Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedEmptyRows
import Multiflow.Complexity.Recursion.DoubleCliqueMixedRootRates
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveEmptySolve

/-! A connected empty-cut call at its projected arities. Both terminal
branches include the positive-row pass, the scalar pricing, and the
selection work. Only an actual bridge invokes the recursive callback. -/
namespace Karzanov.DoubleClique.Island.CompressedEmpty
open AlgorithmArithmeticSparse ForkGridPhase UnitCleanup LiveCore NoSleeves
open BridgeTreeCredit MixedTreeCredit
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

/-- One dimension suffices for either leaf's scalar queries. -/
def leafScope (b : ℕ) := 1200*(b+1)

def queryCoefficient := 1280000000*1200^2*35*12^4

def leafCoefficient := 768001*queryCoefficient

private theorem query_rate {b B : ℕ} (fits : b+1≤B) :
    ForkTagPhases.rate (leafScope b) ≤ queryCoefficient*rootLog B*localPrice b := by
  let d := b+1
  let s := leafScope b
  have logs : 1+Nat.clog 2 s ≤ 12*(1+Nat.clog 2 B) := by
    have h : Nat.clog 2 s≤11+Nat.clog 2 B := by
      apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
      rw [pow_add]
      exact Nat.mul_le_mul (by decide : 1200≤2^11) (fits.trans (Nat.le_pow_clog (by decide) B))
    omega
  have root : s.sqrt+1≤35*(d.sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    calc s ≤ 1225*d := by dsimp [s,d,leafScope];omega
         _ < 1225*(d.sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' d) (by decide)
         _ = _ := by ring
  have p := Nat.mul_le_mul (Nat.mul_le_mul_left (s^2) root)
    (Nat.mul_le_mul_left 1280000000 (Nat.pow_le_pow_left logs 4))
  apply p.trans_eq
  change _=queryCoefficient*rootLog B*(d^2*(d.sqrt+1))
  dsimp only [queryCoefficient,rootLog,s,leafScope]
  change (1200*d)^2*(35*(d.sqrt+1))*(1280000000*(12*(1+Nat.clog 2 B))^4)=_
  ring

private theorem widths {b : ℕ} (w : 1+G.nV+11*G.nE≤20*(b+1)) :
    CanonicalBankSolve.slots G≤leafScope b ∧ 1+3*(G.nV+4)+G.nE≤leafScope b ∧
    G.nV+G.nE+5≤leafScope b := by
  have terms : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  unfold CanonicalBankSolve.slots leafScope
  omega

/-- The hit test and the entire possible search together cost no more
than one leaf-scale scalar, including when an actual bridge is found. -/
theorem search_rate (c : Fin G.nE→ℕ) (a : Fin n) (z : Fin m) (base : ℕ) {b : ℕ}
    (width : 1+G.nV+11*G.nE≤20*(b+1)) :
    (MidpointLeafWork.probe G c a z base).ops+(BridgeBatchSearch.run G).ops≤ForkTagPhases.rate (leafScope b) := by
  let S := leafScope b
  let L := 1+Nat.clog 2 S
  have d := (widths width).2.2
  have sz : G.nV+G.nE+1≤S := by change G.nV+G.nE+5≤S at d;omega
  have terms : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have ss : S≤S^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right S (by omega)
  have log : Nat.clog 2 G.nE+1≤L := by
    have h := Nat.clog_mono_right 2 (show G.nE≤S by omega)
    dsimp [L];omega
  have lp : 0<L := by dsimp [L];omega
  have log4 : L≤L^4 := by simpa only [pow_one] using Nat.pow_le_pow_right lp (by decide : 1≤4)
  have product : (n+m+1)*(G.nE+1)≤S^2 := by simpa [pow_two] using Nat.mul_le_mul (show n+m+1≤S by omega) (show G.nE+1≤S by omega)
  have traverse := Nat.mul_le_mul (Nat.mul_le_mul (log.trans log4) (show G.nE≤S by omega)) (Nat.mul_le_mul_left 16 (show G.nV+1≤S by omega))
  have q := MidpointLeafWork.probe_bound G c a z base S sz
  have srch := BridgeBatchSearch.run_ops G
  let p := S^2*L^4
  have tiny : S^2≤p := Nat.le_mul_of_pos_right _ (pow_pos lp _)
  have both : (MidpointLeafWork.probe G c a z base).ops+(BridgeBatchSearch.run G).ops≤61*p := by
    have v := (show G.nV≤S by omega).trans (ss.trans tiny)
    dsimp only [p] at *
    nlinarith only [q,srch,product,traverse,v,tiny]
  have mult := Nat.mul_le_mul_right p (show 61≤1280000000*(S.sqrt+1) by omega)
  apply (both.trans mult).trans_eq
  change 1280000000*(S.sqrt+1)*(S^2*L^4) = (S^2*(S.sqrt+1))*(1280000000*L^4)
  ring

private theorem total_leaf {b B ops : ℕ} (fits : b+1≤B)
    (h : ops≤(1+640*leafScope b)*ForkTagPhases.rate (leafScope b)) :
    ops≤(leafCoefficient*rootLog B)*(b+1)*localPrice b := by
  have k : 1+640*leafScope b≤768001*(b+1) := by unfold leafScope;omega
  exact h.trans ((Nat.mul_le_mul k (query_rate fits)).trans_eq (by unfold leafCoefficient;ring))

section
variable (hn : 3≤n) (hm : 3≤m) (classify : AlgorithmCorrect.Classified n m)
    (price : ℕ) (data : FrozenInput G c price) (nd : NoDirect c) (connected : ActiveEmptySolve.Reach G c)
    (empty : data.cut=[]) (b B : ℕ) (firstBudget leafFee : Unit → ℕ) (width : 1+G.nV+11*G.nE≤20*(b+1))
    (fits : b+1≤B) (coeff : leafCoefficient*rootLog B≤leafFee ()) (reserve : leafFee ()≤firstBudget ())

/-- On a terminal outcome the K term pays for the local positive score.
A zero-score component and the selection pass use the additive A term. -/
def solveDeferred (bridge : MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ price=false →
    BridgeBatchSearch.Cut G → {out : Work (Rows G c 2) // out.ops≤(firstBudget ())*b*localPrice b}) :
    {out : Work (Rows G c 2) // out.ops≤(firstBudget ())*b*localPrice b+(leafFee ())*localPrice b} := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let S := leafScope b
  let select := MidpointLeafWork.probe G c ⟨0,pn⟩ ⟨0,pm⟩ price
  let scan := BridgeBatchSearch.run G
  have probes : select.ops+scan.ops≤ForkTagPhases.rate S := search_rate c _ _ price width
  have terminal {ops : ℕ} (h : ops≤(1+640*S)*ForkTagPhases.rate S) :
      ops≤(firstBudget ())*b*localPrice b+(leafFee ())*localPrice b := by
    have paid := (total_leaf fits h).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (b+1) coeff))
    have share := Nat.mul_le_mul_right (localPrice b) (Nat.mul_le_mul_right b reserve)
    nlinarith only [paid,share]
  if hit : select.value.hit=true then
    let eu : InnerEuler G c := fun v hv => by rw [data.normal.2 v hv];decide
    let r := MidpointLeafWork.solveHit pn pm c data.normal.1 eu price data.attained nd select.value hit
    let out := positiveRows r
    refine ⟨⟨out.value,select.ops+out.ops⟩,terminal ?_⟩
    have mid : r.ops≤128*(G.nV+G.nE+5)*ForkTagPhases.rate S :=
      MidpointLeafWork.solveHit_bound pn pm c data.normal.1 eu price data.attained nd select.value hit
        (fun v hv => (data.normal.2 v hv).le) S (widths width).2.1
    have short := midpoint_rows pn pm c data.normal.1 eu price data.attained nd select.value hit
    have dim : G.nV+G.nE+5≤S := (widths width).2.2
    have h := Nat.mul_le_mul_right (ForkTagPhases.rate S) (Nat.mul_le_mul_left 128 dim)
    change r.value.val.length≤r.ops at short
    change select.ops+(r.ops+r.value.val.length)≤_
    nlinarith only [probes,short,mid,h,Nat.zero_le scan.ops,Nat.zero_le (S*ForkTagPhases.rate S)]
  else
    let mid := select.value.same.symm.trans (Bool.eq_false_iff.mpr hit)
    match found : scan.hit with
    | some cut =>
      let out := bridge mid cut
      refine ⟨⟨out.val.value,select.ops+scan.ops+out.val.ops⟩,?_⟩
      have smaller : queryCoefficient≤leafCoefficient := by unfold leafCoefficient;omega
      have fee := (query_rate fits).trans (Nat.mul_le_mul_right (localPrice b)
        ((Nat.mul_le_mul_right (rootLog B) smaller).trans coeff))
      have paid : select.ops+scan.ops≤(leafFee ())*localPrice b := probes.trans fee
      have run := out.property
      change select.ops+scan.ops+out.val.ops≤(firstBudget ())*b*localPrice b+(leafFee ())*localPrice b
      omega
    | none =>
      let no := scan.miss found
      let r := BridgeArchiveLeaf.closedCanonical (by omega) (by omega) classify price data nd connected empty mid no
      let out := positiveRows r
      refine ⟨⟨out.value,select.ops+scan.ops+out.ops⟩,terminal ?_⟩
      have run : r.ops≤320*S*ForkTagPhases.rate S := BridgeArchiveLeaf.closedCanonical_work
        (by omega) (by omega) classify price data nd connected empty mid no S (widths width).1
      have short : r.value.val.length≤r.ops := canonical_rows (by omega) (by omega) classify price data nd connected empty mid no
      change select.ops+scan.ops+(r.ops+r.value.val.length)≤_
      nlinarith only [probes,short,run]

end

section
variable (hn : 3≤n) (hm : 3≤m) (classify : AlgorithmCorrect.Classified n m)
    (price : ℕ) (data : FrozenInput G c price) (nd : NoDirect c) (connected : ActiveEmptySolve.Reach G c)
    (empty : data.cut=[]) (b B K A : ℕ) (width : 1+G.nV+11*G.nE≤20*(b+1))
    (fits : b+1≤B) (coeff : leafCoefficient*rootLog B≤A) (reserve : A≤K)

/-- Connected empty-cut dispatch for numeric operation bounds. -/
def solve (bridge : MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ price=false →
    BridgeBatchSearch.Cut G → {out : Work (Rows G c 2) // out.ops≤K*b*localPrice b}) :
    {out : Work (Rows G c 2) // out.ops≤K*b*localPrice b+A*localPrice b} :=
  solveDeferred hn hm classify price data nd connected empty b B (fun _ => K) (fun _ => A) width fits coeff reserve bridge

end
end Karzanov.DoubleClique.Island.CompressedEmpty
