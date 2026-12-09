import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightRead
import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisWeights
import Multiflow.Optimization.FlowRecovery.DoubleCliqueGridPeelWork

/-! Read a compact independent integer support using the prepared physical
coefficient table. The charge includes signed preparation, integral route
peeling, and writing the certificate on the original network. -/
namespace Multiflow.DoubleClique.CompactBasisRead
open Finset CompactTightSystem CompactTightRead Island Island.EdgePriceQuery
open AlgorithmArithmeticCG (Work)
open private traceOps_bound from Multiflow.Optimization.FlowRecovery.DoubleCliqueGridPeelWork
variable {n m : ℕ} {G : Network n m}
abbrev Coeff (G : Network n m) := Matrix (Fin (rowCount G)) (Fin (colCount G)) ℤ

/-- Read sparse numerators into a single dense array. -/
def scatter {C : Coeff G} {c : E G → ℕ} (b : CompactBasisWeights.Basis C (rhs G c)) :
    Vector ℕ (colCount G) :=
  Vector.ofFn fun j => ∑ i : Fin b.rank, if b.col i=j then b.units[i] else 0

private theorem scaled {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G)
    (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)) :
    Scaled hn f c b.den (fun j => (scatter b)[j]) := by
  funext row
  rw [←same]
  change (∑ j : Fin (colCount G), C row j * ((scatter b)[j]:ℤ)) = _
  have eq : (∑ i : Fin b.rank, C row (b.col i) * (b.units[i]:ℤ)) =
      (rhs G c row:ℤ)*b.den := by exact_mod_cast b.equations row
  simp only [scatter,Fin.getElem_fin,Vector.getElem_ofFn,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq,mem_univ,ite_true,mul_comm (b.den:ℤ)] using eq

private def amount (C : Coeff G) (x : Fin (colCount G) → ℕ) (k : Axis n m) (a : Arc G) : ℤ :=
  let j := colNumber G (.inr (k,a))
  C (rowNumber G (.inl (edge a))) j * x j

private def signedTable (C : Coeff G) (x : Fin (colCount G) → ℕ) :=
  Vector.ofFn fun k : Axis n m => Vector.ofFn fun e : E G =>
    amount C x k (.inl e) - amount C x k (.inr e)

private theorem get_table {hn : 0<n} {f : Pinned G} (C : Coeff G) (same : C=matrix hn f)
    (x : Fin (colCount G) → ℕ) (k : Axis n m) (e : E G) :
    (signedTable C x)[k][e] = net hn f x k e := by
  simp [signedTable,amount,same,capacity_coeff,net]

def assemble {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G) (same : C=matrix hn f)
    (b : CompactBasisWeights.Basis C (rhs G c)) :
    SparseLaneStock.Assembly G (net hn f (fun j => (scatter b)[j])) := by
  let vec := scatter b
  let tab := signedTable C (fun i => vec[i])
  let j := fun (k : Axis n m) (e : E G) => tab[k][e]
  have agree : j = net hn f (fun i => (scatter b)[i]) :=
    funext fun k => funext fun e => get_table C same _ k e
  let a := SparseLaneStock.assemble G j (agree ▸ conserved (scaled C same b))
  exact agree ▸ a

/-- Comparisons in the minimum and the scanned residual cache are charged
from the route actually emitted on each successful search. The remaining
charges cover scattering, signed edge and vertex-owner tables, truncating
at the first terminal, flattening, and rendering the output. -/
def read {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G) (same : C=matrix hn f)
    (b : CompactBasisWeights.Basis C (rhs G c)) : Work (Answer G) :=
  let a := assemble C same b
  let k := LaneClass.count n m
  let d := colCount G
  let tables := 3*d*(b.rank+1) + k*(18*G.nE+2*G.nV+4+G.nV*(n+m))
  let routes := a.searchOps + GridPeelWork.traceOps a.rows + a.rows.length*(8*G.nV+4*G.nE+16)
  ⟨BasisAnswer.ofCounts c f b.den a.rows, tables+routes+12*(G.nE+1)⟩

theorem read_check {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G)
    (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)) :
    (read C same b).value.check c = true := by
  have spec := assembly_spec (scaled C same b) b.positive (assemble C same b)
  exact BasisAnswer.ofCounts_check c f _ _ b.positive spec.1 spec.2

def decodeBudget (G : Network n m) :=
  128*(1+G.nV+G.nE+LaneClass.count n m+colCount G)^3

theorem read_work {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G)
    (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)) :
    (read C same b).ops ≤ decodeBudget G := by
  let a := assemble C same b
  let k := LaneClass.count n m
  let d := colCount G
  let u := 1+G.nV+G.nE+k+d
  have rank : b.rank ≤ d := by simpa [d] using Fintype.card_le_of_injective b.col b.col.injective
  have dim : k*G.nE ≤ d := by dsimp only [d,colCount,k]; rw [Nat.mul_add]; omega
  have t : n+m ≤ G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have dim' : k*(G.nE+1) ≤ u := by rw [Nat.mul_add,Nat.mul_one]; dsimp [u]; omega
  have b1 : d≤u := by dsimp [u]; omega
  have b2 : b.rank+1≤u := by dsimp [u]; omega
  have b3 : k≤u := by dsimp [u]; omega
  have b4 : G.nE≤u := by dsimp [u]; omega
  have b5 : G.nV≤u := by dsimp [u]; omega
  have b6 : G.nE+1≤u := by dsimp [u]; omega
  have b7 : 1+G.nE+G.nV≤u := by dsimp [u]; omega
  have len : a.rows.length ≤ u := a.size.trans (dim.trans b1)
  have search : a.searchOps ≤ 16*u^3 := by
    apply a.search_bound.trans
    rw [←Nat.mul_assoc]
    calc
      _ ≤ u*(16*u^2) := by gcongr
      _ = _ := by ring
  have trace : GridPeelWork.traceOps a.rows ≤ u*(u+u*u) :=
    (traceOps_bound a.rows).trans (by gcongr)
  change 3*d*(b.rank+1)+k*(18*G.nE+2*G.nV+4+G.nV*(n+m))+
    (a.searchOps+GridPeelWork.traceOps a.rows+a.rows.length*(8*G.nV+4*G.nE+16))+12*(G.nE+1) ≤ 128*u^3
  calc
    _ ≤ 3*u*u+u*(18*u+2*u+4+u*u)+(16*u^3+u*(u+u*u)+u*(8*u+4*u+16))+12*u := by
      gcongr
      exact t.trans b5
    _ ≤ _ := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by dsimp [u]; omega)
      rw [hz,Nat.succ_eq_add_one]
      ring_nf
      omega


/-- In the original graph size the complete readout is cubic up to three
terminal-class logarithms. -/
theorem decodeBudget_graph (G : Network n m) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    decodeBudget G ≤ 1024000*s^3*L^3 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have sp : 1≤s := by dsimp [s]; omega
  have lp : 1≤L := by dsimp [L]; omega
  have es : G.nE ≤ s := by dsimp [s]; omega
  have terms : n+m ≤ G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have lg {z : ℕ} (h : z≤s) : z.log2 ≤ Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right h).trans (Nat.log_le_clog 2 s)
  have ln := lg (z:=n) (by dsimp [s]; omega)
  have lm := lg (z:=m) (by dsimp [s]; omega)
  have cls : LaneClass.count n m ≤ 6*L := by
    dsimp only [LaneClass.count,OptimizedPricing.SparseNewton.k,L]
    omega
  have eL : s ≤ s*L := Nat.le_mul_of_pos_right _ lp
  have sL : L ≤ s*L := Nat.le_mul_of_pos_left _ sp
  have col : colCount G ≤ 13*(s*L) := by
    have h := Nat.mul_le_mul cls (Nat.add_le_add es es)
    unfold colCount
    nlinarith only [h,es,eL]
  have d : s+LaneClass.count n m+colCount G ≤ 20*s*L := by
    nlinarith only [col,cls,eL,sL]
  exact (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left d 3)).trans_eq (by ring)

def certified {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G)
    (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)) :
    AlgorithmArithmeticCG.BoundedWork {a : Answer G // a.check c = true} (decodeBudget G) :=
  let r := read C same b
  ⟨⟨r.value,read_check C same b⟩,r.ops,read_work C same b⟩

end Multiflow.DoubleClique.CompactBasisRead
