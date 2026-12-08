import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightSystem

/-! Metered preprocessing of the class potentials and the allowed physical
columns for the compact signed-repair system. Each class/vertex minimum
scans the terminals exactly once. -/
namespace Multiflow.DoubleClique.SparseCoefficients.Prepared
open Finset Island Island.EdgePriceQuery CompactTightSystem
open Multiflow.AlgorithmArithmeticSparse (Work)
open private tip inhabitedRoots from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightSystem
variable {n m : ℕ} {G : Network n m}

private def terminals (n m : ℕ) : List (Terminal n m) :=
  (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

private theorem complete (t : Terminal n m) : t ∈ terminals n m := by
  cases t <;> simp [terminals]

/-- The fee covers the signed coordinate, distance, scale, addition and
comparison. A signed bit index is bounded by the number of classes. -/
private def fee (n m : ℕ) := 16*(1+LaneClass.count n m)

private def scan (val : Terminal n m → ℤ) (a : ℤ) : List (Terminal n m) → Work ℤ
  | [] => ⟨a,0⟩
  | t::ts =>
    let z := scan val (min a (val t)) ts
    ⟨z.value,z.ops+fee n m⟩

private theorem scan_lower (val : Terminal n m → ℤ) (a : ℤ) (ts) (x : ℤ) :
    x ≤ (scan val a ts).value ↔ x≤a ∧ ∀ t ∈ ts, x≤val t := by
  induction ts generalizing a with
  | nil => simp [scan]
  | cons t ts ih => simp [scan,ih,le_min_iff,and_assoc]

private theorem scan_cost (val : Terminal n m → ℤ) (a : ℤ) (ts) :
    (scan val a ts).ops = fee n m*ts.length := by
  induction ts generalizing a with
  | nil => simp [scan]
  | cons t ts ih => simp [scan,ih,Nat.mul_succ]

private def height (hn : 0<n) (i : Axis n m) (p : Site n m) (ts : List (Terminal n m)) : Work ℤ :=
  let z := scan (fun t => tip i t p) (tip i (.inl ⟨0,hn⟩) p) ts
  ⟨z.value,z.ops+fee n m⟩

private theorem height_value (hn : 0<n) (i : Axis n m) (p : Site n m) :
    (height hn i p (terminals n m)).value = potential hn i p := by
  change (scan _ _ _).value = _
  apply le_antisymm
  · apply le_inf'
    have cert := (scan_lower (fun t => tip i t p) (tip i (.inl ⟨0,hn⟩) p) (terminals n m) _).mp le_rfl
    exact fun t _ => cert.2 t (complete t)
  · apply (scan_lower ..).mpr
    exact ⟨inf'_le _ (mem_univ _),fun t _ => inf'_le _ (mem_univ _)⟩

private theorem height_cost (hn : 0<n) (i : Axis n m) (p : Site n m) :
    (height hn i p (terminals n m)).ops = fee n m*(1+n+m) := by
  simp only [height,scan_cost,terminals,List.length_append,List.length_map,List.length_finRange]
  ring

private def test (H : Vector (Vector (Work ℤ) G.nV) (LaneClass.count n m))
    (price : Vector ℕ G.nE) (j : Fin (colCount G)) : Work Bool :=
  match (colNumber G).symm j with
  | .inl e => ⟨decide (price[e.val]=0),1⟩
  | .inr (i,a) => ⟨decide (H[i.val][(head a).val].value-H[i.val][(tail a).val].value = price[(edge a).val]),2⟩

private theorem test_cost (H : Vector (Vector (Work ℤ) G.nV) (LaneClass.count n m))
    (price : Vector ℕ G.nE) (j : Fin (colCount G)) : (test H price j).ops ≤ 2 := by
  unfold test
  split <;> dsimp only <;> omega

def flag (hn : 0<n) (f : Pinned G) (j : Fin (colCount G)) : Bool :=
  match (colNumber G).symm j with
  | .inl e => decide (edgeLength f e = 0)
  | .inr (i,a) => allowed hn f i a

/-- Store every minimum and physical price once, then test each physical
column. The counter includes the terminal scans and the actual branch (one
comparison for slacks, a subtraction and a comparison for class arcs). -/
def flags (hn : 0<n) (f : Pinned G) : Work (Vector Bool (colCount G)) :=
  let ts := terminals n m
  let H := Vector.ofFn fun i : Axis n m => Vector.ofFn fun v : V G => height hn i (f.val v) ts
  let price := Vector.ofFn fun e : E G => edgeLength f e
  let data := Vector.ofFn (test H price)
  ⟨data.map Work.value,
    (∑ i : Axis n m, ∑ v : V G, H[i.val][v.val].ops) + 8*(1+G.nE) +
    ∑ j : Fin (colCount G), data[j.val].ops⟩

theorem flags_value (hn : 0<n) (f : Pinned G) (j : Fin (colCount G)) :
    (flags hn f).value[j.val] = flag hn f j := by
  simp only [flags,Vector.getElem_map,Vector.getElem_ofFn,test,flag]
  cases h : (colNumber G).symm j with
  | inl e => simp [h,Vector.getElem_ofFn]
  | inr z => obtain ⟨i,a⟩ := z; simp [h,Vector.getElem_ofFn,height_value,allowed]

theorem flags_ops (hn : 0<n) (f : Pinned G) :
    (flags hn f).ops ≤ 32*(1+LaneClass.count n m)^2*(1+n+m)*(1+G.nV) +
      8*(1+G.nE) + 2*colCount G := by
  simp only [flags,Vector.getElem_ofFn,height_cost,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    unfold fee
    ring_nf; omega
  · exact (sum_le_sum (s:=univ) (fun j _ => test_cost _ _ j)).trans_eq (by simp [Nat.mul_comm])

end Multiflow.DoubleClique.SparseCoefficients.Prepared
