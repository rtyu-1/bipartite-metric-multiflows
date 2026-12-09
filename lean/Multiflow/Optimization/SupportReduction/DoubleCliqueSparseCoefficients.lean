import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparseNewton
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseCoefficientPrepare
import Multiflow.Optimization.SupportReduction.DoubleCliqueKernelSnap

/-! Integer coefficients for exact recovery and the nonzero coordinate triples
for sparse phase I are prepared together. The compact physical constructor
examines at most three possible rows per column. -/
namespace Multiflow.DoubleClique.SparseCoefficients
open Finset Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.DoubleClique.CompactTightSystem
open private possible ordinary incidence from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightSystem
variable {E d n m : ℕ} {G : Network n m}

structure Table (E d : ℕ) where
  dense : Vector (Vector ℤ E) d
  cells : SparseNewton.Entries E d

def Table.coeff (t : Table E d) : KernelSnap.ZMatrix E d := fun i j => t.dense[j.val][i.val]

private abbrev Column (E : ℕ) := List (Fin E × ℤ)

private def pick (rows : Finset (Fin E)) (v : Fin E → ℤ) : Column E :=
  ((rows.filter (fun i => v i ≠ 0)).sort (· ≤ ·)).map (fun i => (i,v i))

private def tag (j : Fin d) (col : Column E) : SparseNewton.Entries E d :=
  col.map fun z => (z.1,j,(z.2:ℚ))

private def flatten (cols : Vector (Column E) d) : SparseNewton.Entries E d :=
  (List.ofFn (fun j : Fin d => tag j cols[j.val])).flatten

private def fill : Column E → Vector ℤ E
  | [] => Vector.replicate E 0
  | (j,z)::xs => (fill xs).set j z

private def sample (rows : Fin d → Finset (Fin E)) (v : Fin d → Fin E → ℤ) :=
  Vector.ofFn (fun j => pick (rows j) (v j))

private def fromColumns (cols : Vector (Column E) d) : Table E d :=
  ⟨cols.map fill,flatten cols⟩

private theorem fill_rows (ls : List (Fin E)) (v : Fin E → ℤ) (i : Fin E) :
    (fill (ls.map fun j => (j,v j)))[i.val] = if i ∈ ls then v i else 0 := by
  induction ls with
  | nil => simp [fill]
  | cons a xs ih =>
    by_cases h : a=i
    · subst i; simp [fill]
    · have ne : a.val ≠ i.val := fun eq => h (Fin.ext eq)
      simp [fill,Ne.symm h,ne,ih]

private theorem fill_pick (rows : Finset (Fin E)) (v : Fin E → ℤ)
    (cover : ∀ i, v i ≠ 0 → i ∈ rows) (i : Fin E) : (fill (pick rows v))[i.val] = v i := by
  rw [pick,fill_rows]
  by_cases h : v i=0 <;> simp [h,fun nz => cover i nz]

private theorem col_sum (rows : Finset (Fin E)) (v : Fin E → ℤ)
    (cover : ∀ i, v i ≠ 0 → i ∈ rows) (i : Fin E) (j k : Fin d) :
    ((tag k (pick rows v)).map (fun z => if z.1=i ∧ z.2.1=j then z.2.2 else 0)).sum =
      if k=j then (v i:ℚ) else 0 := by
  let S := rows.filter (fun x => v x ≠ 0)
  change (((S.sort (· ≤ ·)).map (fun a => (a,v a))).map _ |>.map _).sum = _
  simp only [List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
  by_cases h : k=j
  · by_cases nz : v i=0 <;> simp [h,Finset.sum_ite_eq',S,nz,fun hn => cover i hn]
  · simp [h]

private theorem sampled_matrix (rows : Fin d → Finset (Fin E)) (v : Fin d → Fin E → ℤ)
    (cover : ∀ j i, v j i ≠ 0 → i ∈ rows j) :
    SparseNewton.matrix (flatten (sample rows v)) = KernelSnap.rational (fun i j => v j i) := by
  ext i j
  simp only [SparseNewton.matrix,flatten,List.map_flatten,List.sum_flatten,List.map_map,
    List.map_ofFn,Function.comp_def,Fin.sum_ofFn,sample,Vector.getElem_ofFn]
  simp only [col_sum _ _ (cover _),Fintype.sum_ite_eq',KernelSnap.rational,Matrix.map_apply,Int.coe_castRingHom]

private theorem sampled_length (rows : Fin d → Finset (Fin E)) (v : Fin d → Fin E → ℤ) :
    (flatten (sample rows v)).length = ∑ j, ((rows j).filter fun i => v j i ≠ 0).card := by
  simp [flatten,sample,tag,pick,List.length_flatten,Fin.sum_ofFn,Function.comp_def]

private theorem sampled_nonzero (rows : Fin d → Finset (Fin E)) (v : Fin d → Fin E → ℤ) :
    ∀ z ∈ flatten (sample rows v), z.2.2 ≠ 0 := by
  intro z hz
  simp only [flatten,List.mem_flatten,List.mem_ofFn] at hz
  obtain ⟨_,⟨j,rfl⟩,hz⟩ := hz
  simp only [tag,sample,Vector.getElem_ofFn,pick,List.mem_map,Finset.mem_sort,Finset.mem_filter] at hz
  obtain ⟨_,⟨i,⟨_,nz⟩,rfl⟩,rfl⟩ := hz
  exact Int.cast_ne_zero.mpr nz

/-- Cache the original integer matrix by columns before forming its nonzero entries. -/
def ofMatrix (C : KernelSnap.ZMatrix E d) : Table E d :=
  let dense := Vector.ofFn fun j => Vector.ofFn (fun i => C i j)
  ⟨dense,flatten (sample (fun _ => univ) (fun j i => dense[j.val][i.val]))⟩

theorem ofMatrix_coeff (C : KernelSnap.ZMatrix E d) : (ofMatrix C).coeff = C := by
  ext i j; simp [Table.coeff,ofMatrix]

theorem ofMatrix_matrix (C : KernelSnap.ZMatrix E d) :
    SparseNewton.matrix (ofMatrix C).cells = KernelSnap.rational C := by
  simpa only [ofMatrix,Vector.getElem_ofFn] using
    sampled_matrix (fun _ : Fin d => (univ : Finset (Fin E))) (fun j i => C i j) (fun _ i _ => mem_univ i)

theorem ofMatrix_length (C : KernelSnap.ZMatrix E d) :
    (ofMatrix C).cells.length = ∑ j, (univ.filter fun i => C i j ≠ 0).card := by
  simpa only [ofMatrix,Vector.getElem_ofFn] using
    sampled_length (fun _ : Fin d => (univ : Finset (Fin E))) (fun j i => C i j)

theorem ofMatrix_nonzero (C : KernelSnap.ZMatrix E d) :
    ∀ z ∈ (ofMatrix C).cells, z.2.2 ≠ 0 := sampled_nonzero _ _

private def possibleRows (G : Network n m) (j : Fin (colCount G)) : Finset (Fin (rowCount G)) :=
  (possible ((colNumber G).symm j)).map (rowNumber G).toEmbedding

private def values (normal : Vector Bool G.nV) (active : Vector Bool (colCount G))
    (j : Fin (colCount G)) (i : Fin (rowCount G)) : ℤ :=
  if active[j.val] then
    match (rowNumber G).symm i, (colNumber G).symm j with
    | .inl e,.inl k => if e=k then 1 else 0
    | .inl e,.inr (_,a) => if e=edge a then 1 else 0
    | .inr _,.inl _ => 0
    | .inr (k,v),.inr (t,a) => if normal[v.val] && decide (k=t) then incidence a v else 0
  else 0

private theorem values_eq (hn : 0<n) (f : Island.Pinned G) :
    values (G:=G) (Vector.ofFn ordinary) (Prepared.flags hn f).value =
      fun j i => CompactTightSystem.matrix hn f i j := by
  funext j i
  simp only [values,Prepared.flags_value,Prepared.flag,Vector.getElem_ofFn,CompactTightSystem.matrix]
  cases hc : (colNumber G).symm j with
  | inl k =>
    cases hr : (rowNumber G).symm i <;>
      simp [entry]; split_ifs <;> simp_all
  | inr w =>
    obtain ⟨t,a⟩ := w
    cases hr : (rowNumber G).symm i with
    | inl e => simp [entry,allowed]; split_ifs <;> simp_all
    | inr w => obtain ⟨k,v⟩ := w; simp [entry,allowed]; split_ifs <;> simp_all

private theorem covers (hn : 0<n) (f : Island.Pinned G) (j i) (nz : CompactTightSystem.matrix hn f i j ≠ 0) :
    i ∈ possibleRows G j :=
  Finset.mem_map_equiv.mpr (support_subset hn f _ (mem_filter.mpr ⟨mem_univ _,nz⟩))

private abbrev Owner (G : Network n m) := OptimizedPricing.SparseNewton.Prepared.ownerTable G

private theorem normal_eq :
    ((Owner G).value.map Option.isNone) = Vector.ofFn (ordinary (G:=G)) := by
  apply Vector.ext
  intro v h
  let i : Fin G.nV := ⟨v,h⟩
  have eq := OptimizedPricing.SparseNewton.Prepared.owner_none G i
  change ((Owner G).value.map Option.isNone)[i.val] = (Vector.ofFn (ordinary (G:=G)))[i.val]
  rw [Vector.getElem_map,Vector.getElem_ofFn]
  change (OptimizedPricing.SparseNewton.Prepared.owners G)[i.val].isNone = _
  cases found : (OptimizedPricing.SparseNewton.Prepared.owners G)[i.val] with
  | none => simpa [ordinary] using (show ∀ t, G.terminal t ≠ i from fun t h => (eq.mp found) ⟨t,h⟩)
  | some t =>
    have ht := (OptimizedPricing.SparseNewton.Prepared.owner_some G i t).mp found
    change false = decide (∀ s, G.terminal s ≠ i)
    exact (decide_eq_false (fun no => no t ht)).symm

/-- Uniform charges for the class/vertex terminal minima, physical edge
prices, candidate tests and materialization of the integer columns. Each
minimum scans one terminal set. The class factor also covers scoring its
signed bit coordinate. Each physical column tests at most three rows. -/
private def construction (G : Network n m) :=
  32*(1+LaneClass.count n m)^2*(1+n+m)*(1+G.nV) + 8*(1+G.nE) +
    64*(1+colCount G) + 4*(1+rowCount G)*colCount G

/-- Cache prices per edge, class potentials per vertex, terminal membership
per vertex and enabled flags per column. Only the candidate rows of each
column are evaluated, including both endpoints of a loop only once. -/
def compactMeasured (hn : 0<n) (f : Island.Pinned G) : Multiflow.AlgorithmArithmeticSparse.Work
    (Table (rowCount G) (colCount G)) :=
  let owners := Owner G
  let active := Prepared.flags hn f
  let data := fromColumns (sample (possibleRows G) (values (owners.value.map Option.isNone) active.value))
  ⟨data,owners.ops + active.ops + 62*(1+colCount G) +
    4*(1+rowCount G)*colCount G + 3*data.cells.length⟩

def compact (hn : 0<n) (f : Island.Pinned G) := (compactMeasured hn f).value

private theorem compact_unfold (hn : 0<n) (f : Island.Pinned G) :
    compact hn f = fromColumns (sample (possibleRows G) (fun j i => CompactTightSystem.matrix hn f i j)) := by
  simp only [compact,compactMeasured,normal_eq,values_eq]

theorem compact_coeff (hn : 0<n) (f : Island.Pinned G) :
    (compact hn f).coeff = CompactTightSystem.matrix hn f := by
  ext i j
  simp only [compact_unfold,Table.coeff,fromColumns,sample,Vector.getElem_map,Vector.getElem_ofFn]
  exact fill_pick _ _ (covers hn f j) i

theorem compact_matrix (hn : 0<n) (f : Island.Pinned G) :
    SparseNewton.matrix (compact hn f).cells = KernelSnap.rational (CompactTightSystem.matrix hn f) := by
  simp only [compact_unfold,fromColumns]
  exact sampled_matrix _ _ (covers hn f)

theorem compact_nonzero (hn : 0<n) (f : Island.Pinned G) :
    ∀ z ∈ (compact hn f).cells, z.2.2 ≠ 0 := by
  rw [compact_unfold]; exact sampled_nonzero _ _

private theorem support_reindex (hn : 0<n) (f : Island.Pinned G) (j : Fin (colCount G)) :
    ((possibleRows G j).filter fun i => CompactTightSystem.matrix hn f i j ≠ 0) =
    (univ.filter fun x => entry hn f x ((colNumber G).symm j) ≠ 0).map (rowNumber G).toEmbedding := by
  ext i
  simp only [Finset.mem_map_equiv,mem_filter,mem_univ,true_and]
  exact ⟨And.right, fun h => ⟨covers hn f j i h,h⟩⟩

theorem compact_length (hn : 0<n) (f : Island.Pinned G) :
    (compact hn f).cells.length ≤ 3*colCount G := by
  simp only [compact_unfold,fromColumns,sampled_length,support_reindex,card_map]
  rw [(colNumber G).symm.sum_comp (fun j => (univ.filter fun x => entry hn f x j ≠ 0).card)]
  exact nnz_bound hn f

/-- Total setup budget, including all membership searches and conversion of
the stored entries to rational coordinates. -/
def compactSetupBudget (G : Network n m) :=
  G.nV*(n+m) + construction G + 9*colCount G

theorem compact_ops (hn : 0<n) (f : Island.Pinned G) :
    (compactMeasured hn f).ops ≤ compactSetupBudget G := by
  change (Owner G).ops + (Prepared.flags hn f).ops + 62*(1+colCount G) +
    4*(1+rowCount G)*colCount G + 3*(compact hn f).cells.length ≤ _
  have owners := OptimizedPricing.SparseNewton.Prepared.owner_table_ops G
  change (Owner G).ops ≤ _ at owners
  have cells := compact_length hn f
  have flags := Prepared.flags_ops hn f
  unfold compactSetupBudget construction
  omega

theorem compactSetupBudget_poly (G : Network n m) :
    let s := 1+G.nV+G.nE
    let l := 1+Nat.clog 2 s
    compactSetupBudget G ≤ 5000*s^4*l^4 := by
  let s := 1+G.nV+G.nE
  let l := 1+Nat.clog 2 s
  let a := s*l
  have sp : 0<s := by dsimp [s]; omega
  have lp : 0<l := by dsimp [l]; omega
  have ap : 0<a := Nat.mul_pos sp lp
  have sa : s≤a := Nat.le_mul_of_pos_right s lp
  have aa : a≤a^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right a ap
  have terminals : n+m ≤ G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have lg {u : ℕ} (hu : u ≤ s) : u.log2 ≤ Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_mono_right hu).trans (Nat.log_le_clog 2 s)
  have ns : n≤s := by dsimp [s]; omega
  have ms : m≤s := by dsimp [s]; omega
  have lanes : LaneClass.count n m ≤ 6*l := by
    dsimp [LaneClass.count,OptimizedPricing.SparseNewton.k,l]
    have := lg ns; have := lg ms; omega
  have vs : G.nV ≤ s := by dsimp [s]; omega
  have es : G.nE ≤ s := by dsimp [s]; omega
  have mult (t : ℕ) (h : t≤s) : LaneClass.count n m*t ≤ 6*a := by
    have ex := Nat.mul_le_mul lanes h
    simpa [a,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ex
  have row : rowCount G ≤ 7*a := by
    unfold rowCount
    have := mult _ vs; omega
  have col : colCount G ≤ 13*a := by
    unfold colCount
    rw [Nat.mul_add]
    have := mult _ es; omega
  have normal : G.nV*(n+m) ≤ a^2 := by
    rw [pow_two]; exact Nat.mul_le_mul (vs.trans sa) (terminals.trans (vs.trans sa))
  have pot : 32*(1+LaneClass.count n m)^2*(1+n+m)*(1+G.nV) ≤ 1568*a^2 := by
    have f : 1+LaneClass.count n m ≤ 7*l := by omega
    have t : 1+n+m ≤ s := by dsimp [s]; omega
    have vv : 1+G.nV ≤ s := by dsimp [s]; omega
    calc
      _ ≤ 32*(7*l)^2*s*s := by gcongr
      _ = _ := by dsimp [a]; ring
  have elem : 4*(1+rowCount G)*colCount G ≤ 416*a^2 := by
    have r : 1+rowCount G ≤ 8*a := by omega
    calc
      _ ≤ 4*(8*a)*(13*a) := by gcongr
      _ = _ := by ring
  have edges : 1+G.nE ≤ s := by dsimp [s]; omega
  have b : compactSetupBudget G ≤ 5000*a^2 := by
    dsimp [compactSetupBudget,construction]; omega
  have high : a^2 ≤ a^4 := Nat.pow_le_pow_right ap (by decide : 2≤4)
  exact (b.trans (Nat.mul_le_mul_left _ high)).trans_eq (by dsimp [a]; ring)

end Multiflow.DoubleClique.SparseCoefficients
