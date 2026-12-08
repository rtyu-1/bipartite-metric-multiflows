import Multiflow.Complexity.Registers.DoubleCliqueOriginalRecoveryBits
import Multiflow.Complexity.Registers.DoubleCliquePathBitSize

/-! The compact certificate reader expands one integer numerator per basis
column. The two orientations of an edge are subtracted before route peeling,
so a route weight can be bounded in its own lane before the lanes are joined. -/
namespace Multiflow.DoubleClique.CompactDecodeBits
open CompactTightSystem CompactTightRead CompactBasisRead Island Island.EdgePriceQuery
open GeneratorAssembly RawPaths
open private amount signedTable get_table scaled from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisRead
open private units arcUnits from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightRead
open private positive from Multiflow.Optimization.SupportReduction.DoubleCliqueBasisAnswer
open private minimum from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
open private balances balances_get addAt addAt_get from Multiflow.Optimization.SupportReduction.DoubleCliqueReverseSupport
open private uses_some_edge row_le_loadUnits reduced_le from Multiflow.Complexity.Registers.DoubleCliquePathBitSize

variable {n m : ℕ} {G : Network n m}

theorem scatter_partial {C : Coeff G} {c : E G → ℕ} (b : CompactBasisWeights.Basis C (rhs G c))
    (K : ℕ) (small : ∀ i : Fin b.rank,b.units[i] ≤ K)
    (s : Finset (Fin b.rank)) (j : Fin (colCount G)) :
    (∑ i ∈ s, if b.col i=j then b.units[i] else 0) ≤ K := by
  classical
  by_cases h : ∃ i, b.col i=j
  · obtain ⟨i,rfl⟩ := h
    simp only [b.col.injective.eq_iff,Finset.sum_ite_eq']
    split <;> first | exact small i | exact Nat.zero_le _
  · simp only [not_exists] at h
    simp [h]

theorem scatter_bound {C : Coeff G} {c : E G → ℕ} (b : CompactBasisWeights.Basis C (rhs G c))
    (K : ℕ) (small : ∀ i : Fin b.rank,b.units[i] ≤ K) (j : Fin (colCount G)) :
    (scatter b)[j] ≤ K := by
  simpa only [scatter,Fin.getElem_fin,Vector.getElem_ofFn] using
    scatter_partial b K small Finset.univ j

/-- Both multiplication results in the signed edge table, and their signed
difference, stay within the largest unexpanded basis numerator. -/
theorem signed_registers {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G)
    (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)) (K : ℕ)
    (small : ∀ i : Fin b.rank,b.units[i] ≤ K) (k : Axis n m) (e : E G) :
    let x := fun j : Fin (colCount G) => (scatter b)[j]
    (∀ a : Arc G,0 ≤ amount C x k a ∧ amount C x k a ≤ K) ∧
      |(signedTable C x)[k][e]| ≤ K := by
  let x := fun j : Fin (colCount G) => (scatter b)[j]
  have aB (a : Arc G) : 0 ≤ amount C x k a ∧ amount C x k a ≤ K := by
    simp only [amount,same,capacity_coeff,arcUnits,units]
    split
    · exact ⟨Int.natCast_nonneg _, by exact_mod_cast scatter_bound b K small _⟩
    · exact ⟨le_rfl,Int.natCast_nonneg _⟩
  refine ⟨aB,?_⟩
  change |(signedTable C x)[k][e]| ≤ _
  simp only [signedTable,Fin.getElem_fin,Vector.getElem_ofFn]
  change |amount C x k (.inl e) - amount C x k (.inr e)| ≤ (K:ℤ)
  obtain ⟨_,_⟩ := aB (.inl e)
  obtain ⟨_,_⟩ := aB (.inr e)
  rw [abs_le]
  omega

/-- The same residual array updates used by the physical reverse search,
replayed on a prefix of its emitted routes. -/
def remaining (c : E G → ℕ) (rows : Counts G) : E G → ℕ :=
  rows.foldl (fun r p => (ReverseSupport.finder G).subtract r (p.1.steps.map Prod.fst) p.2) c

theorem remaining_eq (c : E G → ℕ) (rows : Counts G) (e : E G) :
    remaining c rows e = c e-loadUnits rows e := by
  induction rows generalizing c with
  | nil => simp [remaining,loadUnits]
  | cons p ps ih =>
    change remaining _ ps e = c e-((if p.1.uses e then p.2 else 0)+loadUnits ps e)
    rw [ih]
    dsimp only
    rw [(ReverseSupport.finder G).subtract_eq]
    by_cases h : e ∈ p.1.steps.map Prod.fst <;> simp [Route.uses,h,Nat.sub_sub]

private theorem transported_rows {k : ℕ} {a b : Fin k → E G → ℤ} (eq : a=b)
    (r : SparseLaneStock.Assembly G a) : (eq ▸ r : SparseLaneStock.Assembly G b).rows = r.rows := by
  cases eq; rfl

private theorem assembled_lanes {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G)
    (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)) :
    (assemble C same b).rows =
    (List.ofFn fun k : Axis n m => (ReverseSupport.decompose G
      (net hn f (fun j => (scatter b)[j]) k) (conserved (scaled C same b) k)).val).flatten := by
  let j := fun (k : Axis n m) (e : E G) => (signedTable C (fun l => (scatter b)[l]))[k][e]
  let flows := net hn f (fun l => (scatter b)[l])
  have agree : j = flows := funext fun k => funext fun e => get_table C same _ k e
  have hc := conserved (scaled C same b)
  change (agree ▸ SparseLaneStock.assemble G j (agree.symm ▸ hc) : SparseLaneStock.Assembly G flows).rows = _
  rw [transported_rows]
  have from_traces (s : Axis n m → E G → ℤ) (h : ∀ k, LineFlow.Conserved G (fun e => (s k e:ℝ))) :
      (SparseLaneStock.assemble G s h).rows = (List.ofFn fun k =>
        (ReverseSupport.decompose G (s k) (h k)).val).flatten := by
    simp only [SparseLaneStock.assemble,Vector.getElem_ofFn]
  rw [from_traces]
  generalize_proofs h
  change (List.ofFn fun k => (ReverseSupport.decompose G (j k) (h k)).val).flatten = _
  have transfer {f g : Axis n m → E G → ℤ} (e : f=g)
      (a : ∀ k,LineFlow.Conserved G (fun t => (f k t:ℝ)))
      (b : ∀ k,LineFlow.Conserved G (fun t => (g k t:ℝ))) :
      (List.ofFn fun k => (ReverseSupport.decompose G (f k) (a k)).val).flatten =
      (List.ofFn fun k => (ReverseSupport.decompose G (g k) (b k)).val).flatten := by
    cases e; rfl
  exact transfer agree _ _

/-- A joined row still has its original lane weight. Every such route uses
an edge whose load bounds that row before flattening. -/
theorem assembled_weight {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G)
    (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)) (K : ℕ)
    (small : ∀ i : Fin b.rank,b.units[i] ≤ K) {p : Route G × ℕ}
    (mem : p ∈ (assemble C same b).rows) : p.2 ≤ K := by
  rw [assembled_lanes C same b] at mem
  obtain ⟨rows,hm,hp⟩ := List.mem_flatten.mp mem
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hm
  obtain ⟨e,he⟩ := uses_some_edge p.1
  have load := (ReverseSupport.decompose G
    (net hn f (fun j => (scatter b)[j]) k) (conserved (scaled C same b) k)).property.1 e
  rw [load_interpret,Nat.cast_one,div_one] at load
  have signed := (signed_registers C same b K small k e).2
  rw [get_table C same] at signed
  have h : (loadUnits (ReverseSupport.decompose G (net hn f (fun j => (scatter b)[j]) k) (conserved (scaled C same b) k)).val e : ℤ) ≤ |net hn f (fun j => (scatter b)[j]) k e| := by exact_mod_cast load
  exact (row_le_loadUnits hp he).trans (by exact_mod_cast h.trans signed)

/-- For every prefix of one lane, all residual lookups, every value tested by
the minimum, its selected weight and the updated edge array obey one bound. -/
theorem lane_registers {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G)
    (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)) (K : ℕ)
    (small : ∀ i : Fin b.rank,b.units[i] ≤ K) (k : Axis n m) (t : ℕ)
    (es : List (E G)) (nonempty : es ≠ []) :
    let flow := net hn f (fun j => (scatter b)[j]) k
    let rows := (ReverseSupport.decompose G flow (conserved (scaled C same b) k)).val
    let initial := fun e => (flow e).natAbs
    let residual := remaining initial (rows.take t)
    let weight := (minimum residual es nonempty).val
    (∀ e, initial e ≤ K ∧ residual e ≤ initial e) ∧
      weight ≤ K ∧ (∀ e ∈ es, weight ≤ residual e) ∧
      ∀ e,(ReverseSupport.finder G).subtract residual es weight e ≤ residual e := by
  dsimp only
  let flow := net hn f (fun j => (scatter b)[j]) k
  let rows := (ReverseSupport.decompose G flow (conserved (scaled C same b) k)).val
  let initial := fun e => (flow e).natAbs
  let residual := remaining initial (rows.take t)
  have reg (e) : initial e ≤ K ∧ residual e ≤ initial e := by
    have signed := (signed_registers C same b K small k e).2
    rw [get_table C same,←Int.natCast_natAbs] at signed
    exact ⟨by exact_mod_cast signed, (remaining_eq initial _ e).trans_le (Nat.sub_le _ _)⟩
  obtain ⟨⟨e,_,he⟩,low⟩ := (minimum residual es nonempty).property
  refine ⟨reg, he ▸ (reg e).2.trans (reg e).1,low,?_⟩
  intro e
  rw [(ReverseSupport.finder G).subtract_eq]
  split <;> omega

/-- For the next route actually emitted in a lane, the subtraction on every
used edge is exact. This relates its two operands to the remaining amount
after all previously emitted rows. -/
theorem next_subtraction (flow : E G → ℤ)
    (h : LineFlow.Conserved G (fun e => (flow e:ℝ))) (before after : Counts G)
    (p : Route G × ℕ) (split : (ReverseSupport.decompose G flow h).val = before ++ p :: after)
    (e : E G) (use : p.1.uses e) :
    let r := remaining (fun a => (flow a).natAbs) before
    let new := (ReverseSupport.finder G).subtract r (p.1.steps.map Prod.fst) p.2 e
    p.2 ≤ r e ∧ new + p.2 = r e ∧ r e ≤ (flow e).natAbs := by
  have lb := (ReverseSupport.decompose G flow h).property.1 e
  rw [load_interpret,Nat.cast_one,div_one,split] at lb
  have all : loadUnits (before ++ p :: after) e ≤ (flow e).natAbs := by
    rw [←Int.cast_abs,←Int.natCast_natAbs] at lb
    exact_mod_cast lb
  have counted : loadUnits before e + p.2 + loadUnits after e ≤ (flow e).natAbs := by
    simpa [loadUnits,List.map_append,List.sum_append,use,Nat.add_assoc] using all
  have edge : e ∈ p.1.steps.map Prod.fst := by simpa [Route.uses] using use
  dsimp only
  rw [(ReverseSupport.finder G).subtract_eq,if_pos edge,remaining_eq]
  omega

/-- The reverse search adds the outgoing amount and then subtracts the
incoming one. This also bounds the unfinished update between these writes. -/
theorem balance_registers {v d : ℕ} (tail head : Fin d → Fin v) (c : Fin d → ℕ)
    (K : ℕ) (small : ∀ e,c e≤K) (xs : List (Fin d)) (next : Fin d) (u : Fin v) :
    let acc := balances tail head c xs (Vector.replicate v 0)
    |acc[u.val]| ≤ xs.length*(K:ℤ) ∧
    |(addAt acc (tail next) (c next))[u.val]| ≤ (xs.length+1)*(K:ℤ) := by
  let term (i : Fin d) := (if tail i=u then (c i:ℤ) else 0) - (if head i=u then (c i:ℤ) else 0)
  have termB (i) : |term i| ≤ (K:ℤ) := by
    have h : (c i:ℤ) ≤ K := by exact_mod_cast small i
    unfold term
    split <;> split <;> simp <;> omega
  have sumB : |(xs.map term).sum| ≤ xs.length*(K:ℤ) := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_add_le _ _).trans (by linarith [termB i])
  let acc := balances tail head c xs (Vector.replicate v 0)
  have first : |acc[u.val]| ≤ xs.length*(K:ℤ) := by
    simpa only [acc,balances_get,Vector.getElem_replicate,zero_add,term] using sumB
  refine ⟨first,?_⟩
  change |(addAt acc (tail next) (c next))[u.val]| ≤ _
  rw [addAt_get]
  apply (abs_add_le _ _).trans
  have operand : |(if tail next=u then (c next:ℤ) else 0)| ≤ (K:ℤ) := by
    split <;> simp; exact_mod_cast small next
  linarith

/-- The path table keeps the basis denominator. Reducing a reported
integer pair to a rational cannot increase either component. -/
theorem read_weights {hn : 0<n} {f : Pinned G} {c : E G → ℕ} (C : Coeff G)
    (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)) (K : ℕ)
    (den : b.den ≤ K) (small : ∀ i : Fin b.rank,b.units[i] ≤ K) :
    let a := (CompactBasisRead.read C same b).value
    0<a.pathDen ∧ a.pathDen≤K ∧ ∀ r∈a.paths, r.units ≤ K ∧
      ((r.units:ℚ)/a.pathDen).num.natAbs ≤ K ∧ ((r.units:ℚ)/a.pathDen).den ≤ K := by
  refine ⟨b.positive,den,?_⟩
  intro r hr
  change r ∈ ((positive (assemble C same b).rows).map render) at hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have h := assembled_weight C same b K small (List.mem_filter.mp hp).1
  obtain ⟨num,denom⟩ := reduced_le p.2 b.den b.positive
  exact ⟨h,num.trans h,denom.trans den⟩

private theorem cast_basis_bits {d r : ℕ} {C : Matrix (Fin r) (Fin d) ℤ}
    {x y : Fin r → ℕ} (eq : x=y) (b : CompactBasisWeights.Basis C x) (K : ℕ)
    (den : b.den≤K) (h : ∀ i : Fin b.rank,b.units[i]≤K) :
    let a := (eq ▸ b : CompactBasisWeights.Basis C y)
    a.den ≤ K ∧ ∀ i : Fin a.rank,a.units[i]≤K := by
  cases eq; exact ⟨den,h⟩

/-- The outgoing certificate also writes the doubled dual value. All partial
sums of that field use a four-bounded length and one physical capacity per edge. -/
theorem price_registers (c : E G → ℕ) (f : Pinned G) (s : Finset (E G)) :
    (∀ e, c e * edgeLength f e ≤ (Finset.univ.sup c)*4) ∧
    (∑ e ∈ s,c e * edgeLength f e) ≤ G.nE*((Finset.univ.sup c)*4) := by
  have h (e) : c e * edgeLength f e ≤ (Finset.univ.sup c)*4 :=
    Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ e)) (edgeLength_le_four f e)
  refine ⟨h,?_⟩
  calc
    _ ≤ ∑ _e ∈ s,(Finset.univ.sup c)*4 := Finset.sum_le_sum fun e _ => h e
    _ = s.card*((Finset.univ.sup c)*4) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using s.card_le_univ)

/-- The input to the decoder and its integer bound, retaining the very
basis supplied to the original-graph certificate call. The preceding
register bounds apply to this witness with no assumption on capacity values. -/
theorem physical_basis (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
    let C := (SparseCoefficients.compactMeasured hn f).value.coeff
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) (Finset.univ.sup c).size
    ∃ (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (rhs G c)),
      RoundedOriginalSolver.certificate hn hm c = (CompactBasisRead.certified C same b).value ∧
      b.den≤2^H ∧ ∀ i : Fin b.rank,b.units[i]≤2^H := by
  obtain ⟨z,feas,nn,eqC,eqB,cert,_,_,den,nums⟩ := OriginalRecoveryBits.certificate_recovery hn hm c
  let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) (Finset.univ.sup c).size
  refine ⟨eqC,_,cert,?_⟩
  exact cast_basis_bits eqB _ (2^H) (by exact_mod_cast den) (fun i => by exact_mod_cast nums i)

/-- The decoder bound on the certificate returned on the original graph,
in the dimensions of the compact system and the input capacity bit length. -/
theorem physical_weights (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) (Finset.univ.sup c).size
    let a := (RoundedOriginalSolver.certificate hn hm c).val
    0<a.pathDen ∧ a.pathDen≤2^H ∧ ∀ r∈a.paths, r.units≤2^H ∧
      ((r.units:ℚ)/a.pathDen).num.natAbs ≤ 2^H ∧ ((r.units:ℚ)/a.pathDen).den ≤ 2^H := by
  obtain ⟨same,b,cert,den,nums⟩ := physical_basis hn hm c
  dsimp only
  rw [cert]
  exact read_weights _ same b _ den nums

/-- The general solver calls the reader with doubled capacities. Doubling
uses at most one additional bit even if the physical edge set is empty. -/
theorem general_weights (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) ((Finset.univ.sup c).size+1)
    let a := (RoundedOriginalSolver.certificate hn hm (StrongSparseSpectrum.doubledTable (G:=G) c)).val
    0<a.pathDen ∧ a.pathDen≤2^H ∧ ∀ r∈a.paths, r.units≤2^H ∧
      ((r.units:ℚ)/a.pathDen).num.natAbs ≤ 2^H ∧ ((r.units:ℚ)/a.pathDen).den ≤ 2^H := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have maxBound : Finset.univ.sup d ≤ 2*(Finset.univ.sup c) := by
    apply Finset.sup_le
    intro e _
    change StrongSparseSpectrum.doubledTable (G:=G) c e ≤ _
    rw [StrongSparseSpectrum.doubledTable_eq]
    exact Nat.mul_le_mul_left 2 (Finset.le_sup (Finset.mem_univ e))
  have hL : (Finset.univ.sup d).size ≤ (Finset.univ.sup c).size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ,Nat.mul_comm _ 2]
    exact maxBound.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by decide))
  have grow : 2^(CompactRecoveryBits.weightBits (rowCount G) (colCount G) (Finset.univ.sup d).size) ≤
      2^(CompactRecoveryBits.weightBits (rowCount G) (colCount G) ((Finset.univ.sup c).size+1)) := by
    unfold CompactRecoveryBits.weightBits
    gcongr
    all_goals first | exact hL | decide
  obtain ⟨pos,den,weights⟩ := physical_weights hn hm d
  refine ⟨pos,den.trans grow,?_⟩
  intro r mem
  obtain ⟨units,num,den⟩ := weights r mem
  exact ⟨units.trans grow,num.trans grow,den.trans grow⟩

end Multiflow.DoubleClique.CompactDecodeBits
