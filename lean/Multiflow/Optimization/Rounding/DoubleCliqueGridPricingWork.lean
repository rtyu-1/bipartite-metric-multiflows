import Multiflow.Optimization.Rounding.DoubleCliqueGridPricing

/-! Component costs of the fixed-grid original-price program. The grid
counter counts comparisons; the support counter is the work of the support
finder. Integer joins and trims use the assembly report of the returned paths. -/
namespace Multiflow.DoubleClique.OptimizedPricing.GridPricing

open SparseNewton RowDual Barrier
open private log_monomial from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget
open private numerator from Multiflow.Optimization.Rounding.DoubleCliqueGridPricing
open private extraction_bound from Multiflow.Optimization.Pricing.DoubleCliquePhysicalPricing

variable {n m : ℕ} {G : Network n m}

private theorem comparisons (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    let K := GridArcs.denominator G
    let U := BoundedQuery.upper b
    (solve hn hm b).gridComparisons = k n m*G.nE*((K*(U+1)).log2+2) := by
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  let w := fun j : RowIndex G => (BoundedMultipliers.solve hn hm b).mass[j]
  let table := (netTable G w).value
  have entry (j : Fin (k n m)) (e : Fin G.nE) :
      (GridArcs.quantize K U table[j][e]).2 = (K*(U+1)).log2+2 := by
    apply (GridArcs.quantize_spec K U _ (GridArcs.denominator_pos G) ?_).2.2
    have eq : table[j][e] = net G w (number.symm j) e := by
      simpa only [Equiv.apply_symm_apply] using netTable_get G w (number.symm j) e
    rw [eq]
    exact (solve_net_bound hn hm b (number.symm j) e).trans
      (add_le_add_right (by exact_mod_cast BoundedQuery.le_upper b e) 1)
  change (∑ j : Fin (k n m), ∑ e : Fin G.nE, ((integerTable G K U table)[j][e]).2) = _
  simp_rw [integerTable_get]
  change (∑ j : Fin (k n m), ∑ e : Fin G.nE, (GridArcs.quantize K U table[j][e]).2) = _
  calc
    _ = ∑ _ : Fin (k n m), ∑ _ : Fin G.nE, ((K*(U+1)).log2+2) :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun e _ => entry j e))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_assoc,K,U]

private theorem support_table (J : Coordinate n m → Fin G.nE → ℤ) :
    (∑ i : Fin (k n m), ((axisTable G J)[i]).2) ≤
      k n m*(16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) := by
  simp only [axisTable,Fin.getElem_fin,Vector.getElem_ofFn]
  calc
    _ ≤ ∑ _ : Fin (k n m), (G.nE+G.nV+1)*(16*(1+G.nE+3*G.nV)^2) :=
      Finset.sum_le_sum (fun i _ => (GridProjection.axisReport_spec G (J (number.symm i))).2)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]; ring

private theorem support_work (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    (solve hn hm b).supportOps ≤ k n m*(16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) := by
  let J := numerator (integerTable G (GridArcs.denominator G) (BoundedQuery.upper b)
    (netTable G (fun j => (BoundedMultipliers.solve hn hm b).mass[j])).value)
  change (∑ i : Fin (k n m), (completeAxes G J)[i].1.2.1) ≤ _
  convert support_table J using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [completeAxes,axisTable,Fin.getElem_fin,Vector.getElem_ofFn]
  rfl

private theorem assembly_work (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    (solve hn hm b).assembled.ops ≤
      G.nE+k n m+(G.nE*(G.nV+2)+2)*(k n m*(G.nE+G.nV)) := by
  exact (solve hn hm b).assembly_bound

/-- Bounds on all five reported components of the actual fixed-grid call,
with an exact count for grid comparisons. -/
theorem component_bounds (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
    let a := solve hn hm b
    let K := GridArcs.denominator G
    let U := BoundedQuery.upper b
    a.lpOps ≤ OriginalQueryBudget.multiplierAllowance G ∧
    a.tableOps ≤ 100*QueryBudget.graphSize G ∧
    a.gridComparisons = k n m*G.nE*((K*(U+1)).log2+2) ∧
    a.supportOps ≤ k n m*(16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2) ∧
    a.assembled.ops ≤ G.nE+k n m+(G.nE*(G.nV+2)+2)*(k n m*(G.nE+G.nV)) :=
  ⟨OriginalQueryBudget.multiplier_query hn hm b legal, netTable_bound G _,
    comparisons hn hm b, support_work hn hm b, assembly_work hn hm b⟩

private theorem lanes (G : Network n m) :
    let s := 1+G.nV+G.nE
    1+k n m ≤ 4*(1+Nat.clog 2 s) ∧ 1+k n m ≤ 8*s := by
  let s := 1+G.nV+G.nE
  have term := QueryBudget.terminal_count G
  have lg (u : ℕ) (le : u ≤ s) : u.log2 ≤ Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right le).trans (Nat.log_le_clog 2 s)
  have ls := lg n (by dsimp [s]; omega)
  have rs := lg m (by dsimp [s]; omega)
  have lp := Nat.log2_le_self n
  have rp := Nat.log2_le_self m
  change 1+k n m ≤ 4*(1+Nat.clog 2 s) ∧ 1+k n m ≤ 8*s
  dsimp only [k] at *
  dsimp [s] at *
  omega

private theorem grid_width (G : Network n m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    (GridArcs.denominator G*(BoundedQuery.upper b+1)).log2+2 ≤ 34*L := by
  let D := QueryBudget.graphSize G
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have limit := OriginalQueryBudget.limit_polynomial G (OriginalQueryBudget.rowBudget_le G)
    (BoundedQuery.upper_le b _ legal)
  have den : K ≤ 32*D := by dsimp [K,D,GridArcs.denominator,QueryBudget.graphSize]; nlinarith
  have h0 : K*(U+1) ≤ 2^14*D^6*1^0 := (Nat.mul_le_mul den limit).trans_eq (by ring)
  have d0 : D ≤ 2^3*s^2*1^0 := (Nat.mul_le_mul_right s (lanes G).2).trans_eq (by ring)
  have lg := log_monomial (K*(U+1)) D 1 14 6 0 h0
  have ld := log_monomial D s 1 3 2 0 d0
  have cp : (K*(U+1)).log2 + 2 ≤ 34*L := by
    rw [Nat.log2_eq_log_two]
    have le := Nat.log_le_clog 2 (K*(U+1))
    dsimp [L]; omega
  exact cp

private theorem grid_bound (G : Network n m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    k n m*G.nE*((GridArcs.denominator G*(BoundedQuery.upper b+1)).log2+2) ≤ 136*s*L^2 := by
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have cp := grid_width G b legal
  have extra := (lanes G).1
  change 1+k n m ≤ 4*L at extra
  have k4 : k n m ≤ 4*L := by omega
  have es : G.nE ≤ s := by dsimp [s]; omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul k4 es) cp).trans_eq (by dsimp only [s,L];ring)

private theorem assembly_bound (G : Network n m) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    G.nE+k n m+(G.nE*(G.nV+2)+2)*(k n m*(G.nE+G.nV)) ≤ 25*s^3*L := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have k4 := (lanes G).1
  change 1 + k n m ≤ 4*L at k4
  have pos : 1 ≤ s := by dsimp [s];omega
  have lp : 1 ≤ L := by dsimp [L];omega
  have first : G.nE+k n m ≤ 5*s*L := by
    have le : s ≤ s*L := Nat.le_mul_of_pos_right _ lp
    have ll : L ≤ s*L := Nat.le_mul_of_pos_left _ pos
    have es : G.nE ≤ s := by dsimp [s];omega
    nlinarith only [le,ll,k4,es]
  have costs : G.nE*(G.nV+2)+2 ≤ 5*s^2 := by dsimp [s]; nlinarith
  have count : k n m*(G.nE+G.nV) ≤ 4*L*s := Nat.mul_le_mul (by omega) (by dsimp [s];omega)
  have grow : s ≤ s^3 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 3 by decide)
  have t := Nat.add_le_add first (Nat.mul_le_mul costs count)
  have g := Nat.mul_le_mul_right L grow
  change _ ≤ 25*s^3*L
  nlinarith only [t,g]

/-- Per-call graph bound for the LP estimate, net table, grid comparisons,
augmenting-support finder and joining and trimming the emitted integer paths. -/
theorem component_work (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
    let a := solve hn hm b
    let s := 1+G.nV+G.nE
    a.lpOps+a.tableOps+a.gridComparisons+a.supportOps+a.assembled.ops ≤
      8960001161*s^3*(1+Nat.clog 2 s)^4 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  obtain ⟨lp,table,grid,support,asm⟩ := component_bounds hn hm b legal
  have a := (Nat.add_le_add table support).trans (extraction_bound G)
  have bnd := (grid.le.trans (grid_bound G b legal))
  have joined := asm.trans (assembly_bound G)
  have ss : 1 ≤ s := by dsimp [s]; omega
  have positive : 1 ≤ L := by dsimp [L];omega
  have sr : s.sqrt+1 ≤ 2*s := by have := Nat.sqrt_le_self s;omega
  have lp' := lp.trans (Nat.mul_le_mul_right (L^4) (Nat.mul_le_mul_left (4480000000*s^2) sr))
  have l4 : L ≤ L^4 := by simpa using Nat.pow_le_pow_right positive (show 1 ≤ 4 by decide)
  have s3 : s ≤ s^3 := by simpa using Nat.pow_le_pow_right ss (show 1 ≤ 3 by decide)
  have l2 := Nat.pow_le_pow_right positive (show 2 ≤ 4 by decide)
  have a' := Nat.mul_le_mul_left (s^3) l4
  have b' := Nat.mul_le_mul s3 l2
  change _ ≤ 1000*s^3*L at a
  change _ ≤ 136*s*L^2 at bnd
  change _ ≤ 25*s^3*L at joined
  change _ ≤ 8960001161*s^3*L^4
  nlinarith only [lp',a,bnd,joined,a',b']

private theorem grid_ops (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
    let s := 1+G.nV+G.nE
    (solve hn hm b).gridOps ≤ 1000*s^3*(1+Nat.clog 2 s)^4 := by
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let arc := (netTable G (fun j => (BoundedMultipliers.solve hn hm b).mass[j])).value
  have work := GridQuantWork.ops_bound G K U (fun i e => arc[number i][e])
  have bound := grid_width G b legal
  change (K*(U+1)).log2+2 ≤ 34*L at bound
  have w : (K*(U+1)).log2+1 ≤ 34*L := by omega
  have lanes := (lanes G).1
  have kl : k n m ≤ 4*L := (Nat.le_add_left ..).trans lanes
  have sites := QueryBudget.terminal_count G
  have verts : n ≤ s := by dsimp [s]; omega
  have terms : m ≤ s := by dsimp [s]; omega
  have edges : G.nE ≤ s := by dsimp [s]; omega
  change (quantizedTable G K U arc).ops ≤ 1000*s^3*L^4
  apply work.trans
  dsimp only
  calc
    _ ≤ 21+s+s+s+4*(34*L)+(4*L)*s*(3*(34*L)+4) := by gcongr
    _ ≤ _ := by
      obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by dsimp [s];omega)
      obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by dsimp [L];omega)
      rw [hx,hy]
      simp only [Nat.succ_eq_add_one]
      ring_nf
      omega

private theorem peel_ops (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    let s := 1+G.nV+G.nE
    (solve hn hm b).peelOps ≤ 16*s^3*(1+Nat.clog 2 s) := by
  let J := numerator (integerTable G (GridArcs.denominator G) (BoundedQuery.upper b)
    (netTable G (fun j => (BoundedMultipliers.solve hn hm b).mass[j])).value)
  change (∑ i : Fin (k n m), (completeAxes G J)[i].1.2.2) ≤ _
  simp only [completeAxes,Fin.getElem_fin,Vector.getElem_ofFn]
  exact (GridPeelWork.coordinates_bound J).trans (GridPeelWork.peelAllowance_bound G)

/-- Arithmetic and comparisons on the common dyadic grid, every successful
peel and the terminating reverse search, on the very same bounded reply. -/
theorem metered_work (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
    let a := solve hn hm b
    let s := 1+G.nV+G.nE
    a.lpOps+a.tableOps+a.gridOps+a.supportOps+a.peelOps+a.assembled.ops ≤
      9000000000*s^3*(1+Nat.clog 2 s)^4 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let a := solve hn hm b
  have old := component_work hn hm b legal
  have gr := grid_ops hn hm b legal
  have pe := peel_ops hn hm b
  change a.lpOps+a.tableOps+a.gridComparisons+a.supportOps+a.assembled.ops ≤ 8960001161*s^3*L^4 at old
  change a.gridOps ≤ 1000*s^3*L^4 at gr
  change a.peelOps ≤ 16*s^3*L at pe
  have le : L ≤ L^4 := by simpa using Nat.pow_le_pow_right (show 0<L by dsimp [L]; omega) (show 1≤4 by decide)
  have pe' := pe.trans (Nat.mul_le_mul_left (16*s^3) le)
  change a.lpOps+a.tableOps+a.gridOps+a.supportOps+a.peelOps+a.assembled.ops ≤ 9000000000*s^3*L^4
  nlinarith only [old,gr,pe',Nat.zero_le a.gridComparisons,Nat.zero_le (s^3*L^4)]

/-- Preparing private leaves and signed orientations, selecting terminal
prefixes, projecting real endpoints and erasing loops on the actual rows. -/
theorem auxiliary_work (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ) :
    let s := 1+G.nV+G.nE
    (solve hn hm b).auxOps ≤ 256*s^2*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  let J := numerator (integerTable G (GridArcs.denominator G) (BoundedQuery.upper b)
    (netTable G (fun j => (BoundedMultipliers.solve hn hm b).mass[j])).value)
  change (∑ i : Fin (k n m), (completeAxes G J)[i].2) ≤ _
  simp only [complete_get]
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    GridPeelWork.fullAxis_aux_bound G (J (number.symm i)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at bound
  have k4 : k n m ≤ 4*(1+Nat.clog 2 s) := (Nat.le_add_left ..).trans (lanes G).1
  exact bound.trans ((Nat.mul_le_mul_right (64*s^2) k4).trans_eq (by ring))

theorem full_work (hn : 0<n) (hm : 0<m) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ RawPriceLoop.limit G.nE (PhysicalPricing.allowance G)) :
    let a := solve hn hm b
    let s := 1+G.nV+G.nE
    a.lpOps+a.tableOps+a.gridOps+a.supportOps+a.peelOps+a.assembled.ops+a.auxOps ≤
      9000000256*s^3*(1+Nat.clog 2 s)^4 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have s3 : s^2 ≤ s^3 := Nat.pow_le_pow_right (by dsimp [s];omega) (by decide)
  have l4 : L ≤ L^4 := by simpa using Nat.pow_le_pow_right (show 0<L by dsimp [L];omega) (show 1≤4 by decide)
  have aux := (auxiliary_work hn hm b).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 256 s3) l4)
  exact (Nat.add_le_add (metered_work hn hm b legal) aux).trans_eq (by ring)

/-- Charge one per-call bound on each call made, including the zero
projection, and add the accumulated Gram–Schmidt cost of this grid driver. -/
theorem original_components (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let out := original hn hm c
    let s := 1+G.nV+G.nE
    out.2.1 * (8960001161*s^3*(1+Nat.clog 2 s)^4) + out.2.2 ≤
      8960001193*s^4*(1+Nat.clog 2 s)^4 := by
  let s := 1+G.nV+G.nE
  let L := (1+Nat.clog 2 s)^4
  have degree : G.nE+1 ≤ s := by dsimp [s];omega
  have calls := Nat.mul_le_mul_right (8960001161*s^3*L) ((original_spec hn hm c).2.1.trans degree)
  have grow : s^4 ≤ s^4*L := Nat.le_mul_of_pos_right _ (by dsimp [L]; positivity)
  have proj := (original_spec hn hm c).2.2.trans
    (Nat.mul_le_mul_left 32 ((Nat.pow_le_pow_left degree 4).trans grow))
  change (original hn hm c).2.1*(8960001161*s^3*L)+(original hn hm c).2.2 ≤ 8960001193*s^4*L
  exact (Nat.add_le_add calls proj).trans_eq (by ring)

end Multiflow.DoubleClique.OptimizedPricing.GridPricing
