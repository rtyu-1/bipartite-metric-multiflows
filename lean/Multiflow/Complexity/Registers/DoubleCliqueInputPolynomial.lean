import Multiflow.Complexity.Pricing.DoubleCliqueSparseRegisterPolynomial
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorRootBits
import Multiflow.Optimization.FlowRecovery.DoubleCliqueCompactRepairBudget

/-! The weighted solver doubles the capacities before constructing its
certificate. A repair may then pass through several distinct supports,
while a generator may recursively split its unit graph at bridges.
Their precision can be bounded by the same two constants, chosen before
the original graph, the capacities, or any visited support is known. -/
namespace Multiflow.DoubleClique.InputPolynomial
open CompactTightSystem OriginalRecoveryBits GeneratorChannels
open OptimizedPricing.RecursivePriceScope
variable {n m : ℕ} {G : Network n m}

def input (G : Network n m) (c : Fin G.nE→ℕ) := 2+G.nV+G.nE+(Finset.univ.sup c).size

def repairWidth (G : Network n m) (nz L : ℕ) :=
  let E := rowCount G
  let d := colCount G
  max (denominatorBits E d nz+d*SupportPivotBits.denStep E d)
    (magnitudeBits E d nz L+d*SupportPivotBits.magStep E d)

/-- Includes the empty edge set, for which the maximum in both tables is zero. -/
theorem doubled_bits (c : Fin G.nE→ℕ) :
    (Finset.univ.sup (StrongSparseSpectrum.doubledTable (G:=G) c)).size≤(Finset.univ.sup c).size+1 := by
  let M := Finset.univ.sup c
  have cap : Finset.univ.sup (StrongSparseSpectrum.doubledTable (G:=G) c)≤2*M := by
    apply Finset.sup_le
    intro e mem
    rw [StrongSparseSpectrum.doubledTable_eq]
    exact Nat.mul_le_mul_left 2 (Finset.le_sup mem : c e≤M)
  apply Nat.size_le.mpr
  apply cap.trans_lt
  change 2*M<2^(M.size+1)
  rw [pow_succ]
  have h := Nat.lt_size_self M
  omega

private theorem repair_shape (G : Network n m) (c : Fin G.nE→ℕ) (nz L : ℕ)
    (sparse : nz≤3*colCount G) (bits : L≤(Finset.univ.sup c).size+1) :
    1+rowCount G+colCount G+L≤101*(input G c)^2 := by
  let S := input G c
  let V := 1+G.nV+G.nE
  have big : V+1≤S := by unfold V S input; omega
  have cap : L≤S := by unfold S input; omega
  have cg : Nat.clog 2 V≤V := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
  have scale := (CompactRepairBudget.shape G nz 2 sparse le_rfl).1
  change 2+rowCount G+colCount G+nz≤100*V*(1+Nat.clog 2 V) at scale
  have square : V*(1+Nat.clog 2 V)≤S^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have s2 : S≤S^2 := Nat.le_self_pow (by decide : 2≠0) S
  change _≤101*S^2
  rw [Nat.mul_assoc] at scale
  omega

private theorem generator_shape (G : Network n m) (c : Fin G.nE→ℕ) :
    1+GeneratorRootBits.rootSize G≤200000*(input G c)^3 := by
  let S := input G c
  let V := inputSize G
  have room : V≤S := by unfold V S input inputSize; omega
  have pos : 1≤S := by unfold S input; omega
  have log : V.log2+1≤2*S := by have := Nat.log2_le_self V; omega
  have grow : V*(V.log2+1)^2≤4*S^3 := calc
    _ ≤ S*(2*S)^2 := Nat.mul_le_mul room (Nat.pow_le_pow_left log 2)
    _ = _ := by ring
  have large : 1≤S^3 := one_le_pow₀ pos
  change 1+12*(3332*V*(V.log2+1)^2+5)≤200000*S^3
  rw [Nat.mul_assoc]
  omega

/-- One exponent and one coefficient control the two executions. The repair
term includes the extra numerator bits needed when a common denominator
is combined with a magnitude bound and a power of two is encoded. -/
theorem full_polynomial :
    ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (c : Fin G.nE→ℕ) (nz L : ℕ),
      nz≤3*colCount G → L≤(Finset.univ.sup c).size+1 →
      max (2*repairWidth G nz L+1) (PolynomialWidths.priceWidth (GeneratorRootBits.rootSize G)) ≤
        C*(input G c)^k := by
  obtain ⟨A,j,repair⟩ := PolynomialWidths.recovery_polynomial
  obtain ⟨B,t,cg⟩ := PolynomialWidths.price_polynomial
  let U := A*101^j
  let W := B*200000^t
  refine ⟨2*U+1+W,2*j+3*t,?_⟩
  intro n m G c nz L sparse cap
  let S := input G c
  have pos : 0<S := by unfold S input; omega
  have r : repairWidth G nz L≤U*S^(2*j) := calc
    _ ≤ A*(1+rowCount G+colCount G+L)^j := repair _ _ _ _ sparse
    _ ≤ A*(101*S^2)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (repair_shape G c nz L sparse cap) j)
    _ = _ := by unfold U; rw [mul_pow,←pow_mul]; ring
  have h : PolynomialWidths.priceWidth (GeneratorRootBits.rootSize G)≤W*S^(3*t) := calc
    _ ≤ B*(1+GeneratorRootBits.rootSize G)^t := cg _
    _ ≤ B*(200000*S^3)^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (generator_shape G c) t)
    _ = _ := by unfold W; rw [mul_pow,←pow_mul]; ring
  let F := S^(2*j+3*t)
  have f : 1≤F := one_le_pow₀ pos
  have r' : repairWidth G nz L≤U*F := r.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_right ..)))
  have h' : PolynomialWidths.priceWidth (GeneratorRootBits.rootSize G)≤W*F :=
    h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_left ..)))
  change max _ _≤(2*U+1+W)*F
  apply max_le
  · calc
      _ ≤ 2*(U*F)+F := Nat.add_le_add (Nat.mul_le_mul_left 2 r') f
      _ = (2*U+1)*F := by rw [Nat.add_mul (2*U) 1,Nat.one_mul,Nat.mul_assoc 2 U F]
      _ ≤ _ := Nat.mul_le_mul_right F (Nat.le_add_right ..)
  · exact h'.trans (Nat.mul_le_mul_right F (Nat.le_add_left ..))

theorem joint_polynomial :
    ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (c : Fin G.nE→ℕ) (nz L : ℕ),
      nz≤3*colCount G → L≤(Finset.univ.sup c).size+1 →
      max (2*repairWidth G nz L+1) (cgBits (leafSpace (GeneratorRootBits.rootSize G))) ≤
        C*(input G c)^k := by
  obtain ⟨C,k,h⟩ := full_polynomial
  exact ⟨C,k,fun G c nz L card cap => (max_le_max_left _ (PolynomialWidths.price_covers _).1).trans
    (h G c nz L card cap)⟩

private theorem stored_lengths {d B A : ℕ} {v : Fin d→ℚ} (h : ProtectedReaderBits.Stored B A v) (i : Fin d) :
    (v i).num.natAbs.size≤A+B+1 ∧ (v i).den.size≤A+B+1 := by
  obtain ⟨D,pos,cap,shape⟩ := h
  have fits := shape.fits pos cap i
  have num : (v i).num.natAbs≤2^(A+B) := by
    exact_mod_cast ((Int.natCast_natAbs _).le.trans fits.1)
  constructor
  · exact (Nat.size_le_size num).trans (by rw [Nat.size_pow])
  · exact (Nat.size_le_size fits.2).trans (by rw [Nat.size_pow])

private theorem visit_width {A D M P r j W : ℕ} (atMost : j≤r)
    (reserve : 2*max (D+r*P) (A+r*M)+1≤W) : A+j*M+(D+j*P)+1≤W := by
  have x := Nat.mul_le_mul_right M atMost
  have y := Nat.mul_le_mul_right P atMost
  omega


open Multiflow.AlgorithmArithmeticCG (Fits)
open private sys from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisWeights
open private augZ from Multiflow.Complexity.Rounding.DoubleCliqueSupportPivotBits

/-- Bits needed to store the magnitude of the reduced numerator and the
positive reduced denominator in two equally wide registers. -/
def numdenWidth (q : ℚ) := max q.num.natAbs.size q.den.size

private theorem fits_length {q : ℚ} {t : ℕ} (h : Fits t q) : numdenWidth q ≤ t+1 := by
  have num : q.num.natAbs ≤ 2^t := by
    exact_mod_cast (Int.natCast_natAbs q.num).le.trans h.1
  exact max_le ((Nat.size_le_size num).trans (by rw [Nat.size_pow]))
    ((Nat.size_le_size h.2).trans (by rw [Nat.size_pow]))

/-- Entries read or computed in the minimum-ratio scan and the coordinate
update, including the branch that first negates the dependency direction. -/
def pivotValues {r : ℕ} (y w : Fin r → ℚ) (p i : Fin r) : List ℚ :=
  [w p, -w p, w i, -w i, y p/w p, y p/(-w p), (y p/w p)*w i,
   (y p/(-w p))*(-w i), y i-(y p/w p)*w i, y i-(y p/(-w p))*(-w i)]

/-- Every dependency search, even the last unsuccessful one, and the
arithmetic in each successful minimum-ratio step from the specified start. -/
def DuringSupport {E r : ℕ} (T : KernelSnap.ZMatrix E r) (b : Fin E → ℕ)
    (z : Fin r → ℚ) (W : ℕ) : Prop :=
  ∀ {j y}, SupportPivotBits.Visits T b z j y →
    (∀ i, numdenWidth (y i) ≤ W) ∧
    (SupportTableBits.During (augZ T y) (SupportTableBits.stepBits (E+r) r) ∧
      SupportTableBits.stepBits (E+r) r+1 ≤ W) ∧
    (∀ {w}, (sys T b).find y = some w → ∀ p i q, q ∈ pivotValues y w p i → numdenWidth q ≤ W)

private theorem search_width {E r B A W : ℕ}
    (base : CompactRecoveryBits.weightBits E r 0 ≤ B)
    (reserve : 2*max (B+r*SupportPivotBits.denStep E r) (A+r*SupportPivotBits.magStep E r)+1 ≤ W) :
    SupportPivotBits.directionBits E r ≤ 3*W ∧
    SupportTableBits.stepBits (E+r) r + 1 ≤ 32*W+16 := by
  let L := SupportPivotBits.directionBits E r
  have direction : L ≤ 3*CompactRecoveryBits.weightBits E r 0 := by
    unfold L SupportPivotBits.directionBits SupportTableBits.tableBits CompactRecoveryBits.weightBits
    rw [← Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by omega)
  have bl := le_max_left (B+r*SupportPivotBits.denStep E r) (A+r*SupportPivotBits.magStep E r)
  have al := le_max_right (B+r*SupportPivotBits.denStep E r) (A+r*SupportPivotBits.magStep E r)
  have width : L ≤ 3*W := by omega
  have block : r*(2*L+1) ≤ W := by
    change r*SupportPivotBits.magStep E r ≤ W
    omega
  have dmult : r*L ≤ W := (Nat.mul_le_mul_left r (by omega : L ≤ 2*L+1)).trans block
  have one : r ≤ r*(2*L+1) := by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left r (by omega : 1 ≤ 2*L+1))
  have dim : r ≤ W := one.trans block
  refine ⟨width,?_⟩
  change 3*((L+2)*(r+1)+L+1)+1 ≤ _
  have expand : (L+2)*(r+1)+L+1 = r*L+2*r+2*L+3 := by ring
  omega

private theorem support_arithmetic {E r B A W : ℕ}
    (T : KernelSnap.ZMatrix E r) (unit : ∀ e i, |T e i| ≤ 1) (b : Fin E → ℕ)
    (z : Fin r → ℚ) (base : CompactRecoveryBits.weightBits E r 0 ≤ B)
    (reserve : 2*max (B+r*SupportPivotBits.denStep E r) (A+r*SupportPivotBits.magStep E r)+1 ≤ W)
    (visits : ∀ {j y}, SupportPivotBits.Visits T b z j y → j≤r ∧
      ProtectedReaderBits.Stored (B+j*SupportPivotBits.denStep E r) (A+j*SupportPivotBits.magStep E r) y) :
    DuringSupport T b z (32*W+16) := by
  intro j y v
  obtain ⟨count,point⟩ := visits v
  have search := search_width base reserve
  refine ⟨?_,⟨SupportPivotBits.search_trace T unit y,search.2⟩,?_⟩
  · intro i
    obtain ⟨hn,hd⟩ := stored_lengths point i
    exact (max_le hn hd).trans ((visit_width count reserve).trans (by omega))
  · intro w found p i q mem
    have start : ProtectedReaderBits.Stored B A z := by
      simpa only [Nat.zero_mul,Nat.add_zero] using (visits SupportPivotBits.Visits.start).2
    have ratios := SupportPivotBits.ratio_operands T unit b z B A start v w found p i
    let L := SupportPivotBits.directionBits E r
    let H := (A+r*SupportPivotBits.magStep E r)+(B+r*SupportPivotBits.denStep E r)
    let F := 2*(H+2*L)+1
    have old : H+1 ≤ W := visit_width (j:=r) le_rfl reserve
    have dir : L ≤ 3*W := search.1
    have room : F+1 ≤ 32*W+16 := by dsimp only [F]; omega
    have wid {x : ℚ} (h : Fits F x) := (fits_length h).trans room
    have wp := SupportPivotBits.direction_fits T unit y w found p
    have wi := SupportPivotBits.direction_fits T unit y w found i
    have dirRoom : L+1 ≤ 32*W+16 := by omega
    obtain ⟨pos,neg,mulpos,mulneg,sub⟩ := ratios
    have last : y i-(y p/(-w p))*(-w i) = y i-(y p/w p)*w i := by rw [div_neg_eq_neg_div, neg_mul_neg]
    simp only [pivotValues,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h|h <;> subst q
    · exact (fits_length wp).trans dirRoom
    · exact (fits_length wp.opposite).trans dirRoom
    · exact (fits_length wi).trans dirRoom
    · exact (fits_length wi.opposite).trans dirRoom
    · exact wid pos
    · exact wid neg
    · exact wid mulpos
    · exact wid mulneg
    · exact wid sub
    · rw [last]; exact wid sub

/-- Runs the original price query and uses exactly the point passed to
support elimination in the certificate builder. -/
def certificateSupport (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let label := (OptimizedPricing.RoundedGridReply.original hn hm c).1
  let T := (SparseCoefficients.compactMeasured hn label.val).value
  DuringSupport T.coeff (rhsTable G c) (RoundedOriginalSolver.repairedPoint hn hm c) W

private theorem certificate_bound (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W U : ℕ)
    (bound : let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
      let T := (SparseCoefficients.compactMeasured hn f.val).value
      2*repairWidth G T.cells.length (Finset.univ.sup c).size+1 ≤ W)
    (enlarge : 32*W+16 ≤ U) : certificateSupport hn hm c U := by
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1
  let T := (SparseCoefficients.compactMeasured hn f.val).value
  let z := RoundedOriginalSolver.repairedPoint hn hm c
  have eqC : T.coeff = matrix hn f.val := SparseCoefficients.compact_coeff hn f.val
  have unit (e i) : |T.coeff e i| ≤ 1 := eqC ▸ entry_bound hn f.val _ _
  have visits := @actual_support_visits n m G hn hm c
  have check : DuringSupport T.coeff (rhsTable G c) z (32*W+16) :=
    support_arithmetic T.coeff unit _ z (Nat.le_add_right _ _) bound visits
  intro j y hit
  obtain ⟨coords,table,ratios⟩ := check hit
  exact ⟨fun i => (coords i).trans enlarge,⟨table.1,table.2.trans enlarge⟩,
    fun found p i q mem => (ratios found p i q mem).trans enlarge⟩

/-- On both the half-grid and quarter-grid inputs, all visited coefficients,
dependency table steps and successful ratio updates use one original-input
polynomial. The same constants also dominate the recursive pricing budget. -/
theorem certificate_supports :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m)
      (G : Network n m) (c : Fin G.nE → ℕ),
      let W := C*(input G c)^k
      certificateSupport hn hm c W ∧
      certificateSupport hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) W ∧
      PolynomialWidths.priceWidth (GeneratorRootBits.rootSize G) ≤ W := by
  obtain ⟨A,k,poly⟩ := full_polynomial
  refine ⟨32*A+16,k,?_⟩
  intro n m hn hm G c
  let S := input G c
  let W := A*S^k
  let U := (32*A+16)*S^k
  have s : 1 ≤ S := by unfold S input; omega
  have sk : 1 ≤ S^k := one_le_pow₀ s
  have enlarge : 32*W+16 ≤ U := by dsimp only [W,U]; rw [Nat.add_mul,Nat.mul_assoc]; omega
  have applyBound (t : Fin G.nE → ℕ) (L : (Finset.univ.sup t).size ≤ (Finset.univ.sup c).size+1) :
      certificateSupport hn hm t U ∧ PolynomialWidths.priceWidth (GeneratorRootBits.rootSize G) ≤ U := by
    let f := (OptimizedPricing.RoundedGridReply.original hn hm t).1
    let T := (SparseCoefficients.compactMeasured hn f.val).value
    have width := poly G c T.cells.length (Finset.univ.sup t).size (SparseCoefficients.compact_length hn f.val) L
    have left : 2*repairWidth G T.cells.length (Finset.univ.sup t).size+1 ≤ W := (le_max_left ..).trans width
    have right : PolynomialWidths.priceWidth (GeneratorRootBits.rootSize G) ≤ W := (le_max_right ..).trans width
    exact ⟨certificate_bound hn hm t W U left enlarge,right.trans (by omega)⟩
  have half := applyBound c (Nat.le_succ _)
  exact ⟨half.1,(applyBound _ (doubled_bits c)).1,half.2⟩

end Multiflow.DoubleClique.InputPolynomial
