import Multiflow.Complexity.Registers.DoubleCliqueCapacityDecompositionBits
import Multiflow.Complexity.Pricing.DoubleCliqueFastFrameBits
import Multiflow.Complexity.Pricing.DoubleCliqueInitialPoolBits

/-! Each exchange forms a fresh integral column by summing weighted columns
and dividing exactly by the current determinant. The determinant cancels
before bounding the next matrix. A new column can therefore grow by at most
the dimension; the dyadic trace bounds the number of such exchanges. -/
namespace Multiflow.DoubleClique.ConeExchangeBits
open CapacityRays CapacityDecompositionBits Matrix Multiflow.Algorithm.ArithmeticCone
open Multiflow.AlgorithmArithmeticCG (Fits)
open private reduced_le from Multiflow.Complexity.Registers.DoubleCliquePathBitSize
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private descend from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeRun
open private visit_invariant modulus_le from Multiflow.Complexity.Registers.DoubleCliqueCapacityDecompositionBits
open private short_coord removedNumer from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticShortResidues
open private order_eq from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionOrder
open Multiflow.Algorithm.ArithmeticDivision
open private price_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction
variable {p n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private theorem append_exchange {k d g t len : ℕ} (tr : Trace k d g len)
    (lt : t<g) (cut : k*t+g≤k*g) : Trace k d t (len+1) := by
  induction tr with
  | nil => exact Trace.step lt cut (.nil t)
  | step a b _ ih => exact Trace.step a b (ih lt cut)

private theorem row_sum {f : Frame p} {b : Coords p} (s : ShortCone.Step f b)
    (M : ℤ) (nonneg : 0≤M) (small : ∀i j,|f.A i j|≤M) (r : Fin p)
    (I : Finset (Fin p)) : |∑ j ∈ I, f.A r j*(s.W j:ℤ)| ≤ (p:ℤ)*M*f.d := by
  have h (j : Fin p) : |f.A r j*(s.W j:ℤ)| ≤ M*(f.d:ℤ) := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul (small r j) (by exact_mod_cast s.bounded j) (Int.natCast_nonneg _) nonneg
  calc
    _ ≤ ∑ j ∈ I, |f.A r j*(s.W j:ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ I, M*(f.d:ℤ) := Finset.sum_le_sum fun j _ => h j
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      have card : I.card ≤ p := by simpa only [Fintype.card_fin] using I.card_le_univ
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (mul_nonneg nonneg (Int.natCast_nonneg _))

private theorem new_column {f : Frame p} {b : Coords p} (s : ShortCone.Step f b)
    (M : ℤ) (nn : 0≤M) (h : ∀i j,|f.A i j|≤M) (r : Fin p) :
    |s.a r| ≤ p*M := by
  have bound := row_sum s M nn h r Finset.univ
  have exactDivision := congrFun s.dir r
  change (∑ j,f.A r j*(s.W j:ℤ))=(f.d:ℤ)*s.a r at exactDivision
  rw [exactDivision,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),mul_comm (f.d:ℤ)] at bound
  exact le_of_mul_le_mul_right bound (by exact_mod_cast f.positive : (0:ℤ)<f.d)

/-- Explicit depth witness for the actual matrix and the determinant trace.
It is the initial matrix of the executable run that determines the bound. -/
private theorem exchange_trace (S : Start G c l p) (L : ℕ) (h : ∀ i j, |S.f.A i j|≤2^L)
    {f b P} (visit : Visit S f b P) :
    ∃ t, Trace (4*p) S.f.d f.d t ∧ ∀ i j,|f.A i j|≤2^(L+t*p) := by
  induction visit with
  | initial => exact ⟨0,.nil _,by simpa using h⟩
  | @child f b P v large s chosen ih =>
    obtain ⟨t,tr,matrix⟩ := ih
    refine ⟨t+1,append_exchange tr s.smaller s.shrink,?_⟩
    intro i j
    rw [s.basis]
    by_cases eq : j=s.i
    · subst j
      rw [Matrix.updateCol_self]
      have bound := new_column s _ (by positivity) matrix i
      have dim : (p:ℤ)≤2^p := by exact_mod_cast (Nat.lt_two_pow_self (n:=p)).le
      calc
        _ ≤ _ := bound
        _ ≤ 2^(L+t*p)*2^p := by
          rw [mul_comm (p:ℤ)]; exact mul_le_mul_of_nonneg_left dim (by positivity)
        _ = _ := by rw [←pow_add]; congr 1; ring
    · rw [Matrix.updateCol_ne eq]
      exact (matrix i j).trans (pow_le_pow_right₀ (by decide) (by rw [Nat.add_mul]; omega))

def matrixBits (p L H : ℕ) := L+(4*p*H)*p

theorem visited_matrix (S : Start G c l p) (L H : ℕ) (small : ∀i j, |S.f.A i j|≤2^L)
    (height : S.f.d≤2^H) {f b P} (visit : Visit S f b P) (i j : Fin p) :
    |f.A i j| ≤ 2^matrixBits p L H := by
  obtain ⟨t,tr,mat⟩ := exchange_trace S L small visit
  have pp : 0<p := by have := i.isLt; omega
  have depth := tr.dyadic (by omega) f.positive H height
  apply (mat i j).trans
  apply pow_le_pow_right₀ (by decide)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ depth) _

/-- The actual integer summands, all partial sums, the positive denominator
and the quotient written as the next column. -/
theorem ray_registers (S : Start G c l p) (L H : ℕ) (small : ∀ i j, |S.f.A i j|≤2^L)
    (height : S.f.d≤2^H) {f b P} (visit : Visit S f b P) (large : 1<f.d)
    (r : Fin p) (I : Finset (Fin p)) :
    let s := ShortCone.step f large P b
    let M := matrixBits p L H
    (∀ j, |f.A r j*(s.W j:ℤ)| ≤ 2^(M+H)) ∧
      |∑ j ∈ I,f.A r j*(s.W j:ℤ)| ≤ 2^(M+H+p) ∧
      0<f.d ∧ f.d≤2^H ∧ |s.a r|≤2^M := by
  let s := ShortCone.step f large P b
  let M := matrixBits p L H
  have mat := visited_matrix S L H small height visit
  obtain ⟨t,tr,_⟩ := exchange_trace S L small visit
  have modBound := tr.order.1.trans height
  have modulus : (f.d:ℤ)≤2^H := by exact_mod_cast modBound
  have sum := row_sum s (2^M) (by positivity) mat r I
  have dim : (p:ℤ)≤2^p := by exact_mod_cast (Nat.lt_two_pow_self (n:=p)).le
  have sum' : |∑ j ∈ I,f.A r j*(s.W j:ℤ)| ≤ 2^(M+H+p) := by
    apply sum.trans
    rw [pow_add,pow_add,mul_comm _ (2^p),mul_assoc]
    exact mul_le_mul dim (mul_le_mul_of_nonneg_left modulus (by positivity)) (by positivity) (by positivity)
  refine ⟨?_,sum',f.positive,modBound,?_⟩
  · intro j
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),pow_add]
    exact mul_le_mul (mat r j) (by exact_mod_cast (s.bounded j).trans modBound) (Int.natCast_nonneg _) (by positivity)
  · have child := visited_matrix S L H small height (Visit.child visit large s rfl) r s.i
    rwa [s.basis,Matrix.updateCol_self] at child

/-- The stored winner of any suffix of the actual ratio scan is one of
the bounded quotients evaluated at that pivot. -/
theorem candidate_register (S : Start G c l p) {B H : ℕ} (capacity : ∀ e,c e≤2^B)
    (height : S.f.d≤2^H) {f b P} (visit : Visit S f b P) (large : 1<f.d)
    (xs : List (Fin p)) (i : Fin p) (u : ℚ) :
    let s := ShortCone.step f large P b
    (best b s.W xs).candidate=some (i,u) → Fits (B+H+H) u := by
  dsimp only
  let s := ShortCone.step f large P b
  intro found
  have spec := (best_spec b s.W xs).2
  rw [found] at spec
  exact spec.2.1 ▸ (pivot_target_arithmetic S visit capacity height large i).1

/-- The dual price used to build the capacity cone is formed by a rational
division before its cast to a real. The serialized numerator is at most four
and the denominator is exactly two, for arbitrary physical capacities. -/
theorem physical_price (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    let a := initial G (RoundedOriginalSolver.certificate hn hm c).val
    a.dualDen=2 ∧ a.lengths e≤4 ∧ Fits 2 ((a.lengths e:ℚ)/a.dualDen) ∧
      a.price e=((((a.lengths e:ℚ)/a.dualDen):ℚ):ℝ) := by
  obtain ⟨same,b,eq,_,_⟩ := CompactDecodeBits.physical_basis hn hm c
  dsimp only
  rw [eq]
  let f := (OptimizedPricing.RoundedGridReply.original hn hm c).1.val
  have len := Island.EdgePriceQuery.edgeLength_le_four f e
  obtain ⟨hn,hd⟩ := reduced_le (Island.EdgePriceQuery.edgeLength f e) 2 (by decide)
  refine ⟨rfl,len,⟨?_,hd.trans (by decide)⟩,rfl⟩
  rw [←Int.natCast_natAbs]
  exact_mod_cast hn.trans len

/-- On return, take the actual recursive child result as the argument of
the lift. The public matrix of the child and its target vector are both
those created by this very pivot. -/
theorem return_registers (S : Start G c l p) {H : ℕ}
    (height : S.f.d≤2^H) {f b P} (visit : Visit S f b P) (large : 1<f.d) (i j : Fin p) :
    let s := ShortCone.step f large P b
    let next := fun j : Fin p => (Vector.ofFn (nextCoords b s.W s.i f.d))[j]
    ∀ nn : ∀ j,0≤next j,
      let child := descend s.frame next nn s.pool
      let R := 4*p*H+H
      let t := child.rayCoords i s.i/(f.d:ℚ)
      Fits R (child.rayCoords i j) ∧ Fits (R+H) t ∧ Fits (H+(R+H)) ((s.W j:ℚ)*t) ∧
        Fits (R+(H+(R+H))+1) (liftCoords (child.rayCoords i) s.W s.i f.d j) := by
  dsimp only
  intro nn
  exact pivot_lift_arithmetic S visit height large _ i j

/-- The prefix matrix bound starts at the concrete checked frame. -/
theorem prepared_matrix (c : Fin G.nE → ℕ) (even : InnerEuler G c) (a : CapacityReduction.Fractional G)
    (ok : a.check c=true) :
    let S := (SparseCapacityReduction.prepareCone c even a ok).setup.value
    ∀ i j,|S.f.A i j|≤2^FastFrameBits.basisBits G := by
  obtain ⟨ps,read,_,feas,adm,opt⟩ := OutputCheck.check_primal_dual G c a.pathDen a.paths a.dualDen a.lengths ok
  rw [←price_eq] at adm opt
  dsimp only
  rw [InitialPoolBits.frame_from_rows c even a ok ps read feas adm opt]
  exact (FastFrameBits.measured_start _ _).1.entries

/-- All actual edge-coordinate sums on the general solver's doubled
capacities. Their exponent depends only on the physical graph. -/
theorem general_ray (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let cert := RoundedOriginalSolver.certificate hn hm d
    let even : InnerEuler G d := by dsimp only [d]; rw [StrongSparseSpectrum.doubledTable_eq]; exact innerEuler_doubleCapacity c
    let a := initial G cert.val
    let ok := check_initial G d cert.val cert.property
    let S := (SparseCapacityReduction.prepareCone d even a ok).setup.value
    let H := G.nE*(1+Nat.clog 2 G.nE)
    let M := matrixBits G.nE (FastFrameBits.basisBits G) H
    ∀ {f b P},Visit S f b P → ∀ (large : 1<f.d) (r : Fin G.nE) (I : Finset (Fin G.nE)),
      let s := ShortCone.step f large P b
      (∀ j, |f.A r j*(s.W j:ℤ)| ≤ 2^(M+H)) ∧
      |∑ j ∈ I,f.A r j*(s.W j:ℤ)| ≤ 2^(M+H+G.nE) ∧
      0<f.d ∧ f.d≤2^H ∧ |s.a r|≤2^M := by
  dsimp only
  intro f b P visit large r I
  exact ray_registers _ _ _ (prepared_matrix _ _ _ _) (CapacityReduction.frameReport_modulus _ _ _ _) visit large r I

/-- An entry retained in the short pool is converted into new coordinates.
The two products, their difference, the exact quotient and both signed
remainder computations have graph-only size at every visited step. -/
theorem residue_registers (S : Start G c l p) (H : ℕ) (height : S.f.d≤2^H)
    {f b P} (visit : Visit S f b P) (large : 1<f.d) (e : ShortPool.Entry f) (j : Fin p) :
    let s := ShortCone.step f large P b
    let d := f.d
    let w := s.W
    let i := s.i
    let exactness := ShortResidues.divisible_of_lift f s.a w i s.live e.digits e.lift s.dir e.rep
    let x := (w i:ℤ)*e.digits j
    let y := (w j:ℤ)*e.digits i
    let q := ShortResidues.coordinate d i w e.digits exactness j
    0≤x ∧ x≤2^(H+H) ∧ 0≤y ∧ y≤2^(H+H) ∧ |x-y|≤2^(H+H) ∧
      |q|≤2^H ∧ FastFrameBits.SignedTrace q (w i:ℤ) H ∧
      FastFrameBits.SignedTrace (removedNumer d i w j) (w i:ℤ) H := by
  let s := ShortCone.step f large P b
  have modCap := (modulus_le S visit).trans height
  have dcap : (f.d:ℤ) ≤ 2^H := by exact_mod_cast modCap
  have wb (j) : (s.W j:ℤ)≤2^H := by exact_mod_cast (s.bounded j).trans modCap
  have prod (i j) : 0≤(s.W i:ℤ)*e.digits j ∧ (s.W i:ℤ)*e.digits j ≤ 2^(H+H) := by
    refine ⟨mul_nonneg (Int.natCast_nonneg _) (e.short j).1,?_⟩
    rw [pow_add]; exact mul_le_mul (wb i) ((e.short j).2.le.trans dcap) (e.short j).1 (by positivity)
  have hx := prod s.i j
  have hy := prod j s.i
  have ex := ShortResidues.divisible_of_lift f s.a s.W s.i s.live e.digits e.lift s.dir e.rep
  let q := ShortResidues.coordinate f.d s.i s.W e.digits ex j
  have qB : |q|≤2^H := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast (short_coord _ f.positive _ _ _ ex e.short s.bounded j).trans modCap
  have wB : |(s.W s.i:ℤ)| ≤ 2^H := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact wb _
  have rm : |removedNumer f.d s.i s.W j|≤2^H := by
    unfold removedNumer
    split <;> simp only [abs_neg,abs_of_nonneg (Int.natCast_nonneg _)] <;> first | exact dcap | exact wb _
  have diff : |(s.W s.i:ℤ)*e.digits j-(s.W j:ℤ)*e.digits s.i|≤2^(H+H) := abs_le.mpr (by omega)
  exact ⟨hx.1,hx.2,hy.1,hy.2,diff,qB,FastFrameBits.signed_trace _ _ qB wB,
    FastFrameBits.signed_trace _ _ rm wB⟩

private theorem order_le (d : ℕ) (R : Fin p → ℤ) : (ShortPivotOrders.columnOrder d R).1≤d := by
  let as := List.ofFn fun j => (R j).toNat
  exact ((order_eq d as).2.1).trans_le (Nat.div_le_self _ _)

/-- The two order computations in the short-pool exchange precede one
natural-number division. This bounds its inputs, quotient and remainder. -/
theorem order_registers (S : Start G c l p) (H : ℕ) (height : S.f.d≤2^H)
    {f b P} (visit : Visit S f b P) (large : 1<f.d) (entry : ShortPool.Entry f) :
    let s := ShortCone.step f large P b
    let dropped := ShortResidues.removed f.d s.i s.W
    let old := (ShortPivotOrders.columnOrder f.d entry.digits).1
    let first := (ShortPivotOrders.columnOrder (s.W s.i) (fun j => dropped[j].value)).1
    let a := old*s.W s.i
    let b := f.d*first
    let result := natural a b
    old≤2^H ∧ first≤2^H ∧ a≤2^(H+H) ∧ b≤2^(H+H) ∧
      result.quot≤2^(H+H) ∧ result.rem≤2^(H+H) := by
  let s := ShortCone.step f large P b
  let dropped := ShortResidues.removed f.d s.i s.W
  let R := fun j : Fin p => dropped[j].value
  have d := (modulus_le S visit).trans height
  have w := (s.bounded s.i).trans d
  have old := (order_le f.d entry.digits).trans d
  have first := (order_le (s.W s.i) R).trans w
  let a := (ShortPivotOrders.columnOrder f.d entry.digits).1*s.W s.i
  let b' := f.d*(ShortPivotOrders.columnOrder (s.W s.i) R).1
  have num : a≤2^(H+H) := by rw [pow_add]; exact Nat.mul_le_mul old w
  have den : b'≤2^(H+H) := by rw [pow_add]; exact Nat.mul_le_mul d first
  have result := natural_spec a b'
  exact ⟨old,first,num,den,result.1 ▸ (Nat.div_le_self ..).trans num,
    result.2 ▸ (Nat.mod_le ..).trans num⟩

/-- The rational operation sites in the short-cone loop. The return value
used by the lift is taken from the same recursive branch as the update. -/
structure RationalRegisters (S : Start G c l p) (B H : ℕ) : Prop where
  targets : ∀ {f b P}, Visit S f b P → ∀ (large : 1<f.d) (j : Fin p),
    let s := ShortCone.step f large P b
    let t := b s.i/(s.W s.i:ℚ)
    Fits (B+H+H) (b j/(s.W j:ℚ)) ∧ Fits (H+(B+H+H)) ((s.W j:ℚ)*t) ∧
      Fits (H+(B+H+H)) ((f.d:ℚ)*t) ∧ Fits (B+H) (nextCoords b s.W s.i f.d j)
  comparisons : ∀ {f b P}, Visit S f b P → ∀ (large : 1<f.d) (xs : List (Fin p)) (i : Fin p) (u : ℚ),
    let s := ShortCone.step f large P b
    (best b s.W xs).candidate=some (i,u) → Fits (B+H+H) u
  returns : ∀ {f b P}, Visit S f b P → ∀ (large : 1<f.d) (i j : Fin p),
    let s := ShortCone.step f large P b
    let next := fun j : Fin p => (Vector.ofFn (nextCoords b s.W s.i f.d))[j]
    ∀ nn : ∀ j,0≤next j,
      let child := descend s.frame next nn s.pool
      let R := 4*p*H+H
      let t := child.rayCoords i s.i/(f.d:ℚ)
      Fits R (child.rayCoords i j) ∧ Fits (R+H) t ∧ Fits (H+(R+H)) ((s.W j:ℚ)*t) ∧
        Fits (R+(H+(R+H))+1) (liftCoords (child.rayCoords i) s.W s.i f.d j)

theorem prepared_rationals (c : Fin G.nE → ℕ) (even : InnerEuler G c) (a : CapacityReduction.Fractional G)
    (ok : a.check c=true) (B : ℕ) (cap : ∀ e,c e≤2^B) :
    RationalRegisters (SparseCapacityReduction.prepareCone c even a ok).setup.value B
      (G.nE*(1+Nat.clog 2 G.nE)) := by
  have h := CapacityReduction.frameReport_modulus c even a ok
  exact ⟨fun visit => pivot_target_arithmetic _ visit cap h,fun visit => candidate_register _ cap h visit,
    fun visit => return_registers _ h visit⟩

/-- On the general graph the reachable rational price, comparisons, target
updates and return multiplications are bounded with the original graph
dimensions and the binary length of its largest input capacity. -/
theorem general_rationals (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let cert := RoundedOriginalSolver.certificate hn hm d
    let even : InnerEuler G d := by dsimp only [d]; rw [StrongSparseSpectrum.doubledTable_eq]; exact innerEuler_doubleCapacity c
    let a := initial G cert.val
    let ok := check_initial G d cert.val cert.property
    let S := (SparseCapacityReduction.prepareCone d even a ok).setup.value
    (∀ e, Fits 2 ((a.lengths e:ℚ)/a.dualDen)) ∧
      RationalRegisters S ((Finset.univ.sup c).size+1) (G.nE*(1+Nat.clog 2 G.nE)) := by
  dsimp only
  refine ⟨fun e => (physical_price hn hm _ e).2.2.1,prepared_rationals _ _ _ _ _ ?_⟩
  intro e
  rw [StrongSparseSpectrum.doubledTable_eq,pow_succ,Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left _ ((Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le)

end Multiflow.DoubleClique.ConeExchangeBits
