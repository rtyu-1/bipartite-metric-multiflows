import Multiflow.Complexity.Registers.DoubleCliqueCapacityDecompositionBits

/-! The short-cone pivot searches for a multiplier by comparing estimated counts
on two dyadic intervals. Each estimate is a sum of Euclidean floor sums.
The rational arithmetic in one reciprocal step uses only two quotients and
the carried height. Returning from a step adds its constant once to the child
estimate. Thus the bound grows linearly with the depth of the floor sum and
the number of residue coordinates. -/

namespace Multiflow.DoubleClique.FastFloorBits
open Multiflow.Algorithm.ArithmeticDivision
open Multiflow.AlgorithmArithmeticCG (Work Fits)
open FastFloor Finset
open private cast_fits modulus_le from Multiflow.Complexity.Registers.DoubleCliqueCapacityDecompositionBits
open private smooth from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionFloorApprox
open private direct direct_value from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastFloorRun
open private startRun initial initial_spec from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastFloorBlock
open private total estimate depth_at depth from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastMultiplier
open private ladder from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDyadicBlocks

/-- Left-to-right rational operations shared by the reciprocal-step constant
and the affine cutoff. The final division occurs only for the cutoff. -/
def affineTerms (A B Q M : ℕ) : List ℚ :=
  let u := (A:ℚ)*Q
  let v := u*(Q-1:ℕ)
  let w := v/2
  let t := (B:ℚ)*Q
  [A,B,Q,(Q-1:ℕ),2,M,u,v,w,t,w+t,(w+t)/M]

def affineBits (H : ℕ) := 6*H+2

theorem affine_bits {A B Q M H : ℕ} (a : A≤2^H) (b : B≤2^H) (q : Q≤2^H)
    (m : M≤2^H) {x : ℚ} (mem : x ∈ affineTerms A B Q M) : Fits (affineBits H) x := by
  have aq := Fits.product (cast_fits a) (cast_fits q)
  have hsub := cast_fits ((Nat.sub_le Q 1).trans q)
  have triple := Fits.product aq hsub
  have two : Fits 1 (2:ℚ) := by norm_num [Fits]
  have half := Fits.quotient triple two
  have tail := Fits.product (cast_fits b) (cast_fits q)
  have add := Fits.addends half tail
  have result := Fits.quotient add (cast_fits m)
  simp only [affineTerms,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fits.widen (cast_fits a) (by unfold affineBits; omega)
  · exact Fits.widen (cast_fits b) (by unfold affineBits; omega)
  · exact Fits.widen (cast_fits q) (by unfold affineBits; omega)
  · exact Fits.widen hsub (by unfold affineBits; omega)
  · exact Fits.widen two (by unfold affineBits; omega)
  · exact Fits.widen (cast_fits m) (by unfold affineBits; omega)
  · exact Fits.widen aq (by unfold affineBits; omega)
  · exact Fits.widen triple (by unfold affineBits; omega)
  · exact Fits.widen half (by unfold affineBits; omega)
  · exact Fits.widen tail (by unfold affineBits; omega)
  · exact Fits.widen add (by unfold affineBits; omega)
  · exact Fits.widen result (by unfold affineBits; omega)

private theorem quotient_le (x a : ℕ) (ha : 0<a) : (positive x a ha).quot ≤ x := by
  have eq : (positive x a ha).quot = x/a := by
    simpa [natural,ha] using (natural_spec x a).1
  rw [eq]
  exact Nat.div_le_self _ _

/-- Includes the multiply, second multiply, division by two, other product,
and addition performed inside the actual `State.advance`. -/
theorem advance_bits (s : State) (live : 0<s.q) {H : ℕ}
    (height : s.n≤2^H) (modulus : s.M≤2^H) :
    let v := positive s.M s.a (s.apos live)
    let w := positive s.r s.a (s.apos live)
    (∀x ∈ affineTerms v.quot w.quot s.q s.a, Fits (affineBits H) x) ∧
      Fits (affineBits H) (s.advance live).constant := by
  let v := positive s.M s.a (s.apos live)
  let w := positive s.r s.a (s.apos live)
  have all : ∀x ∈ affineTerms v.quot w.quot s.q s.a, Fits (affineBits H) x :=
    fun _ hx => affine_bits ((quotient_le ..).trans modulus)
      ((quotient_le ..).trans (s.residue.le.trans modulus))
      (s.smaller.trans height) (s.slope.le.trans modulus) hx
  exact ⟨all,all _ (by simp [State.advance,affineTerms,v,w])⟩

theorem cutoff_bits (s : State) {H : ℕ} (height : s.n≤2^H) (modulus : s.M≤2^H) :
    (∀x ∈ affineTerms s.M s.r s.q s.a, Fits (affineBits H) x) ∧
      Fits (affineBits H) (smooth s.q s.a s.M s.r) := by
  have all : ∀x ∈ affineTerms s.M s.r s.q s.a, Fits (affineBits H) x :=
    fun _ hx => affine_bits modulus (s.residue.le.trans modulus)
      (s.smaller.trans height) (s.slope.le.trans modulus) hx
  exact ⟨all,all _ (by simp [smooth,affineTerms])⟩

private theorem direct_bits (s : State) {H : ℕ} (size : s.n≤2^H) :
    Fits (affineBits H) (direct s).value := by
  have row (i : ℕ) (hi : i∈range s.n) : (s.a*i+s.b)/s.M ≤ i := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul s.mpos,Nat.succ_mul,Nat.mul_comm i]
    have := Nat.mul_le_mul_right i s.slope.le
    have := s.intercept
    omega
  have sum := sum_le_sum (s:=range s.n) (fun i hi =>
    (row i hi).trans (mem_range.mp hi).le)
  have bd : floorTotal s.n s.M s.a s.b ≤ 2^(H+H) := by
    rw [floorTotal]
    simpa only [sum_const,card_range,nsmul_eq_mul,pow_add] using
      sum.trans (show (∑ _i ∈ range s.n, s.n) ≤ 2^H*2^H by
        simpa only [sum_const,card_range,nsmul_eq_mul] using Nat.mul_le_mul size size)
  rw [direct_value]
  exact Fits.widen (cast_fits bd) (by unfold affineBits; omega)

/-- Each return adds one bounded constant. The child's denominator is charged
once, even if its already-computed estimate has a nontrivial denominator. -/
theorem run_depth_bits (N E : ℕ) (s : State) (start : s.n≤N) {H : ℕ}
    (height : N≤2^H) (modulus : s.M≤2^H) :
    let z := run N E s start
    Fits ((affineBits H+1)*(z.depth+1)) z.value := by
  induction s, start using (run.induct N E) with
  | case1 s st small =>
    rw [run, dif_pos small]
    exact Fits.widen (direct_bits s (st.trans height)) (by simp)
  | case2 s st big empty _ =>
    rw [run,dif_neg big,dif_pos empty]
    apply Fits.widen (show Fits 0 (0:ℚ) by norm_num [Fits])
    exact Nat.zero_le _
  | case3 s st big ne cut =>
    rw [run,dif_neg big,dif_neg ne,dif_pos cut]
    exact Fits.widen (cutoff_bits s (st.trans height) modulus).2 (by simp)
  | case4 s st big ne far one k _ _ _ _ =>
    rw [run,dif_neg big,dif_neg ne,dif_neg far,dif_pos one]
    apply Fits.widen (cast_fits ((quotient_le ..).trans (s.residue.le.trans modulus)))
    simp [affineBits]
    omega
  | case5 s st big ne far one live mv nn _ _ ih _ =>
    have child := ih (mv.short.1.le.trans (s.slope.le.trans modulus))
    have current := (advance_bits s live (st.trans height) modulus).2
    rw [run,dif_neg big,dif_neg ne,dif_neg far,dif_neg one]
    apply Fits.widen (Fits.addends current child)
    change affineBits H + (affineBits H+1)*((run N E mv.child nn).depth+1)+1 ≤
      (affineBits H+1)*((run N E mv.child nn).depth+1+1)
    nlinarith only

/-- A uniform bound for all depths and all precisions up to `E`. -/
def runBits (H E : ℕ) := (affineBits H+1)*(2*(3*E)+1)

theorem run_bits (N E : ℕ) (s : State) (start : s.n≤N) {H T : ℕ}
    (height : N≤2^H) (modulus : s.M≤2^H) (precision : E≤T) :
    Fits (runBits H T) (run N E s start).value := by
  have k : Nat.clog 2 (3*E) ≤ 3*T :=
    (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
      ((Nat.mul_le_mul_left 3 precision).trans Nat.lt_two_pow_self.le)
  apply Fits.widen (run_depth_bits N E s start height modulus)
  apply Nat.mul_le_mul_left
  have bound := (run N E s start).trace.length_bound start
  omega

/-- The interval length and modulus can only shrink as the solver recurses. -/
inductive StateVisit (s : State) : State → Prop
  | initial : StateVisit s s
  | child {t : State} (old : StateVisit s t) (live : 0<t.q) :
      StateVisit s (t.advance live).child

theorem visit_size {s t : State} (v : StateVisit s t) : t.n≤s.n ∧ t.M≤s.M := by
  induction v with
  | initial => exact ⟨le_rfl,le_rfl⟩
  | @child t old live ih =>
    have eq := (t.advance live).short
    exact ⟨eq.2.1.le.trans (t.smaller.trans ih.1),eq.1.le.trans (t.slope.le.trans ih.2)⟩

/-- Bounds every rational subexpression at a reachable reciprocity state,
including the temporary affine-cutoff terms and every recursive return. -/
theorem inside_start (q a n b Q R E : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (prod : a*n=q*Q+R) {H T : ℕ} (len : n≤2^H) (modulus : q≤2^H)
    (precision : E≤T) {s : State} (visit : StateVisit (initial q a n b Q R slope start rem prod) s) :
    ∃ hs : s.n≤n,
      Fits (runBits H T) (run n E s hs).value ∧
      (∀x ∈ affineTerms s.M s.r s.q s.a, Fits (affineBits H) x) ∧
      ∀live : 0<s.q,
        let v := positive s.M s.a (s.apos live)
        let w := positive s.r s.a (s.apos live)
        (∀x ∈ affineTerms v.quot w.quot s.q s.a, Fits (affineBits H) x) ∧
          Fits (affineBits H) (s.advance live).constant := by
  have eq := initial_spec q a n b Q R slope start rem prod
  have limits := visit_size visit
  have hs := limits.1.trans eq.1.le
  have md := limits.2.trans (eq.2.1.le.trans modulus)
  exact ⟨hs,run_bits n E s hs len md precision,
    (cutoff_bits s (hs.trans len) md).1,fun h => advance_bits s h (hs.trans len) md⟩

private theorem start_bits (q a n b Q R E : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (prod : a*n=q*Q+R) {H T : ℕ} (len : n≤2^H) (modulus : q≤2^H)
    (precision : E≤T) : Fits (runBits H T) (startRun q a n b Q R slope start rem prod E).value := by
  have eq := initial_spec q a n b Q R slope start rem prod
  exact run_bits _ _ _ eq.1.le len (eq.2.1.le.trans modulus) precision

def blockBits (H E : ℕ) := H+runBits H E+1+runBits H E+1

/-- These are the actual high/low return values and the carried addition
before the final subtraction in the second branch of `blockBad`. -/
def blockTerms (q a n b Q R h E : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (prod : a*n=q*Q+R) : List ℚ :=
  let low := (startRun q a n b Q R slope start rem prod E).value
  let shift := b+(q-h)
  if short : shift<q then
    let high := (startRun q a n shift Q R slope short rem prod E).value
    [low,high,high-low]
  else
    let high := (startRun q a n (shift-q) Q R slope (by dsimp [shift] at *; omega) rem prod E).value
    [low,high,n,(n:ℚ)+high,(n:ℚ)+high-low]

theorem block_bits (q a n b Q R h E : ℕ) (slope : a<q) (start : b<q) (rem : R<q)
    (prod : a*n=q*Q+R) (th : h≤q) {H T : ℕ} (len : n≤2^H) (modulus : q≤2^H)
    (precision : E≤T) :
    Fits (blockBits H T) (blockBad q a n b Q R h E slope start rem prod th).value ∧
      ∀x ∈ blockTerms q a n b Q R h E slope start rem prod, Fits (blockBits H T) x := by
  have low := start_bits q a n b Q R E slope start rem prod len modulus precision
  have hi (c : ℕ) (hc : c<q) := start_bits q a n c Q R E slope hc rem prod len modulus precision
  unfold blockBad blockTerms
  dsimp only
  split
  · rename_i short
    have high := hi _ short
    have diff := Fits.addends high (Fits.opposite low)
    simp only [←sub_eq_add_neg] at diff
    have good := Fits.widen diff (b:=blockBits H T) (by unfold blockBits; omega)
    refine ⟨good,?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact Fits.widen low (by unfold blockBits; omega)
    · exact Fits.widen high (by unfold blockBits; omega)
    · exact good
  · rename_i long
    have high := hi (b+(q-h)-q) (by omega)
    have carry := Fits.addends (cast_fits len) high
    have diff := Fits.addends carry (Fits.opposite low)
    simp only [←sub_eq_add_neg] at diff
    refine ⟨diff,?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact Fits.widen low (by unfold blockBits; omega)
    · exact Fits.widen high (by unfold blockBits; omega)
    · exact Fits.widen (cast_fits len) (by unfold blockBits; omega)
    · exact Fits.widen carry (by unfold blockBits; omega)
    · exact diff

open DyadicCache
private def row {p q : ℕ} {a : Fin p → ℕ} (small : ∀i,a i<q)
    (h E : ℕ) (th : h≤q) (b : Block a q) {lo : ℕ} (o : Origin a q lo) (i : Fin p) : Work ℚ :=
  let P := b.products.data[i]
  let z := blockBad q (a i) b.len o.data[i] P.1 P.2 h E
    (small i) (o.small i) (b.products.small i) (b.products.equation i) th
  ⟨z.value,z.work⟩

private theorem total_value {p : ℕ} (f : Fin p → Work ℚ) (xs : List (Fin p)) :
    (total f xs).value = (xs.map fun i => (f i).value).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [total,List.map_cons,List.sum_cons,ih]

def totalBits (p H : ℕ) := (blockBits H (FastMultiplier.precision p H)+1)*p

/-- Every partial sum formed by the actual recursive `total`. The complete
sum supplies each operand of the dyadic left/right comparison. -/
theorem estimate_bits {p q : ℕ} {a : Fin p → ℕ} (small : ∀i,a i<q)
    (h E : ℕ) (th : h≤q) (b : Block a q) (lo : ℕ) (o : Origin a q lo)
    {H : ℕ} (len : b.len≤2^H) (modulus : q≤2^H) (prec : E≤FastMultiplier.precision p H) :
    Fits (totalBits p H) (estimate small h E th b lo o).value ∧
      ∀ xs : List (Fin p), xs.Sublist (List.finRange p) →
        Fits (totalBits p H) (total (row small h E th b o) xs).value := by
  have sum (xs : List (Fin p)) (sub : xs.Sublist (List.finRange p)) :
      Fits (totalBits p H) (total (row small h E th b o) xs).value := by
    rw [total_value]
    apply Fits.widen (Fits.listSum xs _ (blockBits H (FastMultiplier.precision p H)) ?_) ?_
    · intro i _
      exact (block_bits q (a i) b.len o.data[i] b.products.data[i].1 b.products.data[i].2
        h E (small i) _ _ _ th len modulus prec).1
    · apply Nat.mul_le_mul_left
      simpa using sub.length_le
  exact ⟨sum _ (List.Sublist.refl _),sum⟩

/-- All rational observations in the cached estimate of one dyadic block.
The offset is allowed to be any legal start residue, so the two shifted calls
of each coordinate are both covered. A state transition in this definition
is the same `advance` applied by the executable. -/
inductive AtBlock {p q : ℕ} {a : Fin p → ℕ} (small : ∀i,a i<q) (h E : ℕ) (th : h≤q)
    (b : Block a q) {lo : ℕ} (o : Origin a q lo) : ℚ → Prop
  | comparison : AtBlock small h E th b o (estimate small h E th b lo o).value
  | subtotal (xs : List (Fin p)) (sub : xs.Sublist (List.finRange p)) :
      AtBlock small h E th b o (total (row small h E th b o) xs).value
  | difference (i : Fin p) {x : ℚ} (observed : x ∈ blockTerms q (a i) b.len o.data[i]
      b.products.data[i].1 b.products.data[i].2 h E (small i) (o.small i)
      (b.products.small i) (b.products.equation i)) : AtBlock small h E th b o x
  | euclidean (i : Fin p) (offset : ℕ) (short : offset<q) (s : State)
      (v : StateVisit (initial q (a i) b.len offset b.products.data[i].1 b.products.data[i].2
        (small i) short (b.products.small i) (b.products.equation i)) s)
      {x : ℚ} (observed :
        (∃hs : s.n≤b.len, x=(run b.len E s hs).value) ∨
        x ∈ affineTerms s.M s.r s.q s.a ∨
        ∃live : 0<s.q, x ∈ affineTerms (positive s.M s.a (s.apos live)).quot
          (positive s.r s.a (s.apos live)).quot s.q s.a) : AtBlock small h E th b o x

/-- The extra summand covers individual coordinates and empty partial sums.
All factors in this bound are explicit polynomials in `p` and `H`. -/
def width (p H : ℕ) := (blockBits H (FastMultiplier.precision p H)+1)*(p+1)

theorem block_observations {p q : ℕ} {a : Fin p → ℕ} (small : ∀i,a i<q)
    (h E : ℕ) (th : h≤q) (b : Block a q) (lo : ℕ) (o : Origin a q lo) {H : ℕ}
    (len : b.len≤2^H) (modulus : q≤2^H) (prec : E≤FastMultiplier.precision p H)
    {x : ℚ} (observed : AtBlock small h E th b o x) : Fits (width p H) x := by
  let T := FastMultiplier.precision p H
  have w0 : totalBits p H ≤ width p H := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have w1 : blockBits H T ≤ width p H := (Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos p))
  have w2 : runBits H T ≤ width p H := le_trans (by unfold blockBits; omega) w1
  have w3 : affineBits H ≤ width p H := le_trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) w2
  cases observed with
  | comparison => exact Fits.widen (estimate_bits small h E th b lo o len modulus prec).1 w0
  | subtotal xs sub => exact Fits.widen ((estimate_bits small h E th b lo o len modulus prec).2 xs sub) w0
  | difference i mem => exact Fits.widen ((block_bits q (a i) b.len _ _ _ h E
      (small i) _ _ _ th len modulus prec).2 _ mem) w1
  | euclidean i off short s v obs =>
    obtain ⟨hs,val,cut,step⟩ := inside_start q (a i) b.len off _ _ E
      (small i) short _ _ len modulus prec v
    rcases obs with ⟨_,rfl⟩ | mem | ⟨live,mem⟩
    · exact Fits.widen val w2
    · exact Fits.widen (cut _ mem) w3
    · exact Fits.widen ((step live).1 _ mem) w3

private theorem ladder_size {p q : ℕ} (a : Fin p → ℕ) (small : ∀i,a i<q) (k : ℕ) :
    (ladder a small k).1.len=2^k ∧
      ∀b ∈ (ladder a small k).2, b.len≤2^k := by
  induction k with
  | zero => exact ⟨rfl,by simp [ladder]⟩
  | succ k ih =>
    simp only [ladder,List.mem_cons,pow_succ]
    refine ⟨by rw [ih.1]; omega,?_⟩
    intro b mem
    rcases mem with rfl|h
    · rw [ih.1]; omega
    · have := ih.2 b h
      omega

/-- Connect the block and its precision to the actual doubling initializer,
the cached slope table, and the threshold division used by `FastMultiplier.run`.
Any start origin is admissible, including both children compared by `descend`. -/
def AtMultiplier {p : ℕ} (q : ℕ) (a : Fin p → ℕ) (small : ∀i,a i<q) (x : ℚ) : Prop :=
  let k := (depth (q-1) 1 (by decide)).value
  let h := q-(natural (q-1) (4*p)).quot
  ∃ b ∈ (ladder a small k).2, ∃ (lo : ℕ) (o : Origin a q lo),
    AtBlock small h (FastMultiplier.precision p k) (Nat.sub_le ..) b o x

/-- Both actual operands of the bisection comparison are observations, whichever
of the two recursive calls is subsequently taken. -/
theorem comparison_observed {p q : ℕ} (a : Fin p → ℕ) (small : ∀i,a i<q) :
    let k := (depth (q-1) 1 (by decide)).value
    let h := q-(natural (q-1) (4*p)).quot
    let est := estimate small h (FastMultiplier.precision p k) (Nat.sub_le ..)
    ∀ b ∈ (ladder a small k).2, ∀ (lo : ℕ) (o : Origin a q lo),
      AtMultiplier q a small (est b lo o).value ∧
      AtMultiplier q a small (est b (lo+b.len) (shift o b.products)).value := by
  intro k h est b used lo o
  exact ⟨⟨b,used,lo,o,.comparison⟩,⟨b,used,lo+b.len,shift o b.products,.comparison⟩⟩

theorem multiplier_bits {p q : ℕ} (a : Fin p → ℕ) (small : ∀i,a i<q) (hq : 2≤q)
    {H : ℕ} (modulus : q≤2^H) {x : ℚ} (occurs : AtMultiplier q a small x) : Fits (width p H) x := by
  let k := (depth (q-1) 1 (by decide)).value
  have sd := depth_at q hq
  have power : 2^k ≤ q-1 := by simpa only [k,sd.2.2.1] using sd.1
  have kk : k ≤ H := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (power.trans ((Nat.sub_le q 1).trans modulus))
  obtain ⟨b,mem,lo,o,obs⟩ := occurs
  apply block_observations _ _ _ _ b lo o _ modulus _ obs
  · exact ((ladder_size a small k).2 b mem).trans (power.trans ((Nat.sub_le q 1).trans modulus))
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right kk 1)

open Multiflow.Algorithm.ArithmeticCone
open CapacityRays CapacityDecompositionBits
open private slopeTable slope_get from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastRawDirection
open private entries entries_ofFn from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastMultiplier

/-- Exactly the residue column selected at a visited cone pivot, divided by its
common gcd and stored in the vector read by the multiplier. -/
def AtPivot {p : ℕ} (f : Frame p) (P : ShortPool.Pool f) (large : 1<f.d) (x : ℚ) : Prop :=
  let e := (P.select large).first
  let as := List.ofFn fun j => (e.digits j).toNat
  let order := reduceOrder f.d as
  let a := entries (Vector.ofFn (slopeTable order.slopes))
  ∃small : ∀i,a i<order.modulus, AtMultiplier order.modulus a small x

private theorem at_pivot_bits {p : ℕ} (f : Frame p) (P : ShortPool.Pool f)
    (large : 1<f.d) {H : ℕ} (bound : f.d≤2^H) {x : ℚ} (occurs : AtPivot f P large x) :
    Fits (width p H) x := by
  let ready := P.select large
  let e := ready.first
  let as := List.ofFn fun j => (e.digits j).toNat
  let order := reduceOrder f.d as
  have small : ∀v∈as,v<f.d := by
    intro u mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    have := e.short j
    omega
  have live : ∃u∈as,u≠0 := by
    obtain ⟨j,hj⟩ := ready.live
    refine ⟨(e.digits j).toNat,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
    change 0<e.digits j at hj
    omega
  have spec := reduceOrder_spec f.positive as small live
  have mod : order.modulus≤f.d := (Nat.le_mul_of_pos_left _ spec.1).trans_eq spec.2.1
  have size : order.slopes.length=p := by
    simpa only [order,as,List.length_map,List.length_ofFn] using congrArg List.length spec.2.2.1
  obtain ⟨inner,obs⟩ := occurs
  have res := multiplier_bits _ inner spec.2.2.2.1 (mod.trans bound) obs
  change Fits (width order.slopes.length H) x at res
  rw [size] at res
  exact res

/-- Graph-only bit bound for every rational in the fast multiplier used by
every pivot of the checked original-capacity decomposition. -/
theorem prepared_multiplier_bits {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (a : CapacityReduction.Fractional G) (ok : a.check c=true)
    {f b P} (v : Visit (SparseCapacityReduction.prepareCone c even a ok).setup.value f b P)
    (large : 1<f.d) {x : ℚ} (occurs : AtPivot f P large x) :
    Fits (width G.nE (G.nE*(1+Nat.clog 2 G.nE))) x :=
  at_pivot_bits f P large ((modulus_le _ v).trans (CapacityReduction.frameReport_modulus c even a ok)) occurs

/-- Bit length in Lean's binary encoding, including the endpoint `2^width`. -/
theorem prepared_multiplier_size {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (a : CapacityReduction.Fractional G) (ok : a.check c=true)
    {f b P} (v : Visit (SparseCapacityReduction.prepareCone c even a ok).setup.value f b P)
    (large : 1<f.d) {x : ℚ} (occurs : AtPivot f P large x) :
    let W := width G.nE (G.nE*(1+Nat.clog 2 G.nE))
    x.num.natAbs.size ≤ W+1 ∧ x.den.size ≤ W+1 := by
  let W := width G.nE (G.nE*(1+Nat.clog 2 G.nE))
  have hit := prepared_multiplier_bits c even a ok v large occurs
  have mag : x.num.natAbs ≤ 2^W := by
    exact_mod_cast (Int.natCast_natAbs x.num).le.trans hit.1
  have lt : 2^W < 2^(W+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact ⟨Nat.size_le.mpr (mag.trans_lt lt),Nat.size_le.mpr (hit.2.trans_lt lt)⟩

/-- The integer cross products in the comparison of the two half-intervals
also have a graph-only size bound. -/
theorem prepared_comparison_products {n m : ℕ} {G : Network n m} (c : Fin G.nE → ℕ)
    (even : InnerEuler G c) (a : CapacityReduction.Fractional G) (ok : a.check c=true)
    {f b P} (v : Visit (SparseCapacityReduction.prepareCone c even a ok).setup.value f b P)
    (large : 1<f.d) {x y : ℚ} (left : AtPivot f P large x) (right : AtPivot f P large y) :
    let W := width G.nE (G.nE*(1+Nat.clog 2 G.nE))
    |x.num*(y.den:ℤ)| ≤ (2:ℤ)^(W+W) ∧ |y.num*(x.den:ℤ)| ≤ (2:ℤ)^(W+W) := by
  let W := width G.nE (G.nE*(1+Nat.clog 2 G.nE))
  have cross (u t : ℚ) (hu : Fits W u) (ht : Fits W t) :
      |u.num*(t.den:ℤ)| ≤ (2:ℤ)^(W+W) := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),pow_add]
    exact mul_le_mul hu.1 (by exact_mod_cast ht.2) (Int.natCast_nonneg _) (by positivity)
  have hx := prepared_multiplier_bits c even a ok v large left
  have hy := prepared_multiplier_bits c even a ok v large right
  exact ⟨cross _ _ hx hy,cross _ _ hy hx⟩

end Multiflow.DoubleClique.FastFloorBits
