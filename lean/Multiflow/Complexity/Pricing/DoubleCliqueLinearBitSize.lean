import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGRational
import Multiflow.Optimization.Pricing.DoubleCliqueSparseGap

/-! Encoding sizes for the exact sparse Hessian solve used by the double-clique
pricing loop.  The bound takes the bit size of the current rational Hessian
and right-hand side as input and applies throughout this call to CG. -/

namespace Multiflow.AlgorithmArithmeticCG.Fits

theorem widen {a b : ℕ} {z : ℚ} (h : Fits a z) (ab : a ≤ b) : Fits b z :=
  ⟨h.1.trans (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) ab),
    h.2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ab)⟩

private theorem of_rep {n d : ℤ} {z : ℚ} {k : ℕ} (hd : d ≠ 0)
    (eq : z = (n:ℚ) / d) (hb : |n| ≤ 2^k) (hc : |d| ≤ 2^k) : Fits k z := by
  have rep : z = Rat.divInt n d := by simpa only [Rat.divInt_eq_div] using eq
  obtain ⟨c, hn, hd'⟩ := Rat.num_den_mk hd rep
  have nz : c ≠ 0 := by rintro rfl; simp at hd'; contradiction
  have cp : 1 ≤ |c| := by have := abs_pos.mpr nz; omega
  have le (m : ℤ) : |m| ≤ |c*m| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right cp (abs_nonneg m)
  refine ⟨(le _).trans (hn ▸ hb), ?_⟩
  have bh := (le (z.den:ℤ)).trans (hd' ▸ hc)
  exact_mod_cast (by simpa using bh : (z.den:ℤ) ≤ 2^k)

private theorem denBound {k : ℕ} {q : ℚ} (h : Fits k q) : |(q.den:ℤ)| ≤ 2^k := by
  simpa using (show (q.den:ℤ) ≤ (2:ℤ)^k by exact_mod_cast h.2)

theorem product {k l : ℕ} {x y : ℚ} (hx : Fits k x) (hy : Fits l y) : Fits (k+l) (x*y) := by
  have nz : (x.den:ℤ)*(y.den:ℤ) ≠ 0 := by positivity
  apply of_rep (n := x.num*y.num) nz
  · push_cast
    rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]
  · rw [abs_mul, pow_add]
    exact mul_le_mul hx.1 hy.1 (abs_nonneg _) (by positivity)
  · rw [abs_mul, pow_add]
    exact mul_le_mul (denBound hx) (denBound hy) (abs_nonneg _) (by positivity)

theorem addends {k l : ℕ} {x y : ℚ} (hx : Fits k x) (hy : Fits l y) : Fits (k+l+1) (x+y) := by
  have nz : (x.den:ℤ)*(y.den:ℤ) ≠ 0 := by positivity
  apply of_rep (n := x.num*(y.den:ℤ)+(x.den:ℤ)*y.num) nz
  · push_cast
    conv_lhs => rw [← x.num_div_den, ← y.num_div_den]
    field_simp
    ring
  · calc
      _ ≤ |x.num*(y.den:ℤ)|+|(x.den:ℤ)*y.num| := abs_add_le _ _
      _ ≤ 2^k*2^l + 2^k*2^l := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul hx.1 (denBound hy) (abs_nonneg _) (by positivity))
          (mul_le_mul (denBound hx) hy.1 (abs_nonneg _) (by positivity))
      _ = _ := by rw [pow_succ, pow_add]; ring
  · rw [abs_mul]
    exact (mul_le_mul (denBound hx) (denBound hy) (abs_nonneg _) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega))

theorem opposite {k : ℕ} {x : ℚ} (hx : Fits k x) : Fits k (-x) := by
  simpa [Fits, Rat.num_neg_eq_neg_num] using hx

theorem inverse {k : ℕ} {x : ℚ} (hx : Fits k x) : Fits k x⁻¹ := by
  by_cases h : x = 0
  · simpa [h] using hx
  apply of_rep (n := (x.den:ℤ)) (Rat.num_ne_zero.mpr h) _ (denBound hx) hx.1
  push_cast
  rw [← inv_div, x.num_div_den]

theorem quotient {k l : ℕ} {x y : ℚ} (hx : Fits k x) (hy : Fits l y) : Fits (k+l) (x/y) := by
  simpa only [div_eq_mul_inv] using product hx (inverse hy)

theorem listSum {α : Type*} (l : List α) (f : α → ℚ) (k : ℕ) (h : ∀ a ∈ l, Fits k (f a)) :
    Fits ((k+1)*l.length) (l.map f).sum := by
  induction l with
  | nil => norm_num [Fits]
  | cons a rest ih =>
    have h' := addends (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))
    simpa only [List.length_cons,List.map_cons,List.sum_cons,
      show (k + 1) * (rest.length + 1) = k + (k+1)*rest.length + 1 by ring] using h'

end Multiflow.AlgorithmArithmeticCG.Fits

namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton

open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)

abbrev cgRows (G : Network n m) (x : Vec (dim G)) :=
  (rows G).map (weighted x)

/-- Common bound on the coefficients of the exact system supplied to one CG call. -/
def SystemFits (G : Network n m) (x rhs : Vec (dim G)) (L : ℕ) : Prop :=
  dim G ≤ 2 ^ L ∧
    (∀ i j, Fits L (hessian (cgRows G x) i j)) ∧
    ∀ j, Fits L (coordinates rhs j)

/-- The exponent is polynomial in dimension, iteration index and input bit size. -/
def cgCoordinateBits (d k L : ℕ) := L * (d * d + d + 1) * (10 * (k + 1)^2) + 1

/-- Every coordinate of the actual solution vector after any number of CG steps
has a reduced numerator and denominator of polynomial bit size. -/
theorem cg_iterate_bit_size (G : Network n m) (x rhs : Vec (dim G))
    (inside : ∀ r ∈ rows G, 0 < slack r x) (L : ℕ) (bits : SystemFits G x rhs L)
    (k : ℕ) (j : Fin (dim G)) :
    let state := (AlgorithmArithmeticCG.iterate (Newton.realize (cgRows G x))
      k (AlgorithmArithmeticCG.initial rhs).value).value
    let z := coordinates state.x j
    z.num.natAbs.size ≤ cgCoordinateBits (dim G) k L ∧
      z.den.size ≤ cgCoordinateBits (dim G) k L := by
  classical
  let rs := cgRows G x
  let R : Matrix (Fin (dim G)) (Fin (dim G)) ℚ := hessian rs
  have entryBound : ∀ i, Fits L (AlgorithmArithmeticCG.systemEntry R rhs i) := by
    rintro (⟨a, b⟩ | a)
    · exact bits.2.1 a b
    · exact bits.2.2 a
  have bound := AlgorithmArithmeticCG.intermediate_encoding_rational
    (Newton.realize rs) (Newton.operator rs) (Newton.realizes rs)
    R (fun _ => rfl) (matrix_spd G x inside) rhs Finset.univ k L bits.1
    (by simp) entryBound j
  simpa only [cgCoordinateBits, Finset.card_univ, AlgorithmArithmeticCG.Entry, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] using bound

/-- In particular, the stored output of the published sparse linear solver
satisfies the bound after its full dimension-many CG steps. -/
theorem solve_bit_size (G : Network n m) (x rhs : Vec (dim G))
    (inside : ∀ r ∈ rows G, 0 < slack r x) (L : ℕ) (bits : SystemFits G x rhs L)
    (j : Fin (dim G)) :
    let z := coordinates (solve G x rhs).value j
    z.num.natAbs.size ≤ cgCoordinateBits (dim G) (dim G) L ∧
      z.den.size ≤ cgCoordinateBits (dim G) (dim G) L := by
  simpa only [solve, Work.bind, (prepare_spec x (rows G)).1,
    AlgorithmArithmeticCG.solve, cgRows] using cg_iterate_bit_size G x rhs inside L bits (dim G) j

/-- This is the same sparse solve with the exact right-hand side computed by
the release barrier direction. -/
theorem direction_bit_size (G : Network n m) (x q : Vec (dim G))
    (inside : Barrier.interior G x) (L : ℕ)
    (bits : SystemFits G x (Newton.rhs (cgRows G x) q).value L)
    (j : Fin (dim G)) :
    let z := coordinates (Barrier.direction G x q).value j
    z.num.natAbs.size ≤ cgCoordinateBits (dim G) (dim G) L ∧
      z.den.size ≤ cgCoordinateBits (dim G) (dim G) L := by
  simpa only [Barrier.direction, solve, Work.bind, (prepare_spec x (rows G)).1,
    cgRows] using solve_bit_size G x _ inside L bits j

private theorem signedUnitFits (s : Bool) : Fits 0 (scalar s) := by
  cases s <;> norm_num [scalar, Fits]

private theorem coefficientFits (r : Terms d) (j : Fin d) : Fits r.length (coefficient r j) := by
  have b := Fits.listSum r (fun e => if e.1 = j then scalar e.2 else 0) 0 (by
    intro e _
    dsimp only
    split
    · exact signedUnitFits _
    · norm_num [Fits])
  simpa only [coefficient, Nat.zero_add, Nat.one_mul] using b

private theorem offsetFits (G : Network n m) (i : Coordinate n m) (v : Fin G.nV) :
    Fits 2 (offset G i v) := by
  unfold offset
  split
  · have h := (start_margin G).2.1 i v
    have b : |startPotential G i v| ≤ 4 := abs_le.mpr ⟨by omega, by omega⟩
    simpa [Fits] using (show |startPotential G i v| ≤ 2^2 by norm_num; exact b)
  · norm_num [Fits]

private theorem rhsFits (G : Network n m) (r : Constraint (dim G)) (mem : r ∈ rows G) :
    Fits 5 r.rhs := by
  rcases List.mem_append.mp mem with geo | box
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp geo
    obtain ⟨e, _, hr⟩ := List.mem_flatMap.mp hj
    have b (u v : Fin G.nV) : Fits 5 (edgeRow G (number.symm j) e u v).rhs := by
      simpa only [edgeRow, sub_eq_add_neg] using
        Fits.addends (offsetFits G (number.symm j) v) (Fits.opposite (offsetFits G (number.symm j) u))
    rcases List.mem_cons.mp hr with rfl | hr
    · exact b _ _
    · obtain rfl := List.mem_singleton.mp hr
      exact b _ _
  · obtain ⟨j, _, hr⟩ := List.mem_flatMap.mp box
    rcases List.mem_cons.mp hr with rfl | hr
    · norm_num [lower, Fits]
    · obtain rfl := List.mem_singleton.mp hr
      norm_num [upper, Fits]

private theorem slackFits (G : Network n m) (x : Vec (dim G)) (L : ℕ)
    (hx : ∀ j : Fin (dim G), Fits L (x[j.val]))
    (r : Constraint (dim G)) (hr : r ∈ rows G) :
    Fits (3*(L+1)+6) (slack r x) := by
  have b := Fits.listSum r.terms (fun e => scalar e.2 * x[e.1.val]) L (by
    intro e _
    simpa using Fits.product (signedUnitFits e.2) (hx e.1))
  have sz := row_width G r hr
  have dot : Fits (3*(L+1)) (rowDot r.terms x) :=
    b.widen (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (L+1) sz)
  simpa only [slack,sub_eq_add_neg] using Fits.addends dot (Fits.opposite (rhsFits G r hr))

/-- A bound obtained from graph dimensions and the precision of the two input
vectors alone.  The row width is at most three. -/
def systemBits (rowCount L : ℕ) := L+(2*(3*(L+1)+6)+8)*rowCount+2

theorem systemFits_of_input (G : Network n m) (x q : Vec (dim G)) (L : ℕ)
    (dimension : dim G ≤ 2^L)
    (hx : ∀ j : Fin (dim G), Fits L (x[j.val]))
    (hq : ∀ j : Fin (dim G), Fits L (q[j.val])) :
    SystemFits G x (Newton.rhs (cgRows G x) q).value (systemBits (rows G).length L) := by
  let s := 3*(L+1)+6
  let rs := cgRows G x
  have cb (r : WeightedRow (dim G)) (hr : r ∈ rs) (i : Fin (dim G)) :
      Fits 3 (coefficient r.terms i) := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact (coefficientFits c.terms i).widen (row_width G c hc)
  have sb (r : WeightedRow (dim G)) (hr : r ∈ rs) : Fits s r.slack := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact slackFits G x L hx c hc
  have rl : rs.length = (rows G).length := by simp [rs,cgRows]
  change dim G ≤ 2 ^ systemBits (rows G).length L ∧ _ ∧ _
  refine ⟨dimension.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show L ≤ systemBits (rows G).length L by unfold systemBits; omega)), ?_, ?_⟩
  · intro i j
    have b := Fits.listSum rs (fun r => coefficient r.terms i * coefficient r.terms j /
      (r.slack*r.slack)) (3+3+(s+s)) (by
        intro r hr
        exact Fits.quotient (Fits.product (cb r hr i) (cb r hr j)) (Fits.product (sb r hr) (sb r hr)))
    apply b.widen
    rw [rl]
    unfold systemBits
    dsimp [s]
    nlinarith
  · intro i
    have b := Fits.listSum rs (fun r => coefficient r.terms i/r.slack) (3+s) (by
      intro r hr
      exact Fits.quotient (cb r hr i) (sb r hr))
    change Fits _ ((Newton.rhs rs q).value[i.val])
    rw [Newton.rhs_value]
    apply (Fits.addends (Fits.opposite (hq i)) b).widen
    rw [rl]
    unfold systemBits
    dsimp [s]
    nlinarith

/-- The bound applies inside the actual pricing solve for every iteration index.
Its assumptions involve only the input graph and the two incoming vectors. -/
theorem cg_iterate_bit_size_of_input (G : Network n m) (x q : Vec (dim G))
    (inside : Barrier.interior G x) (L : ℕ) (dimension : dim G ≤ 2^L)
    (hx : ∀ j : Fin (dim G), Fits L (x[j.val]))
    (hq : ∀ j : Fin (dim G), Fits L (q[j.val])) (k : ℕ) (j : Fin (dim G)) :
    let rs := cgRows G x
    let rhs := (Newton.rhs rs q).value
    let z := coordinates (AlgorithmArithmeticCG.iterate (Newton.realize rs) k
        (AlgorithmArithmeticCG.initial rhs).value).value.x j
    let bits := cgCoordinateBits (dim G) k (systemBits (rows G).length L)
    z.num.natAbs.size ≤ bits ∧ z.den.size ≤ bits :=
  cg_iterate_bit_size G x _ inside _ (systemFits_of_input G x q L dimension hx hq) k j

/-- The returned Newton direction has polynomial bit size in the graph dimensions
and incoming precision. -/
theorem direction_bit_size_of_input (G : Network n m) (x q : Vec (dim G))
    (inside : Barrier.interior G x) (L : ℕ) (dimension : dim G ≤ 2^L)
    (hx : ∀ j : Fin (dim G), Fits L (x[j.val]))
    (hq : ∀ j : Fin (dim G), Fits L (q[j.val])) (j : Fin (dim G)) :
    let z := coordinates (Barrier.direction G x q).value j
    let bits := cgCoordinateBits (dim G) (dim G) (systemBits (rows G).length L)
    z.num.natAbs.size ≤ bits ∧ z.den.size ≤ bits :=
  direction_bit_size G x q inside _ (systemFits_of_input G x q L dimension hx hq) j

/-- All rational temporaries in preparation of the sparse rows and Newton's
right-hand side at one point.  The two prefix indices range over finished
rows and terms already processed within the current row, respectively.
The scatter bound permits repeated occurrences of an index within a row. -/
theorem prepare_rhs_intermediate_fits (G : Network n m) (x q : Vec (dim G)) (L : ℕ)
    (hx : ∀ j : Fin (dim G), Fits L (x[j.val]))
    (hq : ∀ j : Fin (dim G), Fits L (q[j.val]))
    (r : Constraint (dim G)) (hr : r ∈ rows G) (h t : ℕ) (j : Fin (dim G)) :
    let rs := (prepare x (rows G)).value
    let s := (minus (gather x r.terms 0).value r.rhs).value
    let w := (quotient 1 s).value
    let y := (Newton.rhs (rs.take h) q).value
    let result := (scatter w (r.terms.take t) y).value
    let B := L + ((rows G).length+1) * (3*(L+1)+10) + 2
    Fits B (-q[j.val]) ∧ Fits B (gather x (r.terms.take t) 0).value ∧
      Fits B s ∧ Fits B w ∧ Fits B y[j.val] ∧ Fits B result[j.val] := by
  let S := 3*(L+1)+6
  let R := (rows G).length
  let B := L+(R+1)*(S+4)+2
  let rs := cgRows G x
  have rs_eq : (prepare x (rows G)).value = rs := (prepare_spec x (rows G)).1
  let y := (Newton.rhs (rs.take h) q).value
  have slack_eq : (minus (gather x r.terms 0).value r.rhs).value = slack r x := by
    simp only [minus, (gather_spec x r.terms 0).1,zero_add,slack]
  let w := (1:ℚ)/slack r x
  have sb : Fits S (slack r x) := slackFits G x L hx r hr
  have wb : Fits S w := by simpa [w,one_div] using Fits.inverse sb
  have width := (List.length_take_le' t r.terms).trans (row_width G r hr)
  have gatherBound : Fits (3*(L+1)) (gather x (r.terms.take t) 0).value := by
    rw [(gather_spec ..).1,zero_add]
    have b := Fits.listSum (r.terms.take t) (fun e => scalar e.2 * x[e.1.val]) L (by
      intro e _
      simpa using Fits.product (signedUnitFits e.2) (hx e.1))
    exact b.widen (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (L+1) width)
  have part : Fits (L+R*(S+4)+1) y[j.val] := by
    change Fits _ ((Newton.rhs (rs.take h) q).value[j.val])
    rw [Newton.rhs_value]
    have b := Fits.listSum (rs.take h) (fun c => coefficient c.terms j/c.slack) (3+S) (by
      intro c hc
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hc)
      exact Fits.quotient ((coefficientFits a.terms j).widen (row_width G a ha))
        (slackFits G x L hx a ha))
    have len : (rs.take h).length ≤ R := (List.length_take_le' h _).trans_eq (by simp [rs,cgRows,R])
    apply (Fits.addends (Fits.opposite (hq j)) b).widen
    have b' := Nat.mul_le_mul_left (3+S+1) len
    nlinarith
  have scatterBound : Fits B (scatter w (r.terms.take t) y).value[j.val] := by
    rw [(scatter_spec ..).1]
    apply (Fits.addends part (Fits.product ((coefficientFits _ j).widen width) wb)).widen
    dsimp [B]
    nlinarith
  dsimp only
  rw [rs_eq,slack_eq]
  change Fits B (-q[j.val]) ∧ Fits B _ ∧ Fits B (slack r x) ∧ Fits B w ∧ Fits B y[j.val] ∧ _
  refine ⟨(Fits.opposite (hq j)).widen ?_,gatherBound.widen ?_,sb.widen ?_,wb.widen ?_,
    part.widen ?_,scatterBound⟩ <;> dsimp [B,S] <;> nlinarith

/-- Every field result in the sparse Hessian-vector product used by CG,
including a gather accumulator, the squared slack, the quotient, and the
scatter accumulator at any row and term prefix. -/
theorem hessian_product_intermediate_fits (G : Network n m) (x v : Vec (dim G)) (L K : ℕ)
    (hx : ∀ j : Fin (dim G), Fits L (x[j.val]))
    (hv : ∀ j : Fin (dim G), Fits K (v[j.val]))
    (r : Constraint (dim G)) (hr : r ∈ rows G) (h t : ℕ) (j : Fin (dim G)) :
    let rs := (prepare x (rows G)).value
    let s := slack r x
    let sq := (times s s).value
    let w := (quotient (gather v r.terms 0).value sq).value
    let y := (Newton.realize (rs.take h) v).value
    let result := (scatter w (r.terms.take t) y).value
    let B := ((rows G).length+1)*(4+3*(K+1)+2*(3*(L+1)+6))+1
    Fits B (gather v (r.terms.take t) 0).value ∧ Fits B sq ∧
      Fits B w ∧ Fits B y[j.val] ∧ Fits B result[j.val] := by
  let S := 3*(L+1)+6
  let V := 3*(K+1)
  let W := V+(S+S)
  let R := (rows G).length
  let B := (R+1)*(4+V+2*S)+1
  let rs := cgRows G x
  have rs_eq : (prepare x (rows G)).value = rs := (prepare_spec x (rows G)).1
  let y := (Newton.realize (rs.take h) v).value
  have dotBound (l : Terms (dim G)) (width : l.length ≤ 3) : Fits V (rowDot l v) := by
    have b := Fits.listSum l (fun e => scalar e.2 * v[e.1.val]) K (by
      intro e _
      simpa using Fits.product (signedUnitFits e.2) (hv e.1))
    exact b.widen (by simpa [Nat.mul_comm,V] using Nat.mul_le_mul_left (K+1) width)
  let sq := (slack r x)*(slack r x)
  let w := rowDot r.terms v / sq
  have squareBound : Fits (S+S) sq :=
    Fits.product (slackFits G x L hx r hr) (slackFits G x L hx r hr)
  have wb : Fits W w := Fits.quotient (dotBound _ (row_width G r hr)) squareBound
  have part : Fits ((3+W+1)*R) y[j.val] := by
    change Fits _ ((product (rs.take h) v).value[j.val])
    rw [product_value]
    have b := Fits.listSum (rs.take h) (fun c => action c v j) (3+W) (by
      intro c hc
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hc)
      have sa := slackFits G x L hx a ha
      have width := row_width G a ha
      exact Fits.product ((coefficientFits _ j).widen width)
        (Fits.quotient (dotBound _ width) (Fits.product sa sa)))
    have len : (rs.take h).length ≤ R := (List.length_take_le' h _).trans_eq (by simp [rs,cgRows,R])
    exact b.widen (Nat.mul_le_mul_left _ len)
  have width := (List.length_take_le' t r.terms).trans (row_width G r hr)
  have scatterBound : Fits B (scatter w (r.terms.take t) y).value[j.val] := by
    rw [(scatter_spec ..).1]
    apply (Fits.addends part (Fits.product ((coefficientFits _ j).widen width) wb)).widen
    dsimp [B,W]
    nlinarith
  dsimp only
  rw [rs_eq,(gather_spec ..).1,(gather_spec ..).1,zero_add,zero_add]
  refine ⟨(dotBound _ width).widen ?_, squareBound.widen ?_, wb.widen ?_, part.widen ?_,
    scatterBound⟩ <;> change _ ≤ B <;> dsimp [B,W] <;> nlinarith

end Multiflow.DoubleClique.OptimizedPricing.SparseNewton
