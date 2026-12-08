import Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop
import Mathlib.Data.List.OfFn

/-! Rational orthogonal projections for the bounded original-price search.
The Gram–Schmidt updates keep the signed coefficients of the original
physical columns along with each orthogonal residual. -/
namespace Multiflow.DoubleClique.RawPriceProjection
open CapacityRays RawPriceProgress RawPriceLoop
variable {n m : ℕ} {G : Network n m}

private theorem tab_get {α : Type*} {k : ℕ} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f)[i] = f i := Vector.getElem_ofFn i.isLt

private def dot {k : ℕ} (v w : Fin k → ℚ) : ℚ := ∑ i, v i * w i

private def expand (rs : List (Ray G)) (a : Fin rs.length → ℚ) (e : Fin G.nE) : ℚ :=
  ∑ i, a i * column (rs.get i) e

private def rows (rs : List (Ray G)) (a : Fin rs.length → ℚ) : Pool G :=
  List.ofFn fun i => (rs.get i,a i)

private theorem rows_rays (rs : List (Ray G)) (a : Fin rs.length → ℚ) :
    (rows rs a).map Prod.fst = rs := by
  simp [rows,List.map_ofFn,Function.comp_def,List.ofFn_get]

private theorem rows_expand (rs : List (Ray G)) (a : Fin rs.length → ℚ) (e : Fin G.nE) :
    represented (rows rs a) e = expand rs a e := by
  simp [represented,rows,List.map_ofFn,Fin.sum_ofFn,Function.comp_def,expand,column]

private theorem dot_expand (rs : List (Ray G)) (v : Fin G.nE → ℚ) (a : Fin rs.length → ℚ)
    (orth : ∀ r ∈ rs, dot v (column r) = 0) : dot v (expand rs a) = 0 := by
  unfold dot expand
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = a i * dot v (column (rs.get i)) := by
      unfold dot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by rw [orth _ (List.get_mem ..),mul_zero]

private theorem dot_sub (v x y : Fin G.nE → ℚ) (a : ℚ) :
    dot (fun e => x e - a*y e) v = dot x v - a*dot y v := by
  unfold dot
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem dot_decomp (v x w t : Fin G.nE → ℚ) (split : ∀ e, x e = w e + t e)
    (orth : dot v t = 0) : dot v x = dot v w := by
  unfold dot at *
  simp only [split,mul_add,Finset.sum_add_distrib,orth,add_zero]

private theorem zero_norm {k : ℕ} (v : Fin k → ℚ) (zero : dot v v = 0) :
    ∀ i, v i = 0 := by
  intro i
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => v j*v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  change v i * v i ≤ dot v v at le
  nlinarith only [le,zero]

private structure Decomp (rs : List (Ray G)) (x : Fin G.nE → ℚ) where
  residual : Vector ℚ G.nE
  coeff : Vector ℚ rs.length
  split : ∀ e, x e = residual[e] + expand rs (fun i => coeff[i]) e
  orth : ∀ r ∈ rs, dot (fun e => residual[e]) (column r) = 0

private def appendCoeff (rs : List (Ray G)) (r : Ray G) (k : ℚ) (a b : Vector ℚ rs.length) :
    Vector ℚ (r::rs).length :=
  Vector.ofFn (Fin.cases k (fun i => a[i]-k*b[i]))

private theorem expand_append (rs : List (Ray G)) (r : Ray G) (k : ℚ)
    (a b : Vector ℚ rs.length) (e : Fin G.nE) :
    expand (r::rs) (fun i => (appendCoeff rs r k a b)[i]) e =
      k*column r e + expand rs (fun i => a[i]) e - k*expand rs (fun i => b[i]) e := by
  unfold expand
  change (∑ i : Fin (rs.length+1), (appendCoeff rs r k a b)[i] * column ((r::rs).get i) e) = _
  rw [Fin.sum_univ_succ]
  let val : Fin (rs.length+1) → ℚ := Fin.cases k (fun i => a[i]-k*b[i])
  have z : (appendCoeff rs r k a b)[(0 : Fin (rs.length+1))] = k :=
    (tab_get val 0).trans (Fin.cases_zero ..)
  have next (i : Fin rs.length) : (appendCoeff rs r k a b)[i.succ] = a[i]-k*b[i] :=
    (tab_get val i.succ).trans (Fin.cases_succ ..)
  simp only [z,next]
  change k*column r e + (∑ i : Fin rs.length, (a[i]-k*b[i])*column (rs.get i) e) = _
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  ring_nf

/-- Extend one cached projector by one column. A dependent added column has
zero residual; division by zero then gives zero coefficient and changes
neither the represented vector nor orthogonality. -/
private def extend (rs : List (Ray G)) (r : Ray G) (x : Fin G.nE → ℚ)
    (old : Decomp rs x) (pivot : Decomp rs (column r)) : Decomp (r::rs) x :=
  let w := fun i : Fin G.nE => pivot.residual[i]
  let v := fun i : Fin G.nE => old.residual[i]
  let k := dot v w / dot w w
  let y := Vector.ofFn fun i => v i-k*w i
  { residual := y, coeff := appendCoeff rs r k old.coeff pivot.coeff
    split := fun e => by
      rw [expand_append]
      have pre := old.split e
      have col := pivot.split e
      simp only [y,tab_get,v,w]
      nlinarith only [pre,congrArg (k*·) col]
    orth := by
      intro j hj
      simp only [y,tab_get]
      rw [dot_sub]
      rcases List.mem_cons.mp hj with rfl|rest
      · have ww : dot w (column j) = dot w w := dot_decomp _ _ _ _
          pivot.split (dot_expand _ _ _ pivot.orth)
        have vw : dot v (column j) = dot v w := dot_decomp _ _ _ _
          pivot.split (dot_expand _ _ _ old.orth)
        rw [ww,vw]
        dsimp only [k]
        by_cases nz : dot w w = 0
        · have zw := zero_norm _ nz
          simp [nz,dot,zw]
        · rw [div_mul_cancel₀ _ nz,sub_self]
      · rw [old.orth j rest,pivot.orth j rest,mul_zero,sub_self] }

/-- Store one residual and its signed coefficients in every Gram–Schmidt
layer. Applying a built frame visits each stored pivot exactly once. -/
private inductive Frame (G : Network n m) : List (Ray G) → Type where
  | nil : Frame G []
  | cons {rs : List (Ray G)} (r : Ray G) (rest : Frame G rs)
      (pivot : Decomp rs (column r)) : Frame G (r::rs)

private def scan {k l : ℕ} (e : Fin k) : List (Fin k × Fin l) → Bool × ℕ
  | [] => (false,0)
  | z::zs => if z.1 = e then (true,1) else
      let tail := scan e zs
      (tail.1,tail.2+1)

private theorem scan_spec {k l : ℕ} (e : Fin k) (xs : List (Fin k × Fin l)) :
    (scan e xs).1 = (xs.map Prod.fst).contains e ∧ (scan e xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons z zs ih =>
    by_cases h : z.1=e
    · simp [scan,h]
    · simp [scan,h,Ne.symm h,ih.1]
      omega

private def entry (r : Ray G) (e : Fin G.nE) : ℚ × ℕ :=
  match r with
  | .slack j => (if j=e then 2 else 0,1)
  | .path p =>
    let hit := scan e p.steps
    (if hit.1 then 1 else 0,hit.2)

private theorem entry_spec (r : Ray G) (e : Fin G.nE) :
    (entry r e).1 = column r e ∧ (entry r e).2 ≤ G.nE+1 := by
  cases r with
  | slack j => by_cases eq : j=e <;> simp [entry,column,Ray.column,eq]
  | path p =>
    have len : p.steps.length ≤ G.nE := by
      simpa using (edges_nodup _ p.walksTo p.simple).length_le_card
    have h := scan_spec e p.steps
    constructor
    · simp [entry,column,Ray.column,Route.uses,h.1]
    · exact h.2.trans (by omega)

/-- Two length-m dot products, one division, and the two vector updates.
The charge includes the index case in the signed coefficient vector. -/
private def layerWork (m r : ℕ) := 6*m+3*r+4

private def applyFrame : {rs : List (Ray G)} → Frame G rs →
    (x : Fin G.nE → ℚ) → Decomp rs x × ℕ
  | _, .nil, x =>
    ( { residual := Vector.ofFn x, coeff := #v[]
        split := fun _ => by simp [expand]
        orth := by simp }, 0)
  | _, .cons (rs:=rs) r rest pivot, x =>
    let out := applyFrame rest x
    (extend _ r x out.1 pivot, out.2+layerWork G.nE rs.length)

private theorem apply_work {rs : List (Ray G)} (f : Frame G rs) (x : Fin G.nE → ℚ)
    (dim : rs.length ≤ G.nE) :
    (applyFrame f x).2 ≤ rs.length * (9*G.nE+4) := by
  induction f with
  | nil => simp [applyFrame]
  | @cons rs r rest pivot ih =>
    change (applyFrame rest x).2 + layerWork G.nE rs.length ≤ (rs.length+1)*(9*G.nE+4)
    simp only [List.length_cons] at dim
    have bound := ih (by omega)
    unfold layerWork
    rw [Nat.succ_mul rs.length (9*G.nE+4)]
    omega

private def frame : (rs : List (Ray G)) → Frame G rs × ℕ
  | [] => (.nil,0)
  | r::rs =>
    let rest := frame rs
    let cells := Vector.ofFn (entry r)
    let x (e : Fin G.nE) := (cells[e]).1
    have correct : x = column r := funext (fun e => by
      simpa only [x,cells,tab_get] using (entry_spec r e).1)
    let pivot := applyFrame rest.1 x
    let reads := ∑ e : Fin G.nE, (cells[e]).2
    (.cons r rest.1 (correct ▸ pivot.1),rest.2+pivot.2+reads)

private theorem frame_work (rs : List (Ray G)) (dim : rs.length ≤ G.nE) :
    (frame rs).2 ≤ rs.length*(G.nE*(9*G.nE+4)+G.nE*(G.nE+1)) := by
  induction rs with
  | nil => simp [frame]
  | cons r rs ih =>
    simp only [List.length_cons] at dim
    let cells := Vector.ofFn (entry r)
    let x (e : Fin G.nE) := (cells[e]).1
    have reads : (∑ e : Fin G.nE, (cells[e]).2) ≤ G.nE*(G.nE+1) := calc
      _ ≤ ∑ _e : Fin G.nE, (G.nE+1) := Finset.sum_le_sum fun e _ => by
        simpa only [cells,tab_get] using (entry_spec r e).2
      _ = _ := by simp
    have cap : rs.length ≤ G.nE := by omega
    have next := (apply_work (frame rs).1 x cap).trans (Nat.mul_le_mul_right _ cap)
    change (frame rs).2 + (applyFrame (frame rs).1 x).2 + (∑ e : Fin G.nE, (cells[e]).2) ≤
      (rs.length+1)*_
    rw [Nat.succ_mul]
    have prev := ih cap
    omega

private def peaks {k : ℕ} (w : Fin k → ℚ) : List (Fin k) → ℚ
  | [] => 0
  | i::xs => max |w i| (peaks w xs)

private theorem peaks_spec {k : ℕ} (w : Fin k → ℚ) (xs : List (Fin k)) :
    0 ≤ peaks w xs ∧ (∀ i ∈ xs, |w i| ≤ peaks w xs) ∧
    (peaks w xs = 0 ∨ ∃ i ∈ xs, |w i| = peaks w xs) := by
  induction xs with
  | nil => simp [peaks]
  | cons i xs ih =>
    simp only [peaks]
    refine ⟨(abs_nonneg _).trans (le_max_left ..),?_,?_⟩
    · intro j mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact le_max_left ..
      · exact (ih.2.1 j tail).trans (le_max_right ..)
    · rcases le_total (peaks w xs) |w i| with head|tail
      · exact Or.inr ⟨i,List.mem_cons_self,(max_eq_left head).symm⟩
      · rw [max_eq_right tail]
        exact ih.2.2.imp_right (fun ⟨j,hj,hit⟩ => ⟨j,List.mem_cons_of_mem _ hj,hit⟩)

/-- Rational signed expansion on the actual stored columns and the normalized
residual. All computations are finite field operations and comparisons. -/
private def normalize (c : Fin G.nE → ℕ) (rs : List (Ray G))
    (dec : Decomp rs (fun e => (c e : ℚ))) : Direction G c rs :=
  let w := fun i : Fin G.nE => dec.residual[i]
  let a := fun i : Fin rs.length => dec.coeff[i]
  let ys := rows rs a
  let M := peaks w (List.finRange G.nE)
  have props := peaks_spec w (List.finRange G.nE)
  have cap (e : Fin G.nE) : |w e| ≤ M := props.2.1 e (List.mem_finRange _)
  have nonneg : 0 ≤ M := props.1
  if zero : M = 0 then
    .zero ys (rows_rays ..) (fun e => by
      have bound := cap e
      rw [zero] at bound
      have empty : w e = 0 := abs_nonpos_iff.mp bound
      have fit := dec.split e
      change (c e : ℚ) = w e + expand rs a e at fit
      rw [empty,zero_add] at fit
      simpa [ys,rows_expand] using fit)
  else
    let u := Vector.ofFn (fun e => w e/M)
    have hM : 0 < M := lt_of_le_of_ne nonneg (Ne.symm zero)
    .move ys (rows_rays ..) (fun i => u[i]) M hM
      (fun e => by
        have eq := dec.split e
        change (c e : ℚ) = w e + expand rs a e at eq
        simpa only [u,tab_get,ys,rows_expand,mul_comm M _,div_mul_cancel₀ _ zero] using eq)
      (fun z hz => by
        have mem : z.1 ∈ rs := rows_rays rs a ▸ List.mem_map_of_mem hz
        have eq := dec.orth z.1 mem
        change dot w (column z.1) = 0 at eq
        unfold projection
        simp only [u,tab_get,div_eq_mul_inv]
        calc
          _ = dot w (column z.1) * M⁻¹ := by
            unfold dot column
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          _ = 0 := by rw [eq,zero_mul])
      (fun e => by
        simp only [u,tab_get,abs_div,abs_of_pos hM]
        exact (div_le_one hM).mpr (cap e))
      (by
        obtain ⟨i,_,top⟩ := props.2.2.resolve_left zero
        exact ⟨i,by simp [u,tab_get,abs_div,abs_of_pos hM,show |w i| = M from top,zero]⟩)

/-- Rebuilding the frame is charged separately in each search iteration.
The last 4m+1 covers signs, absolute values, maximum comparisons, the zero
test and all coordinate divisions in normalization. -/
def directionWithWork (c : Fin G.nE → ℕ) (rs : List (Ray G)) : Direction G c rs × ℕ :=
  let data := frame rs
  let dec := applyFrame data.1 (fun e => (c e : ℚ))
  (normalize c rs dec.1, data.2 + dec.2 + (4*G.nE+1))

def direction (c : Fin G.nE → ℕ) (rs : List (Ray G)) := (directionWithWork c rs).1

theorem direction_work (c : Fin G.nE → ℕ) (rs : List (Ray G)) (dim : rs.length ≤ G.nE) :
    (directionWithWork c rs).2 ≤ 32*(G.nE+1)^3 := by
  let cap := G.nE*(9*G.nE+4)+G.nE*(G.nE+1)
  have f := (frame_work rs dim).trans (Nat.mul_le_mul_right cap dim)
  have a := (apply_work (frame rs).1 (fun e => (c e : ℚ)) dim).trans (Nat.mul_le_mul_right _ dim)
  dsimp only [cap] at f
  unfold directionWithWork
  dsimp only
  nlinarith only [a,f]

/-- Original minimizing prices with only the bounded pricing LP as backend. -/
def solveMeasured (c : Fin G.nE → ℕ) (H : ℕ) (bounded : Oracle G H) :=
  RawPriceLoop.solveMeasured c H (directionWithWork c) bounded

def solve (c : Fin G.nE → ℕ) (H : ℕ) (bounded : Oracle G H) :=
  let out := solveMeasured c H bounded
  (out.1,out.2.1)

theorem solve_calls (c : Fin G.nE → ℕ) (H : ℕ) (bounded : Oracle G H) :
    (solve c H bounded).2 ≤ G.nE + 1 :=
  RawPriceLoop.solveMeasured_calls ..

/-- All Gram–Schmidt rebuilds and applications on the actual search path,
including reading the physical columns and normalizing each residual. -/
theorem solve_projection_work (c : Fin G.nE → ℕ) (H : ℕ) (bounded : Oracle G H) :
    (solveMeasured c H bounded).2.2 ≤ 32*(G.nE+1)^4 := by
  have h := RawPriceLoop.solveMeasured_projectionWork c H (directionWithWork c) bounded
    _ (direction_work c)
  exact h.trans_eq (by ring)

end Multiflow.DoubleClique.RawPriceProjection
