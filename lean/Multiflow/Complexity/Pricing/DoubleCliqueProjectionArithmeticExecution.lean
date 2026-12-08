import Multiflow.Complexity.Pricing.DoubleCliqueProjectionLayerBits
import Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits

/-! Rational instructions of the original direction computation. The finite
inner product is evaluated in coordinate order; its erasure is the finite
sum used in the source. Frame construction uses the physical entry reader. -/
namespace Multiflow.DoubleClique.ProjectionArithmeticExecution

open CapacityRays RawPriceProgress RawPriceLoop RawPriceProjection ProjectionLayerBits
open Multiflow.AlgorithmArithmeticCG (Fits)
open private dot Decomp Decomp.residual Decomp.coeff Decomp.split Decomp.orth Decomp.mk
  extend appendCoeff layerWork Frame Frame.nil Frame.cons applyFrame frame entry entry_spec
  tab_get peaks RawPriceProjection.normalize rows from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private RawProjectionBits.natFits RawProjectionBits.absFits from Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits

variable {n m : ℕ} {G : Network n m}

inductive Op where
  | entry (x : ℚ)
  | cast (x : ℕ)
  | mul (x y : ℚ)
  | add (x y : ℚ)
  | sub (x y : ℚ)
  | div (x y : ℚ)
  | absolute (x : ℚ)
  | maximum (x y : ℚ)
  | testZero (x : ℚ)
  | less (x y : ℚ)
  | le (x y : ℚ)
  | negate (x : ℚ)

def Op.registers : Op → List ℚ
  | .entry x => [x]
  | .cast x => [(x:ℚ)]
  | .mul x y => [x,y,x*y]
  | .add x y => [x,y,x+y]
  | .sub x y => [x,y,x-y]
  | .div x y => [x,y,x/y]
  | .absolute x => [x,|x|]
  | .maximum x y => [x,y,max x y]
  | .testZero x => [x,0]
  | .less x y | .le x y => [x,y]
  | .negate x => [x,-x]

def Within (W : ℕ) (ops : List Op) : Prop := ∀ op∈ops, ∀ q∈op.registers, Fits W q

private theorem append {W : ℕ} {a b : List Op} (h : Within W a) (i : Within W b) :
    Within W (a++b) := by
  intro e he
  exact (List.mem_append.mp he).elim (h e) (i e)

private def each {d : ℕ} (f : Fin d → List Op) := (List.ofFn f).flatten

private theorem allEach {d W : ℕ} (f : Fin d → List Op) (h : ∀ i, Within W (f i)) :
    Within W (each f) := by
  intro e he
  obtain ⟨xs,hxs,hit⟩ := List.mem_flatten.mp he
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hxs
  exact h j e hit

private def inner {d : ℕ} (v w : Fin d → ℚ) : List (Fin d) → ℚ × List Op
  | [] => (0,[])
  | i::is =>
    let tail := inner v w is
    let z := v i*w i
    (z+tail.1, .mul (v i) (w i) :: (tail.2++[.add z tail.1]))

private theorem inner_value {d : ℕ} (v w : Fin d → ℚ) (is : List (Fin d)) :
    (inner v w is).1 = (is.map fun i => v i*w i).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [inner,ih]

private theorem inner_dot {d : ℕ} (v w : Fin d → ℚ) :
    (inner v w (List.finRange d)).1 = dot v w := by
  rw [inner_value,← List.ofFn_eq_map,Fin.sum_ofFn]
  rfl

private theorem inner_width {d W : ℕ} (v w : Fin d → ℚ)
    (hv : ∀ i, Fits W (v i)) (hw : ∀ i, Fits W (w i))
    (bound : DotBounds v w W) (is : List (Fin d)) (len : is.length≤d) :
    Within W (inner v w is).2 := by
  induction is with
  | nil => simp [Within,inner]
  | cons i is ih =>
    have old := bound.partialSum is (by simp at len; omega)
    have next := bound.partialSum (i::is) len
    have more := ih (by simp at len; omega)
    intro op hop q hq
    simp only [inner,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hop
    rcases hop with rfl|(hm|rfl)
    · simp only [Op.registers,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl
      · exact hv i
      · exact hw i
      · exact bound.term i
    · exact more op hm q hq
    · simp only [Op.registers,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl
      · exact bound.term i
      · rwa [inner_value]
      · simpa only [inner_value,List.map_cons,List.sum_cons] using next

private def plusLayer {rs : List (Ray G)} {r : Ray G} {x : Fin G.nE → ℚ}
    (old : Decomp rs x) (pivot : Decomp rs (column r)) :
    (Vector ℚ G.nE × Vector ℚ (r::rs).length) × List Op :=
  let w := fun i : Fin G.nE => (Decomp.residual pivot)[i]
  let v := fun i : Fin G.nE => (Decomp.residual old)[i]
  let num := inner v w (List.finRange G.nE)
  let den := inner w w (List.finRange G.nE)
  let k := num.1/den.1
  let y := Vector.ofFn fun i => v i-k*w i
  let b := Vector.ofFn (Fin.cases k (fun i => (Decomp.coeff old)[i]-k*(Decomp.coeff pivot)[i]))
  ((y,b),num.2 ++ den.2 ++ [.div num.1 den.1] ++
    each (fun i => [.mul k (w i),.sub (v i) (k*w i)]) ++
    each (fun i : Fin rs.length => [.mul k (Decomp.coeff pivot)[i],.sub (Decomp.coeff old)[i] (k*(Decomp.coeff pivot)[i])]))

private theorem layer_value {rs : List (Ray G)} {r : Ray G} {x : Fin G.nE → ℚ}
    (old : Decomp rs x) (pivot : Decomp rs (column r)) :
    (plusLayer old pivot).1 = (Decomp.residual (extend rs r x old pivot),Decomp.coeff (extend rs r x old pivot)) := by
  simp only [plusLayer,inner_dot,extend,appendCoeff]

private def CellBounds {rs : List (Ray G)} {x : Fin G.nE → ℚ} (W : ℕ) (d : Decomp rs x) :=
  (∀ i : Fin G.nE, Fits W (Decomp.residual d)[i]) ∧ (∀ i : Fin rs.length, Fits W (Decomp.coeff d)[i])

private theorem layer_width {W : ℕ} {rs : List (Ray G)} {r : Ray G} {x : Fin G.nE → ℚ}
    (old : Decomp rs x) (pivot : Decomp rs (column r))
    (ho : CellBounds W old) (hp : CellBounds W pivot) (h : LayerBounds old pivot W) :
    Within W (plusLayer old pivot).2 ∧ CellBounds W (extend rs r x old pivot) := by
  let w := fun i : Fin G.nE => (Decomp.residual pivot)[i]
  let v := fun i : Fin G.nE => (Decomp.residual old)[i]
  let k := dot v w / dot w w
  obtain ⟨hk,hy,hb⟩ := h.update
  change Fits W k at hk
  change ∀ i, Fits W (k*w i) ∧ Fits W (v i-k*w i) at hy
  change ∀ i : Fin rs.length, Fits W (k*(Decomp.coeff pivot)[i]) ∧ Fits W ((Decomp.coeff old)[i]-k*(Decomp.coeff pivot)[i]) at hb
  have write {a b : ℚ} (ha : Fits W a) (hbi : Fits W b)
      (hprod : Fits W (k*b) ∧ Fits W (a-k*b)) :
      Within W [.mul k b,.sub a (k*b)] := by
    intro e he z hz
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;>
      simp only [Op.registers,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz <;>
      rcases hz with rfl|rfl|rfl <;> first | assumption | exact hprod.1 | exact hprod.2
  constructor
  · simp only [plusLayer,inner_dot]
    apply append (append (append (append ?_ ?_) ?_) ?_) ?_
    · exact inner_width v w ho.1 hp.1 h.numerator _ (by simp)
    · exact inner_width w w hp.1 hp.1 h.denominator _ (by simp)
    · intro e he z hz
      obtain rfl := List.mem_singleton.mp he
      simp only [Op.registers,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · exact h.numerator.total
      · exact h.denominator.total
      · exact hk
    · exact allEach _ (fun i => write (ho.1 i) (hp.1 i) (hy i))
    · exact allEach _ (fun i => write (ho.2 i) (hp.2 i) (hb i))
  · constructor
    · intro i
      simpa only [extend,tab_get] using (hy i).2
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [extend,appendCoeff,tab_get,Fin.cases_zero] using hk
      · simpa only [extend,appendCoeff,tab_get,Fin.cases_succ] using (hb j).2

private def writeCells {rs : List (Ray G)} {x : Fin G.nE → ℚ} (d : Decomp rs x)
    (cells : Vector ℚ G.nE × Vector ℚ rs.length)
    (same : cells = (Decomp.residual d,Decomp.coeff d)) : Decomp rs x :=
  Decomp.mk cells.1 cells.2 (by rw [same]; exact Decomp.split d) (by rw [same]; exact Decomp.orth d)

private theorem writeCells_value {rs : List (Ray G)} {x : Fin G.nE → ℚ} (d : Decomp rs x)
    (cells : Vector ℚ G.nE × Vector ℚ rs.length)
    (same : cells = (Decomp.residual d,Decomp.coeff d)) : writeCells d cells same = d := by
  subst cells
  cases d
  rfl

private def applyCode : {rs : List (Ray G)} → (f : Frame G rs) →
    (x : Fin G.nE → ℚ) → Decomp rs x × List Op
  | _, .nil, x => ((applyFrame .nil x).1,[])
  | _, .cons (rs:=rs) r f pivot, x =>
    let prev := applyCode f x
    let out := plusLayer prev.1 pivot
    (writeCells (extend rs r x prev.1 pivot) out.1 (layer_value ..),prev.2++out.2)

private theorem apply_value {rs : List (Ray G)} (f : Frame G rs) (x : Fin G.nE → ℚ) :
    (applyCode f x).1 = (applyFrame f x).1 := by
  induction f with
  | nil => rfl
  | cons _ _ _ ih => simp only [applyCode,applyFrame,writeCells_value,ih]

private def Stored (W : ℕ) : {rs : List (Ray G)} → Frame G rs → Prop
  | _, .nil => True
  | _, .cons _ rest pivot => Stored W rest ∧ CellBounds W pivot

private theorem apply_width {W : ℕ} {rs : List (Ray G)} (f : Frame G rs)
    (x : Fin G.nE → ℚ) (hx : ∀ i, Fits W (x i))
    (stored : Stored W f) (bound : ApplicationBounds f x W) :
    Within W (applyCode f x).2 ∧ CellBounds W (applyFrame f x).1 := by
  induction f with
  | nil =>
    refine ⟨by simp [Within,applyCode],fun i => ?_,fun i => Fin.elim0 i⟩
    simpa only [applyFrame,tab_get] using hx i
  | @cons rs r f pivot ih =>
    obtain ⟨prev,old⟩ := ih stored.1 bound.1
    obtain ⟨stage,out⟩ := layer_width _ _ old stored.2 bound.2
    exact ⟨by simpa only [applyCode,apply_value] using append prev stage,out⟩

private def cells (r : Ray G) := Vector.ofFn (entry r)

private theorem column_eq (r : Ray G) :
    (fun e : Fin G.nE => ((cells r)[e]).1) = column r :=
  funext fun e => by simpa only [cells,tab_get] using (entry_spec r e).1

private def build : (rs : List (Ray G)) → Frame G rs × List Op
  | [] => (.nil,[])
  | r::rs =>
    let rest := build rs
    let x := fun e : Fin G.nE => ((cells r)[e]).1
    let pivot := applyCode rest.1 x
    (.cons r rest.1 (column_eq r ▸ pivot.1),
      rest.2++each (fun e => [.entry (x e)])++pivot.2)

private theorem build_value (rs : List (Ray G)) : (build rs).1 = (frame rs).1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [build,apply_value,ih,frame,cells]

private theorem cast_bounds {W : ℕ} {rs : List (Ray G)} {x y : Fin G.nE → ℚ}
    (h : x=y) (d : Decomp rs x) (ok : CellBounds W d) :
    CellBounds W (h ▸ d : Decomp rs y) := by subst y; exact ok

private theorem build_width {W : ℕ} (rs : List (Ray G)) (hW : 1≤W)
    (h : ConstructionBounds rs W) : Within W (build rs).2 ∧ Stored W (frame rs).1 := by
  induction rs with
  | nil => exact ⟨by simp [Within,build],trivial⟩
  | cons r rs ih =>
    let x := fun e : Fin G.nE => ((cells r)[e]).1
    have hx (e : Fin G.nE) : Fits W (x e) := by
      change Fits W ((fun i : Fin G.nE => ((cells r)[i]).1) e)
      rw [column_eq]
      exact RawProjectionBits.natFits ((ProjectionGramBits.column_le_two r e).trans
        (by simpa using Nat.pow_le_pow_right (by decide : 0<2) hW))
    obtain ⟨old,stored⟩ := ih h.1
    obtain ⟨act,pivot⟩ := apply_width (frame rs).1 x hx stored h.2
    have read : Within W (each (fun e => [.entry (x e)])) := by
      apply allEach
      intro i e he q hq
      obtain rfl := List.mem_singleton.mp he
      obtain rfl := List.mem_singleton.mp hq
      exact hx i
    refine ⟨?_,stored,?_⟩
    · simpa only [build,build_value] using append (append old read) act
    · exact cast_bounds (column_eq r) _ pivot

private def peakRun {d : ℕ} (w : Fin d → ℚ) : List (Fin d) → ℚ × List Op
  | [] => (0,[])
  | i::is =>
    let tail := peakRun w is
    (max |w i| tail.1,.absolute (w i) :: (tail.2++[.maximum |w i| tail.1]))

private theorem peak_value {d : ℕ} (w : Fin d → ℚ) (is : List (Fin d)) :
    (peakRun w is).1 = peaks w is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [peakRun,peaks,ih]

private theorem peak_width {d W : ℕ} (w : Fin d → ℚ) (hw : ∀ e, Fits W (w e)) (is : List (Fin d)) :
    Within W (peakRun w is).2 := by
  induction is with
  | nil => simp [Within,peakRun]
  | cons i is ih =>
    have curr := RawProjectionBits.absFits (hw i)
    have tail := RawProjectionBits.peaksFits w hw is
    have both := RawProjectionBits.peaksFits w hw (i::is)
    intro e he q hq
    simp only [peakRun,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
    rcases he with rfl|(hit|rfl)
    · simp only [Op.registers,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;> first | assumption | exact hw i
    · exact ih e hit q hq
    · simp only [Op.registers,List.mem_cons,List.not_mem_nil,or_false,peak_value] at hq
      rcases hq with rfl|rfl|rfl <;> assumption

abbrev Output (G : Network n m) := Pool G × Option ((Fin G.nE → ℚ) × ℚ)

/-- All the computational fields of a direction, including its zero/move tag. -/
def payload {c : Fin G.nE → ℕ} {rs : List (Ray G)} : Direction G c rs → Output G
  | .zero old .. => (old,none)
  | .move old _ u a .. => (old,some (u,a))

theorem payload_injective {c : Fin G.nE → ℕ} {rs : List (Ray G)} :
    Function.Injective (payload (c:=c) (rs:=rs)) := by
  intro x y e
  cases x <;> cases y <;> simp_all [payload]

private def finish (c : Fin G.nE → ℕ) (rs : List (Ray G))
    (d : Decomp rs (fun e => (c e : ℚ))) : Output G × List Op :=
  let w := fun i : Fin G.nE => (Decomp.residual d)[i]
  let ys := rows rs fun i => (Decomp.coeff d)[i]
  let top := peakRun w (List.finRange G.nE)
  let tests := top.2++[.testZero top.1]
  if top.1=0 then ((ys,none),tests) else
    let u := Vector.ofFn fun i => w i/top.1
    ((ys,some ((fun i => u[i]),top.1)),tests++each (fun i => [.div (w i) top.1]))

private theorem finish_value (c : Fin G.nE → ℕ) (rs : List (Ray G))
    (d : Decomp rs (fun e => (c e : ℚ))) :
    (finish c rs d).1 = payload (RawPriceProjection.normalize c rs d) := by
  unfold finish RawPriceProjection.normalize
  simp only [peak_value]
  split <;> rename_i h
  · simp only [h,dif_pos,payload]
  · simp only [h,dif_neg,payload]

private theorem widen {W B : ℕ} (le : W≤B) {xs : List Op} (h : Within W xs) : Within B xs :=
  fun e he q hq => (h e he q hq).widen le

private theorem finish_width {W : ℕ} (c : Fin G.nE → ℕ) (rs : List (Ray G))
    (d : Decomp rs (fun e => (c e : ℚ))) (hd : CellBounds W d) :
    Within (W+W) (finish c rs d).2 := by
  let w := fun i : Fin G.nE => (Decomp.residual d)[i]
  let top := peakRun w (List.finRange G.nE)
  have ht : Fits W top.1 := by rw [show top.1=peaks w (List.finRange _) from peak_value ..]; exact RawProjectionBits.peaksFits w hd.1 _
  have hz : Fits W (0:ℚ) := by simpa using RawProjectionBits.natFits (b:=W) (x:=0) (Nat.zero_le _)
  have test : Within W [.testZero top.1] := by
    intro e he q hq
    obtain rfl := List.mem_singleton.mp he
    simp only [Op.registers,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> assumption
  have audit := widen (Nat.le_add_right W W) (append (peak_width w hd.1 (List.finRange _)) test)
  unfold finish
  dsimp only
  split
  · exact audit
  · apply append audit
    apply allEach
    intro i e he q hq
    obtain rfl := List.mem_singleton.mp he
    simp only [Op.registers,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact (hd.1 i).widen (by omega)
    · exact ht.widen (by omega)
    · exact Fits.quotient (hd.1 i) ht

/-- Build the real physical frame, apply it to the cast input, and stop at
the zero test or produce all normalized coordinates. -/
def run (c : Fin G.nE → ℕ) (rs : List (Ray G)) : Output G × List Op :=
  let f := build rs
  let d := applyCode f.1 (fun e => (c e : ℚ))
  let result := finish c rs d.1
  (result.1,f.2++each (fun e => [.cast (c e)])++d.2++result.2)

theorem value (c : Fin G.nE → ℕ) (rs : List (Ray G)) :
    (run c rs).1 = payload (directionWithWork c rs).1 := by
  simp only [run,finish_value,apply_value,build_value,directionWithWork]

theorem registers {W : ℕ} (c : Fin G.nE → ℕ) (rs : List (Ray G)) (hW : 1≤W)
    (hc : ∀ e, Fits W (c e : ℚ)) (hb : ConstructionBounds rs W)
    (ha : ApplicationBounds (frame rs).1 (fun e => (c e : ℚ)) W) :
    Within (W+W) (run c rs).2 := by
  obtain ⟨b,stored⟩ := build_width rs hW hb
  obtain ⟨a,hd⟩ := apply_width _ _ hc stored ha
  have casts : Within W (each (fun e => [.cast (c e)])) := by
    apply allEach
    intro i e he q hq
    obtain rfl := List.mem_singleton.mp he
    obtain rfl := List.mem_singleton.mp hq
    exact hc i
  simpa only [run,apply_value,build_value] using append
    (widen (Nat.le_add_right W W) (append (append b casts) a)) (finish_width c rs _ hd)

/-- Entry and capacity loads record the input to the rational register file.
They are observations. A sign/absolute-value operation is charged two units. -/
def Op.work : Op → ℕ
  | .entry _ | .cast _ => 0
  | .absolute _ => 2
  | _ => 1

def work (xs : List Op) : ℕ := (xs.map Op.work).sum

private theorem work_append (a b : List Op) : work (a++b) = work a+work b := by
  simp [work]

private theorem work_cons (e : Op) (es : List Op) : work (e::es) = e.work+work es := by
  simp [work]

private theorem work_each {d k : ℕ} (f : Fin d → List Op) (h : ∀ i,work (f i)=k) :
    work (each f)=d*k := by
  change (((List.ofFn f).flatten.map Op.work).sum)=_
  rw [List.map_flatten,List.sum_flatten]
  simp only [List.map_ofFn,Function.comp_def,Fin.sum_ofFn]
  change (∑ i, work (f i))=d*k
  simp [h]

private theorem inner_work {d : ℕ} (v w : Fin d → ℚ) (is : List (Fin d)) :
    work (inner v w is).2=2*is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [inner,work_cons,work_append,ih,List.length_cons]
    change 1+(2*is.length+1)=2*(is.length+1)
    omega

private theorem layer_work {rs : List (Ray G)} {r : Ray G} {x : Fin G.nE → ℚ}
    (old : Decomp rs x) (pivot : Decomp rs (column r)) :
    work (plusLayer old pivot).2 ≤ layerWork G.nE rs.length := by
  simp only [plusLayer,work_append,inner_work,List.length_finRange]
  rw [work_each (k:=2) _ (fun _ => rfl),work_each (k:=2) _ (fun _ => rfl)]
  change _ + 1 + _ + _ ≤ 6*G.nE+3*rs.length+4
  omega

private theorem apply_work_le {rs : List (Ray G)} (f : Frame G rs) (x : Fin G.nE → ℚ) :
    work (applyCode f x).2 ≤ (applyFrame f x).2 := by
  induction f with
  | nil => rfl
  | @cons rs r f pivot ih =>
    simp only [applyCode,applyFrame,work_append]
    exact Nat.add_le_add ih (layer_work _ _)

private theorem build_work (rs : List (Ray G)) : work (build rs).2≤(frame rs).2 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [build,frame,work_append,build_value]
    rw [work_each (k:=0) _ (fun _ => rfl),Nat.mul_zero,Nat.add_zero]
    exact (Nat.add_le_add ih (apply_work_le _ _)).trans (Nat.le_add_right _ _)

private theorem peak_work {d : ℕ} (w : Fin d → ℚ) (is : List (Fin d)) :
    work (peakRun w is).2=3*is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [peakRun,work_cons,work_append,ih,List.length_cons]
    change 2+(3*is.length+1)=3*(is.length+1)
    omega

private theorem finish_work (c : Fin G.nE → ℕ) (rs : List (Ray G))
    (d : Decomp rs (fun e => (c e : ℚ))) : work (finish c rs d).2 ≤ 4*G.nE+1 := by
  unfold finish
  dsimp only
  split <;> simp only [work_append,peak_work,List.length_finRange]
  · change 3*G.nE+1≤4*G.nE+1
    omega
  · rw [work_each (k:=1) _ (fun _ => rfl)]
    change 3*G.nE+1+G.nE*1≤4*G.nE+1
    omega

/-- The non-load instructions on the tape fit within the actual projection
charge. The source separately charges its integer physical-entry scans. -/
theorem charge (c : Fin G.nE → ℕ) (rs : List (Ray G)) :
    work (run c rs).2 ≤ (directionWithWork c rs).2 := by
  simp only [run,directionWithWork,work_append,build_value,apply_value]
  rw [work_each (k:=0) _ (fun _ => rfl),Nat.mul_zero,Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add (build_work rs) (apply_work_le ..)) (finish_work ..)

end Multiflow.DoubleClique.ProjectionArithmeticExecution
