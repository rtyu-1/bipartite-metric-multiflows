import Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityTrim
import Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop

/-! Assemble a bounded primal reply on a supplied fixed grid. All paths are
proper, numbered routes of the original graph. The programs operate on their
nonnegative integer multiplicities. Overload and objective hypotheses are
proof inputs, so they are not recomputed during assembly. -/
namespace Multiflow.DoubleClique.IntegerReply
open GeneratorAssembly RawPaths Island Island.EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

private def appendRows (xs ys : Counts G) : Counts G × ℕ :=
  match xs with
  | [] => (ys, 0)
  | x::xs =>
    let tail := appendRows xs ys
    (x::tail.1,1+tail.2)

private theorem appendRows_spec (xs ys : Counts G) :
    (appendRows xs ys).1 = xs++ys ∧ (appendRows xs ys).2 = xs.length := by
  induction xs with
  | nil => simp [appendRows]
  | cons x xs ih => simp [appendRows,ih,Nat.add_comm]

/-- Right-associated concatenation visits and copies each input record once.
There is also one visit per coordinate table, including an empty table. -/
private def join (xs : List (Counts G)) : Counts G × ℕ :=
  match xs with
  | [] => ([],0)
  | axis::rest =>
    let tail := join rest
    let ys := appendRows axis tail.1
    (ys.1,1+ys.2+tail.2)

private theorem join_spec (xs : List (Counts G)) :
    (join xs).1 = xs.flatten ∧ (join xs).2 = xs.length + xs.flatten.length := by
  induction xs with
  | nil => simp [join]
  | cons axis rest ih =>
    obtain ⟨rows,count⟩ := appendRows_spec axis (join rest).1
    simp only [join,rows,count,List.flatten_cons,List.length_cons,List.length_append]
    rw [ih.1,ih.2]
    constructor <;> first | rfl | omega

def records (axes : List (Counts G)) := (axes.map List.length).sum

def steps (axes : List (Counts G)) :=
  (axes.map fun xs => (xs.map fun z => z.1.steps.length).sum).sum

private theorem sum_flatten {M : Type*} [AddCommMonoid M] (f : Route G × ℕ → M)
    (axes : List (Counts G)) :
    (axes.flatten.map f).sum = (axes.map fun xs => (xs.map f).sum).sum := by
  induction axes with
  | nil => rfl
  | cons a as ih => simp [ih,Function.comp_def]

theorem load_flatten (axes : List (Counts G)) (e : Fin G.nE) :
    loadUnits axes.flatten e = (axes.map fun xs => loadUnits xs e).sum := sum_flatten _ _

theorem reward_flatten (axes : List (Counts G)) :
    rewardUnits axes.flatten = (axes.map rewardUnits).sum := sum_flatten _ _

private theorem assemble_spec (b : Fin G.nE → ℕ) {K : ℕ} (pos : 0<K)
    (axes : List (Counts G)) (label : Pinned G) {H : ℕ}
    (len : records axes + G.nE ≤ H) (u : Fin G.nE → ℚ) (nn : ∀ e, 0 ≤ u e)
    (over : ∀ e, (((axes.map (fun xs => loadUnits xs e)).sum : ℕ) : ℚ)/K ≤ b e + u e)
    (gap : (bill b label : ℚ)+4*∑ e,u e < 2*((axes.map rewardUnits).sum : ℚ)/K+1) :
    let out := CapacityTrim.trim (fun e => K*b e) axes.flatten
    out.length + G.nE ≤ H ∧ Feasible G b (interpret K out) ∧
      (bill b label : ℚ) < 2*(rewardUnits out : ℚ)/K+1 := by
  let out := CapacityTrim.trim (fun e => K*b e) axes.flatten
  have loads (e : Fin G.nE) :
      load (interpret K axes.flatten) e ≤ (b e:ℝ)+(u e:ℝ) := by
    rw [load_interpret,load_flatten]
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_add] using
      (Rat.cast_le (K:=ℝ)).mpr (over e)
  obtain ⟨fit,_,size,loss⟩ := CapacityTrim.trim_rational b K pos axes.flatten u nn loads
  have length : axes.flatten.length = records axes := List.length_flatten
  refine ⟨(Nat.add_le_add_right (size.trans_eq length) _).trans len,fit,?_⟩
  simp only [value_interpret,reward_flatten] at loss
  change _ ≤ (rewardUnits out:ℝ)/K + 2*∑ e,(u e:ℝ) at loss
  have strict : (bill b label:ℝ) + 4*∑ e, (u e:ℝ) <
      2*((axes.map rewardUnits).sum:ℝ)/K+1 := by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,
      Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).mpr gap
  have budget : (bill b label:ℝ) < 2*(rewardUnits out:ℝ)/K+1 := by
    simp only [mul_div_assoc] at strict ⊢
    linarith only [strict,loss]
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  exact budget

structure Report (G : Network n m) (b : Fin G.nE → ℕ) (H : ℕ) where
  reply : RawPriceLoop.Reply G b H
  ops : ℕ

/-- Build the scaled capacity lookup table once, concatenate the coordinate
rows and run the counted physical trim. `ops` includes its path-edge tests,
load operations and final positivity tests, plus the join visits and one
multiplication per original edge to set its scaled budget. -/
def assemble (b : Fin G.nE → ℕ) {K : ℕ} (pos : 0<K)
    (axes : List (Counts G)) (label : Pinned G) {H : ℕ}
    (len : records axes + G.nE ≤ H) (u : Fin G.nE → ℚ) (nn : ∀ e, 0 ≤ u e)
    (over : ∀ e, (((axes.map (fun xs => loadUnits xs e)).sum : ℕ):ℚ)/K ≤ b e + u e)
    (gap : (bill b label : ℚ)+4*∑ e,u e < 2*((axes.map rewardUnits).sum : ℚ)/K+1) :
    Report G b H := by
  let joined := join axes
  let caps := Vector.ofFn fun e => K*b e
  let read (e : Fin G.nE) := caps[e.val]
  let run := CapacityTrim.trimCounted read joined.1
  have eq : read = (fun e => K*b e) := by funext e; simp [read,caps]
  have rows : run.1 = CapacityTrim.trim (fun e => K*b e) axes.flatten :=
    (CapacityTrim.trim_counted read joined.1).1.trans (by rw [eq,(join_spec axes).1])
  have cert := assemble_spec b pos axes label len u nn over gap
  refine ⟨⟨K,run.1,label,?_,?_,?_⟩,G.nE+joined.2+run.2⟩ <;>
    rw [rows] <;> first | exact cert.1 | exact cert.2.1 | exact cert.2.2

theorem assemble_counted (b : Fin G.nE → ℕ) {K : ℕ} (pos : 0<K)
    (axes : List (Counts G)) (label : Pinned G) {H : ℕ}
    (len : records axes + G.nE ≤ H) (u : Fin G.nE → ℚ) (nn : ∀ e, 0 ≤ u e)
    (over : ∀ e, (((axes.map (fun xs => loadUnits xs e)).sum : ℕ) : ℚ)/K ≤ b e + u e)
    (gap : (bill b label : ℚ)+4*∑ e,u e < 2*((axes.map rewardUnits).sum : ℚ)/K+1) :
    let ans := assemble b pos axes label len u nn over gap
    ans.reply.den = K ∧ (ans.reply.paths.map Prod.fst).Sublist (axes.flatten.map Prod.fst) ∧
      ans.ops ≤ G.nE + axes.length + records axes + G.nE*(steps axes + 2*records axes) + records axes := by
  let read (e : Fin G.nE) := (Vector.ofFn fun j => K*b j)[e.val]
  let joined := join axes
  have run := CapacityTrim.trim_counted read joined.1
  have j := join_spec axes
  have paths := (CapacityTrim.trim_units read joined.1).2.1
  have trace : joined.1 = axes.flatten := j.1
  have copies : joined.2 = axes.length + records axes := by simpa [joined,records,List.length_flatten] using j.2
  refine ⟨rfl,?_,?_⟩
  · change ((CapacityTrim.trimCounted read joined.1).1.map Prod.fst).Sublist _
    rw [run.1,←trace]
    exact paths
  · change G.nE + joined.2 + (CapacityTrim.trimCounted read joined.1).2 ≤ _
    rw [copies,trace]
    have work := run.2
    rw [trace,sum_flatten,List.length_flatten] at work
    simp only [steps,records,Nat.add_assoc] at work ⊢
    omega

/-- Enumerate an arbitrary coordinate type in its existing numbering. -/
def axisList {ι : Type*} {k : ℕ} (idx : Fin k ≃ ι) (xs : ι → Counts G) :=
  List.ofFn fun j => xs (idx j)

private theorem axisSum {ι M : Type*} [Fintype ι] [AddCommMonoid M] {k : ℕ}
    (idx : Fin k ≃ ι) (xs : ι → Counts G) (f : Counts G → M) :
    ((axisList idx xs).map f).sum = ∑ i, f (xs i) := by
  simp only [axisList,List.map_ofFn, Fin.sum_ofFn, Function.comp_apply]
  exact idx.sum_comp (fun i => f (xs i))

private theorem axisScale {ι : Type*} [Fintype ι] {k : ℕ} (idx : Fin k ≃ ι)
    (xs : ι → Counts G) (f : Counts G → ℕ) (K : ℕ) :
    (((axisList idx xs).map f).sum : ℚ)/K = ∑ i, (f (xs i) : ℚ)/K := by
  rw [axisSum, Nat.cast_sum]
  simp only [div_eq_mul_inv,Finset.sum_mul]

private theorem fromAxes_spec {ι : Type*} [Fintype ι] {k : ℕ} (idx : Fin k ≃ ι)
    (xs : ι → Counts G) (K : ℕ) (b : Fin G.nE → ℕ) (label : Pinned G)
    (small : ∀ i, (xs i).length ≤ G.nE+G.nV) (u : Fin G.nE → ℚ)
    (over : ∀ e, (∑ i, (loadUnits (xs i) e : ℚ)/K) ≤ b e + u e)
    (close : (bill b label : ℚ) + 4*∑ e,u e < 2*(∑ i,(rewardUnits (xs i) : ℚ)/K)+1) :
    let axes := axisList idx xs
    records axes + G.nE ≤ k*(G.nE+G.nV)+G.nE ∧
    (∀ e, (((axes.map (fun rs => loadUnits rs e)).sum:ℕ) : ℚ)/K ≤ b e+u e) ∧
    (bill b label : ℚ) + 4*∑ e,u e < 2*((axes.map rewardUnits).sum : ℚ)/K+1 := by
  refine ⟨?_,?_,?_⟩
  · apply Nat.add_le_add_right
    change ((axisList idx xs).map List.length).sum ≤ _
    rw [axisSum]
    have m := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => small i)
    simpa [← Fintype.card_congr idx] using m
  · intro e
    rw [axisScale]
    exact over e
  · rw [mul_div_assoc,axisScale]
    exact close

/-- Form the genuine bounded reply directly from per-axis unit counts.
The load and objective hypotheses use the same normalization as projection
of a single coordinate. The common scale is the output denominator. -/
def fromAxes {ι : Type*} [Fintype ι] {k : ℕ} (idx : Fin k ≃ ι)
    (xs : ι → Counts G) (K : ℕ) (pos : 0<K) (b : Fin G.nE → ℕ) (label : Pinned G)
    (small : ∀ i, (xs i).length ≤ G.nE+G.nV) (u : Fin G.nE → ℚ) (nn : ∀ e, 0 ≤ u e)
    (over : ∀ e, (∑ i, (loadUnits (xs i) e : ℚ)/K) ≤ b e+u e)
    (close : (bill b label : ℚ) + 4*∑ e,u e < 2*(∑ i,(rewardUnits (xs i) : ℚ)/K)+1) :
    Report G b (k*(G.nE+G.nV)+G.nE) :=
  let cert := fromAxes_spec idx xs K b label small u over close
  assemble b pos (axisList idx xs) label cert.1 u nn cert.2.1 cert.2.2

/-- Since projected rows are simple, their complete edge-ID lists have at
most |V| entries each. This original-graph estimate includes the numbered
concatenation and every comparison in the physical trimming sweep. -/
theorem fromAxes_cost {ι : Type*} [Fintype ι] {k : ℕ} (idx : Fin k ≃ ι)
    (xs : ι → Counts G) (K : ℕ) (pos : 0<K) (b : Fin G.nE → ℕ) (label : Pinned G)
    (small : ∀ i, (xs i).length ≤ G.nE+G.nV) (u : Fin G.nE → ℚ) (nn : ∀ e, 0 ≤ u e)
    (over : ∀ e, (∑ i, (loadUnits (xs i) e : ℚ)/K) ≤ b e+u e)
    (close : (bill b label : ℚ) + 4*∑ e,u e < 2*(∑ i,(rewardUnits (xs i) : ℚ)/K)+1) :
    let result := fromAxes idx xs K pos b label small u nn over close
    result.reply.den = K ∧
      result.ops ≤ G.nE+k+(G.nE*(G.nV+2)+2)*(k*(G.nE+G.nV)) := by
  let axes := axisList idx xs
  have cert := fromAxes_spec idx xs K b label small u over close
  have measured := assemble_counted b pos axes label cert.1 u nn cert.2.1 cert.2.2
  have rows : records axes ≤ k*(G.nE+G.nV) := Nat.le_of_add_le_add_right cert.1
  have many : axes.length = k := by simp [axes,axisList]
  have length (p : Route G) : p.steps.length ≤ G.nV := by
    have h := p.simple.length_le_card
    simp only [List.length_cons,List.length_map,Fintype.card_fin] at h
    omega
  have total : steps axes ≤ records axes * G.nV := by
    have each (rs : Counts G) : (rs.map (fun z => z.1.steps.length)).sum ≤ rs.length * G.nV := by
      calc
        _ ≤ (rs.map fun _ => G.nV).sum := List.sum_le_sum fun a _ => length a.1
        _ = _ := by simp [List.map_const']
    exact (List.sum_le_sum (f := fun rs : Counts G => (rs.map (fun z => z.1.steps.length)).sum)
      (g := fun rs => rs.length*G.nV) (l := axes) (fun rs _ => each rs)).trans_eq
        (List.sum_map_mul_right axes List.length G.nV)
  refine ⟨measured.1,measured.2.2.trans ?_⟩
  rw [many]
  calc
    _ ≤ G.nE+k+records axes+G.nE*(records axes*G.nV+2*records axes)+records axes := by gcongr
    _ = G.nE+k+(G.nE*(G.nV+2)+2)*records axes := by ring
    _ ≤ _ := by gcongr

end Multiflow.DoubleClique.IntegerReply
