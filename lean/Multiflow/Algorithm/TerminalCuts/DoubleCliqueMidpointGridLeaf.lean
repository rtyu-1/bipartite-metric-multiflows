import Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledCountRead
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointQuery
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquareWork
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedReduction
import Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase

/-! An accepted constant midpoint is solved on four terminal banks. The
square elimination uses the cached optimum and scalar pairing probes. Each
output row is read back along its original edge IDs and its integral weight
is converted to half-grid units. -/
namespace Multiflow.DoubleClique.Island.MidpointGridLeaf
open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing EdgePriceQuery NoSleeves TwoSide.SmallPartDriver
open private square_metric from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
open private EvenFour reduce_total initial_value from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartComplete
variable {n m : ℕ}

section TwoPole
variable {r : Nat} [NeZero r]

private abbrev scalar (H : Network 2 r) := BoundedQuery.value (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r))

abbrev Four (H : Network 2 r) (d : Fin H.nE → Nat) :=
  ∀ v, Ordinary H v → degree H d v ≤ 4

private def squareSmall (Q : Network 2 r) (d : Fin Q.nE → ℕ) (unit : ∀ e,d e ≤ 1)
    (eu : InnerEuler Q d) (four : Four Q d) (base : Nat) (same : scalar Q d = base) :
    Work (ForkGridPhase.Answer Q d 1) := by
  let roads := initial Q d
  have even : EvenFour roads := by
    intro v h
    obtain ⟨k,hk⟩ := initial_parity d unit v
    obtain ⟨j,hj⟩ := eu v h
    change portCount v roads + 2*k = degree Q d v at hk
    have bound := four v h
    exact ⟨by omega,⟨j-k,by omega⟩⟩
  have result := reduce_total (Nat.pos_of_ne_zero (NeZero.ne r)) scalar
    (fun H => BoundedQuery.exact_value (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r))) base
    (List.finRange Q.nV) roads (initial_ready d) even
    ((initial_value scalar (fun H => BoundedQuery.exact_value (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r))) d unit).trans same)
  let work := MidpointSquareWork.solve Q d base
  refine ⟨?_,work.ops⟩
  have agrees : work.value = reduce scalar base (List.finRange Q.nV) roads := MidpointSquareWork.result _ _ _
  match hr : work.value with
  | none => exact False.elim (by obtain ⟨_,found,_⟩ := result; rw [←agrees,hr] at found; contradiction)
  | some ps =>
    refine ⟨ps,(RawPaths.checkCapacity_sound _ _ _ (original_capacity scalar base d (agrees.symm.trans hr))).1,?_⟩
    intro F feas
    obtain ⟨out,found,score⟩ := result
    rw [←agrees,hr] at found
    obtain rfl := Option.some.inj found
    have upper := (BoundedQuery.physical_optimum (G:=Q) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) d).2 F feas
    change 2 * value F ≤ (scalar Q d : ℝ) at upper
    rw [same, ←score,Nat.cast_mul,Nat.cast_ofNat] at upper
    rw [RawPaths.value_interpret]
    norm_num
    linarith

def square (Q : Network 2 r) (d : Fin Q.nE → ℕ) (unit : ∀ e,d e ≤ 1)
    (eu : InnerEuler Q d) (base : Nat) (same : scalar Q d = base) : Work (ForkGridPhase.Answer Q d 1) :=
  if h : Four Q d then squareSmall Q d unit eu h base same
  else
    let H := BoundedReduction.child d eu
    let b := BoundedReduction.capacity d eu
    let normal := BoundedReduction.child_normal eu
    let price := BoundedQuery.scalarReport (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) b
    let out := squareSmall H b normal.1 (fun v o => by rw [normal.2 v o]; decide)
      (fun v o => (normal.2 v o).le) price.value rfl
    ⟨⟨BoundedReduction.project eu out.value.val,BoundedReduction.project_opt eu out.value.val out.value.property⟩,
      price.ops+out.ops⟩

end TwoPole

private def rows (G : Network n m) (tag : Terminal n m → Terminal 2 2)
    (qs : Counts (Pooling.network G tag)) : Counts G :=
  qs.map fun z => ((Pooling.readRoute G tag z.1).val,2*z.2)

private theorem rows_load (G : Network n m) (tag : Terminal n m → Terminal 2 2)
    (qs : Counts (Pooling.network G tag)) (e : Fin G.nE) :
    load (interpret 2 (rows G tag qs)) e = load (interpret 1 qs) e := by
  induction qs with
  | nil => rfl
  | cons z zs ih =>
    simp only [rows,interpret,load,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Pooling.readRoute_uses]
    split <;> push_cast <;> ring

private theorem rows_value (G : Network n m) (tag : Terminal n m → Terminal 2 2)
    (metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t)
    (qs : Counts (Pooling.network G tag)) :
    value (interpret 2 (rows G tag qs)) = value (interpret 1 qs) := by
  induction qs with
  | nil => rfl
  | cons z zs ih =>
    let s := Pooling.readRoute G tag z.1
    have src := s.property.1
    have dst := s.property.2.1
    have diff : tag s.val.src ≠ tag s.val.dst := by rw [src,dst]; exact z.1.distinct
    have distEq := metric _ _ diff
    rw [src,dst] at distEq
    simp only [rows,interpret,value,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,←distEq]
    push_cast
    ring

/-- Solve an accepted midpoint directly on the physical parent graph. -/
def measured {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (base : Nat) (cert : ∀ F, Optimal G c F → (base:ℝ)=2*value F)
    (nd : NoDirect c) (hit : MidpointQuery.accepts G c ⟨0,hn⟩ ⟨0,hm⟩ base=true) :
    Work (ForkGridPhase.Answer G c 2) := by
  let a₀ : Fin n := ⟨0,hn⟩
  let b₀ : Fin m := ⟨0,hm⟩
  let tag := MidpointQuery.bankTag G c a₀ b₀
  let Q := Pooling.network G tag
  let original := BoundedQuery.value (G:=G) hn hm
  have originalEq : original c = base := by
    obtain ⟨F,opt,eq⟩ := (BoundedQuery.physical_optimum (G:=G) hn hm c).1
    exact_mod_cast eq.trans (cert F opt).symm
  have accepted : MidpointQuery.accepts G c a₀ b₀ (original c) = true := originalEq.symm ▸ hit
  have lift := MidpointQuery.lift_pooled_optimum original (BoundedQuery.exact_value hn hm)
    c nd a₀ b₀ accepted (pinned_minmax G hn hm)
  have squareEq : scalar Q c = base := by
    obtain ⟨J,opt,eq⟩ := (BoundedQuery.physical_optimum (G:=Q) (by decide) (by decide) c).1
    obtain ⟨F,good,val,_,_⟩ := lift J opt
    have price : (scalar Q c : ℝ) = (base : ℝ) := by rw [eq,←val,←cert F good]
    exact_mod_cast price
  let out := square Q c unit (Pooling.innerEuler G tag c eu) base squareEq
  have metric : ∀ s t,tag s ≠ tag t → dist (tag s) (tag t) = dist s t :=
    square_metric _ _
  refine ⟨?_,out.ops⟩
  refine ⟨rows G tag out.value.val,⟨nonneg_interpret _ _,fun e => ?_⟩,fun J feas => ?_⟩
  · rw [rows_load]
    exact out.value.property.1.2 e
  · obtain ⟨F,good,val,_,_⟩ := lift _ out.value.property
    rw [rows_value G tag metric,←val]
    exact good.2 J feas

/-- The physical rows of the metered midpoint solve. -/
def solve {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (base : Nat) (cert : ∀ F, Optimal G c F → (base:ℝ)=2*value F)
    (nd : NoDirect c) (hit : MidpointQuery.accepts G c ⟨0,hn⟩ ⟨0,hm⟩ base=true) :
    ForkGridPhase.Answer G c 2 := (measured hn hm c unit eu base cert nd hit).value

/-- At ordinary degree at most four the original cached value suffices.
The bound includes the scalar work of every failed and successful pairing. -/
theorem scalarOps_bound {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (unit : ∀ e,c e≤1) (eu : InnerEuler G c) (base : Nat)
    (cert : ∀ F, Optimal G c F → (base:ℝ)=2*value F) (nd : NoDirect c)
    (hit : MidpointQuery.accepts G c ⟨0,hn⟩ ⟨0,hm⟩ base=true)
    (four : ∀ v, (∀ t, v ≠ G.terminal t) → degree G c v ≤ 4) :
    let Q := Pooling.network G (MidpointQuery.bankTag G c ⟨0,hn⟩ ⟨0,hm⟩)
    let S := 1+3*Q.nV+Q.nE
    (measured hn hm c unit eu base cert nd hit).ops ≤
      Q.nV*(3*(PersistentCost.query S * ForkPhaseSchedule.multiplier S)) := by
  let tag := MidpointQuery.bankTag G c ⟨0,hn⟩ ⟨0,hm⟩
  have degreeBound : Four (Pooling.network G tag) c :=
    Pooling.ordinary_degrees G tag c (fun d => d≤4) (by decide) four
  dsimp only [tag] at degreeBound
  simp only [measured,square,dif_pos degreeBound,squareSmall]
  exact MidpointSquareWork.scalarOps_bound _ _ _

/-- Test the cached objective, forcing the alternative only when this
physical network has no accepted midpoint branch. -/
def orElse {G : Network n m} (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (unit : ∀ e,c e≤1) (eu : InnerEuler G c) (base : Nat)
    (cert : ∀ F, Optimal G c F → (base:ℝ)=2*value F)
    (fallback : Unit → ForkGridPhase.Answer G c 2) : ForkGridPhase.Answer G c 2 :=
  if hit : MidpointQuery.accepts G c ⟨0,hn⟩ ⟨0,hm⟩ base=true then
    if nd : ∀ e s t, (G.edge e = (G.terminal s,G.terminal t) ∨
        G.edge e = (G.terminal t,G.terminal s)) → c e=0 then
      solve hn hm c unit eu base cert nd hit
    else fallback ()
  else fallback ()

/-- Test the cached objective before dispatching the terminal state. -/
def wrap (hn : 2≤n) (hm : 2≤m) (otherwise : TagGridPhase.Leaf hn hm 2) : TagGridPhase.Leaf hn hm 2 :=
  fun o unit eu base cost closed failed =>
    orElse (by omega) (by omega) o.capacity unit eu base cost
      (fun _ => otherwise o unit eu base cost closed failed)

end Multiflow.DoubleClique.Island.MidpointGridLeaf
