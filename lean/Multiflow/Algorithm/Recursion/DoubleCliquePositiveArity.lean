import Multiflow.Model.TerminalMetrics.DoubleCliquePositivePadding
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalUnitRate
import Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates

/-! Every positive arity has an original-input quarter-grid solver and an
inner-Eulerian half-grid solver when the mixed unit algorithm is available
at arities at least three. The same physical edge IDs and capacities are
submitted through the padding. Its path and endpoint-table work is charged
before the original generator aggregation. -/
namespace Multiflow.DoubleClique.ClassifiedOriginal.PositiveArity
open AlgorithmArithmeticSparse GeneratorAssembly GeneratorUnitRate Island PositivePadding
open private row_volume from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
variable {n m : ℕ}

abbrev Large := ∀ {a b : ℕ},3≤a → 3≤b → UnitMethod a b

def Positive (backend : Large) : Prop :=
  ∀ {a b} (ha : 3≤a) (hb : 3≤b) G c norm,∀ z∈(backend ha hb G c norm).value.val,0<z.2

def Bounded (backend : Large) (C e : ℕ) : Prop :=
  ∀ {a b} (ha : 3≤a) (hb : 3≤b), UnitBound (backend ha hb) C e

private def table (H : Network n m) : {J : Network n m // J=H} := by
  let pairs := Vector.ofFn H.edge
  let slots (i : Fin H.nE) := pairs[i.val]
  let roots := Vector.ofFn (fun i : Fin (n+m) => H.terminal (finSumFinEquiv.symm i))
  let site (t : Terminal n m) := roots[(finSumFinEquiv t).val]
  have es : slots=H.edge := by funext j;simp [slots,pairs]
  have ts : site=H.terminal := by funext t;simp [site,roots]
  let J : Network n m := {H with edge:=slots,terminal:=site,terminal_injective:=ts.symm ▸ H.terminal_injective}
  exact ⟨J,by simp only [J,es,ts]⟩

private def atCopy (solve : UnitMethod n m) (H J : Network n m) (same : J=H) :
    (d : Fin H.nE→ℕ) → UnitFour H d → Work (ForkGridPhase.Answer H d 2) := same ▸ solve J

private theorem atCopy_eq (solve : UnitMethod n m) (H J : Network n m) (same : J=H) :
    atCopy solve H J same=solve H := by subst J;rfl

private def indexed (solve : UnitMethod n m) (H : Network n m) :=
  let input := table H
  atCopy solve H input.val input.property

private theorem indexed_eq (solve : UnitMethod n m) (H : Network n m) : indexed solve H=solve H :=
  atCopy_eq .. 

/-- Wide inputs enter the existing algorithm directly. The exceptional
positive arities add two isolated vertices of each color and materialize
one immutable table of padded endpoints and terminal names. -/
def unit (hn : 0<n) (hm : 0<m) (backend : Large) : UnitMethod n m := fun G d norm => by
  if h : 3≤n ∧ 3≤m then exact backend h.1 h.2 G d norm
  else
    let D := raise hn hm G
    let H := D.toPadding.network
    let solve := backend (by omega : 3≤m+2) (by omega : 3≤n+2)
    let out := indexed solve H d (D.normal d norm)
    let rows := out.value.val
    let seen := rows.length+(rows.map (fun z => z.1.steps.length)).sum
    exact ⟨D.answer d out.value,out.ops+128*dimension G+16*seen⟩

def coefficient (C e : ℕ) := 375*4^e*C+512

private theorem widened (C e x : ℕ) (pos : 0<x) :
    unitRate C e (x+4)≤unitRate (375*4^e*C) e x := by
  let L := 1+Nat.clog 2 x
  have size : x+4≤5*x := by omega
  have sq : (x+4).sqrt+1≤3*(x.sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    calc x+4 ≤ 9*x := by omega
         _ < 9*(x.sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' x) (by decide)
         _ = _ := by ring
  have log : Nat.clog 2 (x+4)≤3+Nat.clog 2 x := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
    rw [pow_add]
    exact (show x+4≤8*x by omega).trans (Nat.mul_le_mul_left 8 (Nat.le_pow_clog (by decide) x))
  have lg : 1+Nat.clog 2 (x+4)≤4*L := by dsimp [L];omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_left size 3)) sq)
    (Nat.pow_le_pow_left lg e)).trans_eq (by unfold unitRate;rw [mul_pow 4 L e,mul_pow 5 x 3];dsimp [L];ring)

private theorem add_setup (C e x : ℕ) (pos : 0<x) :
    unitRate (375*4^e*C) e x+192*x≤unitRate (coefficient C e) e x := by
  let f := x^3*(x.sqrt+1)*(1+Nat.clog 2 x)^e
  have cube : x≤x^3 := by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤3)
  have floor : x≤f := cube.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0<1+Nat.clog 2 x) e)))
  have h := Nat.mul_le_mul (show 192≤512 by decide) floor
  change _≤(375*4^e*C+512)*x^3*(x.sqrt+1)*(1+Nat.clog 2 x)^e
  rw [show (375*4^e*C+512)*x^3*(x.sqrt+1)*(1+Nat.clog 2 x)^e=(375*4^e*C)*f+512*f by dsimp [f];ring]
  exact Nat.add_le_add (le_of_eq (by unfold unitRate;dsimp [f];ring)) h

theorem unit_work (hn : 0<n) (hm : 0<m) (backend : Large) {C e : ℕ}
    (bound : Bounded backend C e) (positive : Positive backend) :
    UnitBound (unit hn hm backend) (coefficient C e) e := by
  intro G d norm
  let x := dimension G
  have pos : 0<x := by dsimp [x,GeneratorUnitRate.dimension];omega
  by_cases h : 3≤n ∧ 3≤m
  · simp only [unit,dif_pos h]
    apply (bound h.1 h.2 G d norm).trans
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    have P : 0<375*4^e := by positivity
    exact (Nat.le_mul_of_pos_left C P).trans (Nat.le_add_right _ _)
  · let D := raise hn hm G
    let H := D.toPadding.network
    let solve := backend (by omega : 3≤m+2) (by omega : 3≤n+2)
    let normal := D.normal d norm
    let out := solve H d normal
    have realSize : dimension H=x+4 := by
      change 1+D.size+11*G.nE=(1+G.nV+11*G.nE)+4
      rw [raise_size];omega
    have cost := bound (by omega : 3≤m+2) (by omega : 3≤n+2) H d normal
    change out.ops≤unitRate C e (dimension H) at cost
    rw [realSize] at cost
    have vol := row_volume (by decide : 0<2) out.value.val
      (positive (by omega : 3≤m+2) (by omega : 3≤n+2) H d normal) normal.1 out.value.property.1
    have es : H.nE≤x := by change G.nE≤1+G.nV+11*G.nE;omega
    have prep : 128*x+16*(out.value.val.length+(out.value.val.map (fun z => z.1.steps.length)).sum)≤192*x := by omega
    simp only [unit,dif_neg h,indexed_eq]
    change out.ops+128*x+16*(out.value.val.length+(out.value.val.map (fun z => z.1.steps.length)).sum)≤_
    rw [Nat.add_assoc]
    exact (Nat.add_le_add (cost.trans (widened C e x pos)) prep).trans (add_setup C e x pos)

def euler (hn : 0<n) (hm : 0<m) (backend : Large) (G : Network n m) (c : Fin G.nE→ℕ)
    (eu : InnerEuler G c) : Report G c 2 := eulerWith (unit hn hm backend) G c eu

def general (hn : 0<n) (hm : 0<m) (backend : Large) (G : Network n m) (c : Fin G.nE→ℕ) : Report G c 4 :=
  generalWith (unit hn hm backend) G c

theorem euler_work (hn : 0<n) (hm : 0<m) (backend : Large) {C e : ℕ}
    (bound : Bounded backend C e) (positive : Positive backend) (G : Network n m) (c : Fin G.nE→ℕ)
    (eu : InnerEuler G c) : (euler hn hm backend G c eu).toCharges.ops≤totalBudget (coefficient C e) e G :=
  eulerWith_total hn hm _ (unit_work hn hm backend bound positive) G c eu

theorem general_work (hn : 0<n) (hm : 0<m) (backend : Large) {C e : ℕ}
    (bound : Bounded backend C e) (positive : Positive backend) (G : Network n m) (c : Fin G.nE→ℕ) :
    (general hn hm backend G c).toCharges.ops≤totalBudget (coefficient C e) e G :=
  generalWith_total hn hm _ (unit_work hn hm backend bound positive) G c

end Multiflow.DoubleClique.ClassifiedOriginal.PositiveArity
