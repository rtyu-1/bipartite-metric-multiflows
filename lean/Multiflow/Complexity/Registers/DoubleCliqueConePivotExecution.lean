import Multiflow.Optimization.SupportReduction.DoubleCliqueConeInputRegisters
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! A cone pivot scans coordinate ratios tail first. Each entry tests its
integer weight for zero. A positive weight also triggers division; a
previous candidate triggers a comparison, even if the new candidate loses.
The same trace yields the selected index, exact work and register bounds. -/
namespace Multiflow.DoubleClique.ConePivotExecution

open Multiflow.Algorithm.ArithmeticCone hiding descend
open CapacityRays CapacityDecompositionBits
open Multiflow.AlgorithmArithmeticCG (Fits)
open private descend from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeRun
open private weightedPiece from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeRun
open private cast_fits modulus_le from Multiflow.Complexity.Registers.DoubleCliqueCapacityDecompositionBits
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {p n m : ℕ} {G : Network n m}

inductive Event where
  | zeroTest (weight : ℕ)
  | divide (target : ℚ) (weight : ℕ)
  | compare (candidate incumbent : ℚ)

/-- Registers participating in the test or arithmetic, including the quotient. -/
def Event.registers : Event → List ℚ
  | .zeroTest w => [(w : ℚ),0]
  | .divide b w => [b,(w : ℚ),b/(w : ℚ)]
  | .compare v u => [v,u]

structure Run (p : ℕ) where
  winner : Option (Fin p × ℚ)
  events : List Event

def scan (b : Coords p) (w : Fin p → ℕ) : List (Fin p) → Run p
  | [] => ⟨none,[]⟩
  | j :: xs =>
    let rest := scan b w xs
    let t := w j
    if t=0 then ⟨rest.winner, rest.events ++ [.zeroTest t]⟩
    else
      let v := b j/(t:ℚ)
      match rest.winner with
      | none => ⟨some (j,v),rest.events ++ [.zeroTest t,.divide (b j) t]⟩
      | some (i,u) => ⟨if v≤u then some (j,v) else some (i,u),
          rest.events ++ [.zeroTest t,.divide (b j) t,.compare v u]⟩

/-- Erasing the trace gives both fields of the metered production scan. -/
theorem scan_spec (b : Coords p) (w : Fin p → ℕ) (xs : List (Fin p)) :
    (scan b w xs).winner = (best b w xs).candidate ∧
    (scan b w xs).events.length = (best b w xs).work := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons j xs ih =>
    by_cases zero : w j=0
    · simp [scan,best,zero,ih.1,ih.2]
    · cases incumbent : (best b w xs).candidate with
      | none => simp [scan,best,zero,ih.1,ih.2,incumbent]
      | some pair =>
        obtain ⟨i,u⟩ := pair
        simp [scan,best,zero,ih.1,ih.2,incumbent]

private theorem chosen (b : Coords p) (w : Fin p → ℕ) (live : ∃j,0<w j) :
    let s := scanPivot b w live
    let run := scan b w (List.finRange p)
    run.winner = some (s.val, b s.val/(w s.val:ℚ)) ∧ run.events.length = s.work := by
  dsimp only
  rw [(scan_spec ..).1, (scan_spec ..).2]
  let xs := List.finRange p
  cases eqn : (best b w xs).candidate with
  | none =>
    have bad := (best_spec b w xs).2
    rw [eqn] at bad
    obtain ⟨i,hi⟩ := live
    exact False.elim (hi.ne' (bad i (List.mem_finRange i)))
  | some v =>
    obtain ⟨i,u⟩ := v
    have good := (best_spec b w xs).2
    rw [eqn] at good
    have hu : u = b i/(w i:ℚ) := good.2.1
    simp only [xs] at eqn
    simp only [scanPivot]
    split <;> simp_all [xs]

/-- The scan performed by this very step, before forming its child basis. -/
def frameScan (f : Frame p) (b : Coords p) (P : ShortPool.Pool f) (large : 1<f.d) :=
  scan b (ShortCone.step f large P b).W (List.finRange p)

theorem frame_spec (f : Frame p) (b : Coords p) (P : ShortPool.Pool f) (large : 1<f.d) :
    let s := ShortCone.step f large P b
    let run := frameScan f b P large
    run.winner = some (s.i,b s.i/(s.W s.i:ℚ)) ∧
      run.events.length = (scanPivot b s.W ⟨s.i,s.live⟩).work := by
  let selected := P.select large
  let weights := ShortCone.weights selected.first selected.live
  exact chosen b weights.W weights.live

private theorem scan_all (b : Coords p) (w : Fin p → ℕ) (T : ℕ)
    (target : ∀ j, Fits T (b j)) (weight : ∀ j, Fits T (w j : ℚ))
    (ratio : ∀ j, Fits T (b j/(w j:ℚ))) (xs : List (Fin p)) :
    ∀ op ∈ (scan b w xs).events, ∀ z ∈ op.registers, Fits T z := by
  have zeroFit : Fits T (0:ℚ) := (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)
  have test (j : Fin p) : ∀ z ∈ (Event.zeroTest (w j)).registers, Fits T z := by
    simpa [Event.registers] using And.intro (weight j) zeroFit
  have division (j : Fin p) : ∀ z ∈ (Event.divide (b j) (w j)).registers, Fits T z := by
    simpa [Event.registers] using And.intro (target j) (And.intro (weight j) (ratio j))
  induction xs with
  | nil => simp [scan]
  | cons j xs ih =>
    intro op hit
    by_cases zero : w j=0
    · simp only [scan, if_pos zero, List.mem_append, List.mem_singleton] at hit
      rcases hit with earlier | rfl
      · exact ih op earlier
      · exact test j
    · cases win : (scan b w xs).winner with
      | none =>
        simp only [scan,if_neg zero,win,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with earlier | rfl | rfl
        · exact ih op earlier
        · exact test j
        · exact division j
      | some pair =>
        obtain ⟨i,u⟩ := pair
        have eqn := (scan_spec b w xs).1.symm.trans win
        have minimal := (best_spec b w xs).2
        rw [eqn] at minimal
        have old : Fits T u := by
          rw [minimal.2.1]
          exact ratio i
        simp only [scan,if_neg zero,win,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with earlier | rfl | rfl | rfl
        · exact ih op earlier
        · exact test j
        · exact division j
        · simpa [Event.registers] using And.intro (ratio j) old

/-- All temporary ratios and both comparison operands at any reached
basis, including the losing candidate of a comparison. -/
theorem visited {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
    (S : Start G c l p) {f b P} (visit : Visit S f b P) (large : 1<f.d)
    {B H : ℕ} (cap : ∀ e,c e≤2^B) (height : S.f.d≤2^H) :
    ∀ op ∈ (frameScan f b P large).events, ∀ z ∈ op.registers,
      InputPolynomial.numdenWidth z ≤ B+H+H+1 := by
  let s := ShortCone.step f large P b
  have bound := scan_all b s.W (B+H+H)
    (fun j => (pivot_target S visit cap height j).2.widen (by omega))
    (fun j => (cast_fits ((s.bounded j).trans ((modulus_le S visit).trans height))).widen (by omega))
    (fun j => (pivot_target_arithmetic S visit cap height large j).1) (List.finRange p)
  intro op hit z hz
  exact fits_length (bound op hit z hz)

private theorem capacity_bound (c d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) :
    ∀ e, d e≤2^((Finset.univ.sup c).size+1) := by
  let B := (Finset.univ.sup c).size+1
  intro e
  change d e≤2^B
  have base : c e≤2^(Finset.univ.sup c).size :=
    (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
  rcases mode with rfl | rfl
  · exact base.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · dsimp only [B]
    rw [StrongSparseSpectrum.doubledTable_eq,pow_succ,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 base

/-- Apply the scan to the cone formed from the actual solver certificate.
The graph term is the bit bound for the initial determinant; doubling the
capacities costs just one extra input bit. -/
theorem original (hn : 0<n) (hm : 0<m) (G : Network n m) (c d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) (even : InnerEuler G d) :
    let cert := RoundedOriginalSolver.certificate hn hm d
    let a := initial G cert.val
    let ok := check_initial G d cert.val cert.property
    let S := (SparseCapacityReduction.prepareCone d even a ok).setup.value
    let H := G.nE*(1+Nat.clog 2 G.nE)
    ∀ {f b P}, Visit S f b P → ∀ large : 1<f.d, ∀ op ∈ (frameScan f b P large).events,
      ∀ z ∈ op.registers, InputPolynomial.numdenWidth z ≤ (Finset.univ.sup c).size+1+H+H+1 := by
  have cap := capacity_bound c d mode
  dsimp only
  intro f b P visit large
  exact visited _ visit large cap (CapacityReduction.frameReport_modulus d even _ _)

/-- The returned target belongs to an actual terminal visit, even when the
starting frame was already unimodular. -/
theorem terminal_visit {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ} (S : Start G c l p)
    {f b P} (visit : Visit S f b P) (nn : ∀j,0≤b j) :
    let out := descend f b nn P
    ∃ finalPool, Visit S out.frame out.b finalPool := by
  by_cases done : f.d=1
  · dsimp only
    rw [descend,dif_pos done]
    exact ⟨P,visit⟩
  · have large : 1<f.d := by have := f.positive; omega
    let s := ShortCone.step f large P b
    let next := fun j : Fin p => (Vector.ofFn (nextCoords b s.W s.i f.d))[j]
    have nonneg (j) : 0≤next j := by
      simpa only [next,Fin.getElem_fin,Vector.getElem_ofFn] using
        next_nonneg b s.W s.i f.d nn s.live s.minimal j
    have child : Visit S s.frame next s.pool := .child visit large s rfl
    dsimp only
    rw [descend,dif_neg done]
    exact terminal_visit S child nonneg
termination_by f.d
decreasing_by exact s.smaller

/-- The empty sequence of pivots returns its incoming target and the
identity matrix of ray coordinates. -/
theorem stop (f : Frame p) (b : Coords p) (P : ShortPool.Pool f)
    (nn : ∀j,0≤b j) (done : f.d=1) :
    let out := descend f b nn P
    out.b=b ∧ ∀ i j, out.rayCoords i j = if i=j then (1:ℚ) else 0 := by
  dsimp only
  rw [descend,dif_pos done]
  exact ⟨rfl,fun _ _ => rfl⟩

/-- At return, every output entry is the value written by lifting the
actual child entry. The three arithmetic results have the initial
determinant bound, separately from the child's stored coordinate. -/
theorem return_writes {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ} (S : Start G c l p)
    {f b P} (visit : Visit S f b P) (nn : ∀j,0≤b j) (large : 1<f.d)
    {H : ℕ} (height : S.f.d≤2^H) (i j : Fin p) :
    let s := ShortCone.step f large P b
    let next := fun k : Fin p => (Vector.ofFn (nextCoords b s.W s.i f.d))[k]
    ∀ childNN : ∀ k, 0≤next k,
      let child := descend s.frame next childNN s.pool
      let R := 4*p*H+H
      let t := child.rayCoords i s.i/(f.d:ℚ)
      let parent := (descend f b nn P).rayCoords i j
      parent = liftCoords (child.rayCoords i) s.W s.i f.d j ∧
        Fits H (f.d:ℚ) ∧ Fits H (s.W j:ℚ) ∧ Fits R (child.rayCoords i s.i) ∧
        Fits R (child.rayCoords i j) ∧ Fits R (if j=s.i then 0 else child.rayCoords i j) ∧
        Fits (R+H) t ∧ Fits (H+(R+H)) ((s.W j:ℚ)*t) ∧
        Fits (R+(H+(R+H))+1) parent := by
  dsimp only
  intro childNN
  constructor
  · rw [descend,dif_neg (show f.d≠1 by omega)]
    exact congrFun (congrFun (squareRead_values _) i) j
  obtain ⟨saved,quot,product,sum⟩ := ConeExchangeBits.return_registers S height visit large i j childNN
  have modulus := (modulus_le S visit).trans height
  let s := ShortCone.step f large P b
  have pivot := (ConeExchangeBits.return_registers S height visit large i s.i childNN).1
  refine ⟨cast_fits modulus,cast_fits ((s.bounded j).trans modulus),pivot,saved,?_,quot,product,?_⟩
  · by_cases same : j=(ShortCone.step f large P b).i
    · simp only [if_pos same]
      exact (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)
    · simpa only [if_neg same] using saved
  · rw [descend,dif_neg (show f.d≠1 by omega)]
    simpa only [squareRead_values] using sum

/-- The column reader tests every index, before deciding to keep its piece.
The target value, zero operand and every returned ray coefficient have
bounds from the original input in either capacity mode. -/
theorem original_readout (hn : 0<n) (hm : 0<m) (G : Network n m) (c d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) (even : InnerEuler G d) :
    let cert := RoundedOriginalSolver.certificate hn hm d
    let a := initial G cert.val
    let S := (SparseCapacityReduction.prepareCone d even a (check_initial G d cert.val cert.property)).setup.value
    let H := G.nE*(1+Nat.clog 2 G.nE)
    let B := (Finset.univ.sup c).size+1
    (∃ P, Visit S S.run.frame S.run.b P) ∧ ∀ i,
      (weightedPiece S S.run rfl i).isSome = decide (0 < S.run.b i) ∧
      InputPolynomial.numdenWidth 0 ≤ B+H+1 ∧ InputPolynomial.numdenWidth (S.run.b i) ≤ B+H+1 ∧
      ∀ j, InputPolynomial.numdenWidth (S.run.rayCoords i j) ≤ 4*G.nE*H+H+1 := by
  let cert := RoundedOriginalSolver.certificate hn hm d
  let a := initial G cert.val
  let ok := check_initial G d cert.val cert.property
  let S := (SparseCapacityReduction.prepareCone d even a ok).setup.value
  have height := CapacityReduction.frameReport_modulus d even a ok
  obtain ⟨P,finalVisit⟩ := terminal_visit S (Visit.initial (S:=S)) S.nn
  refine ⟨⟨P,finalVisit⟩,?_⟩
  intro i
  have zero := fits_length (show Fits 0 (0:ℚ) by norm_num [Fits])
  refine ⟨?_,zero.trans (by omega),
    fits_length (pivot_target S finalVisit (capacity_bound c d mode) height i).2,
    fun j => fits_length (ray_coordinate S height i j)⟩
  change (weightedPiece S S.run rfl i).isSome = decide (0<S.run.b i)
  by_cases positive : 0<S.run.b i <;> simp [weightedPiece,positive]

end Multiflow.DoubleClique.ConePivotExecution
