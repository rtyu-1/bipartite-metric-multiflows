import Multiflow.Complexity.Registers.DoubleCliqueConePivotExecution
import Multiflow.Complexity.Registers.DoubleCliqueConeMultiplierExecution

/-! The chronological frame sequence of the physical cone descent, including
its unimodular terminal frame. Each active frame uses the actual multiplier,
selected pivot and child coordinates, on both descent and return. -/
namespace Multiflow.DoubleClique.RoundedConeExecution

open CapacityRays CapacityDecompositionBits InputPolynomial
open Multiflow.Algorithm.ArithmeticCone hiding descend
open Multiflow.AlgorithmArithmeticCG (Fits)
open private descend from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeRun
open private nextPoint liftValues from Multiflow.Optimization.SupportReduction.DoubleCliqueConeInputRegisters
open private cast_fits modulus_le from Multiflow.Complexity.Registers.DoubleCliqueCapacityDecompositionBits
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {p n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

structure State (p : ℕ) where
  f : Frame p
  b : Coords p
  nn : ∀ j, 0≤b j
  pool : ShortPool.Pool f

def State.next (v : State p) (large : 1<v.f.d) : State p :=
  let s := ShortCone.step v.f large v.pool v.b
  let b := nextPoint s
  have nn (j) : 0≤b j := by
    simpa only [b,nextPoint,Fin.getElem_fin,Vector.getElem_ofFn] using
      next_nonneg v.b s.W s.i v.f.d v.nn s.live s.minimal j
  ⟨s.frame,b,nn,s.pool⟩

def frames (v : State p) : List (State p) :=
  if large : 1<v.f.d then v :: frames (v.next large) else [v]
termination_by v.f.d
decreasing_by exact (ShortCone.step v.f _ v.pool v.b).smaller

def root (S : Start G c l p) : State p := ⟨S.f,S.b,S.nn,ShortPool.start S.f⟩

theorem visits (S : Start G c l p) (v : State p) (inPath : Visit S v.f v.b v.pool) :
    ∀i∈frames v, Visit S i.f i.b i.pool := by
  rw [frames]
  split
  · rename_i large
    intro i hi
    rcases List.mem_cons.mp hi with rfl|tail
    · exact inPath
    · exact visits S (v.next large) (.child inPath large _ rfl) i tail
  · simpa using inPath
termination_by v.f.d
decreasing_by exact (ShortCone.step v.f _ v.pool v.b).smaller

theorem frame_count (v : State p) :
    (frames v).length=(descend v.f v.b v.nn v.pool).pivots+1 := by
  rw [frames]
  by_cases large : 1<v.f.d
  · conv_rhs => rw [descend,dif_neg (by omega : v.f.d≠1)]
    rw [dif_pos large,List.length_cons,frame_count (v.next large)]
    rfl
  · have pos := v.f.positive
    rw [dif_neg large,descend,dif_pos (by omega : v.f.d=1)]
    rfl
termination_by v.f.d
decreasing_by exact (ShortCone.step v.f _ v.pool v.b).smaller

/-- The selected ratios, products and updated coordinates at one descent. -/
private def down (v : State p) (large : 1<v.f.d) (j : Fin p) :=
  let s := ShortCone.step v.f large v.pool v.b
  let q := v.b s.i/(s.W s.i:ℚ)
  [q,if j=s.i then (v.f.d:ℚ)*q else (s.W j:ℚ)*q,
     nextCoords v.b s.W s.i v.f.d j]

private def baseReads (v : State p) : List ℚ :=
  [0,1,(v.f.d:ℚ)] ++ (List.finRange p).map v.b

def entryReads (v : State p) : List ℚ :=
  if large : 1<v.f.d then
    let s := ShortCone.step v.f large v.pool v.b
    baseReads v ++ (List.finRange p).map (fun j => (s.W j:ℚ)) ++
      (ConePivotExecution.frameScan v.f v.b v.pool large).events.flatMap ConePivotExecution.Event.registers ++
      ConeMultiplierExecution.pivotRegisters v.f v.pool large ++ (List.finRange p).flatMap (down v large)
  else baseReads v

def returnReads (v : State p) : List ℚ :=
  if large : 1<v.f.d then
    let s := ShortCone.step v.f large v.pool v.b
    let js := List.finRange p
    js.flatMap fun i => js.flatMap fun j => liftValues s i j (v.next large).nn
  else []

def registers (v : State p) : List ℚ := entryReads v ++ returnReads v

/-- Frame returns occur after the child. Repeated coordinate reads and constants
are retained so that operands as well as arithmetic results can be bounded. -/
def depthFirst (v : State p) : List ℚ :=
  if large : 1<v.f.d then entryReads v ++ depthFirst (v.next large) ++ returnReads v
  else entryReads v
termination_by v.f.d
decreasing_by exact (ShortCone.step v.f _ v.pool v.b).smaller

theorem source (v : State p) : ∀x∈depthFirst v, ∃i∈frames v, x∈registers i := by
  rw [depthFirst,frames]
  by_cases large : 1<v.f.d
  · simp only [dif_pos large,List.mem_append]
    intro x h
    rcases h with (enter|rec)|exit
    · exact ⟨v,List.mem_cons_self,List.mem_append_left _ enter⟩
    · obtain ⟨i,hi,hq⟩ := source (v.next large) x rec
      exact ⟨i,List.mem_cons_of_mem _ hi,hq⟩
    · exact ⟨v,List.mem_cons_self,List.mem_append_right _ exit⟩
  · simp only [dif_neg large,List.mem_singleton]
    exact fun x h => ⟨v,rfl,List.mem_append_left _ h⟩
termination_by v.f.d
decreasing_by exact (ShortCone.step v.f _ v.pool v.b).smaller

theorem per_frame (S : Start G c l p) (v : State p) (visit : Visit S v.f v.b v.pool)
    {B H W : ℕ} (cap : ∀ e, c e≤2^B) (height : S.f.d≤2^H)
    (room : B+H+H+1≤W)
    (pivots : ∀ large : 1<v.f.d, ∀x, ConeInputRegisters.Value v.f v.b v.pool large x → numdenWidth x≤W) :
    ∀x∈registers v, numdenWidth x≤W := by
  have modulus := (modulus_le S visit).trans height
  have base : ∀ x ∈ [0,1,(v.f.d:ℚ)] ++ (List.finRange p).map v.b, numdenWidth x≤W := by
    intro x hx
    rcases List.mem_append.mp hx with head|tail
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at head
      rcases head with rfl|rfl|rfl
      · simpa [numdenWidth] using (show 1≤W by omega)
      · simpa [numdenWidth] using (show 1≤W by omega)
      · exact (fits_length (cast_fits modulus)).trans (by omega)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tail
      exact (fits_length (pivot_target S visit cap height j).2).trans (by omega)
  by_cases large : 1<v.f.d
  · let s := ShortCone.step v.f large v.pool v.b
    let pay := pivots large
    intro x mem
    simp only [registers,entryReads,returnReads,baseReads,dif_pos large,List.mem_append] at mem
    rcases mem with (((((old|weights)|scan)|est)|fwd)|back)
    · exact base x (List.mem_append.mpr old)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp weights
      exact (fits_length (cast_fits ((s.bounded j).trans modulus))).trans (by omega)
    · obtain ⟨op,seen,read⟩ := List.mem_flatMap.mp scan
      exact (ConePivotExecution.visited S visit large cap height op seen x read).trans room
    · exact pay x (.multiplier (ConeMultiplierExecution.pivot_observed _ _ large x est))
    · obtain ⟨j,_,read⟩ := List.mem_flatMap.mp fwd
      simp only [down,List.mem_cons,List.not_mem_nil,or_false] at read
      rcases read with rfl|rfl|rfl
      · exact pay _ (.ratio s.i)
      · by_cases eq : j=s.i
        · rw [if_pos eq]; exact pay _ .scale
        · rw [if_neg eq]; exact pay _ (.product j)
      · exact pay _ (.next j)
    · obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp back
      obtain ⟨j,_,hv⟩ := List.mem_flatMap.mp hs
      exact pay _ (.lift i j (v.next large).nn _ hv)
  · simpa only [registers,entryReads,returnReads,baseReads,dif_neg large,List.append_nil] using base

end Multiflow.DoubleClique.RoundedConeExecution
