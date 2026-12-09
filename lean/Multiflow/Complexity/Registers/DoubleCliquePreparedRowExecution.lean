import Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! Rational constants and subtractions actually used to materialize the
oriented sparse rows. The two orientations are both present, including
when their endpoint slots coincide. -/
namespace Multiflow.DoubleClique.PreparedRowExecution
open OptimizedPricing SparseNewton Prepared
open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticCG (Fits)
open InputPolynomial (numdenWidth)
open private arc from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
variable {n m : ℕ}

inductive Entry where
  | box (rhs : ℚ)
  | arc (head tail : ℚ)

def Entry.rhs : Entry → ℚ
  | .box q => q
  | .arc head tail => head-tail

def Entry.registers : Entry → List ℚ
  | .box q => [q]
  | .arc head tail => [head,tail,head-tail]

private def slot (i : Coordinate n m) (tag : Option (Terminal n m)) : ℚ :=
  match tag with
  | some t => terminalValue i t
  | none => -4

private def oriented (G : Network n m) (i : Coordinate n m) (u v : Fin G.nV) : Entry :=
  .arc (slot i (owners G)[v.val]) (slot i (owners G)[u.val])

private theorem rhs_value (G : Network n m) (i : Coordinate n m) (e : Fin G.nE) (u v : Fin G.nV) :
    (oriented G i u v).rhs = (arc G (owners G) i e u v).rhs := by
  unfold oriented Entry.rhs arc slot
  dsimp only
  cases h : (owners G)[u.val] <;> cases k : (owners G)[v.val] <;> simp only [h,k]

private theorem slot_fits (i : Coordinate n m) (t : Option (Terminal n m)) : Fits 2 (slot i t) := by
  cases t with
  | none => norm_num [slot,Fits]
  | some t =>
    have pin := terminalValue_bound i t
    have b : |terminalValue i t|≤4 := abs_le.mpr ⟨by omega,by omega⟩
    simpa [slot,Fits] using b

private theorem entry_bound (G : Network n m) (i : Coordinate n m) (u v : Fin G.nV) :
    ∀ x∈(oriented G i u v).registers, numdenWidth x≤6 := by
  let head := slot i (owners G)[v.val]
  let tail := slot i (owners G)[u.val]
  have a : Fits 2 head := slot_fits .. 
  have b : Fits 2 tail := slot_fits ..
  have d : Fits 5 (head-tail) := by
    simpa only [sub_eq_add_neg] using Fits.addends a (Fits.opposite b)
  intro x hx
  change x∈[head,tail,head-tail] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  exacts [(fits_length a).trans (by decide),(fits_length b).trans (by decide),fits_length d]

def entries (G : Network n m) : List Entry :=
  ((List.finRange (k n m)).flatMap fun j =>
    (List.finRange G.nE).flatMap fun e =>
      let (u,v) := G.edge e
      [oriented G (number.symm j) u v,oriented G (number.symm j) v u]) ++
  (List.finRange (dim G)).flatMap fun _ => [.box 0,.box (-8)]

theorem compiled (G : Network n m) :
    (entries G).map Entry.rhs = (Prepared.compile G).value.map Constraint.rhs := by
  simp only [entries,Prepared.compile,List.map_append,List.map_flatMap]
  congr 1
  apply congrArg₂ List.flatMap _ rfl
  funext j
  apply congrArg₂ List.flatMap _ rfl
  funext e
  rcases h : G.edge e with ⟨u,v⟩
  simp only [h,List.map_cons,List.map_nil]
  rw [rhs_value G _ e u v,rhs_value G _ e v u]

theorem registers (G : Network n m) :
    ∀ row∈entries G, ∀ x∈row.registers, numdenWidth x≤6 := by
  intro row mem
  rcases List.mem_append.mp mem with geom|box
  · obtain ⟨j,_,es⟩ := List.mem_flatMap.mp geom
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp es
    rcases h : G.edge e with ⟨u,v⟩
    rw [h] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> apply entry_bound
  · obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp box
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> intro x hx <;> obtain rfl := List.mem_singleton.mp hx
    · exact fits_length (show Fits 5 (0 : ℚ) by norm_num [Fits])
    · exact fits_length (show Fits 5 (-8 : ℚ) by norm_num [Fits])

/-- The seed and Newton rounds can read the uncompiled row representation.
The emitted RHS vector is the same in either representation. -/
theorem solver_rows (G : Network n m) :
    (entries G).map Entry.rhs = (rows G).map Constraint.rhs :=
  (compiled G).trans (congrArg (List.map Constraint.rhs) (compile_rows G))

/-- Every subtotal while computing the uncached physical pin contains
at most one terminal contribution, including the empty subtotal. -/
theorem pin_registers (G : Network n m) (i : Coordinate n m) (v : Fin G.nV)
    (s : Finset (Terminal n m)) :
    |∑ t ∈ s, (if G.terminal t = v then terminalValue i t else 0)| ≤ 1 := by
  by_cases h : ∃ t ∈ s, G.terminal t=v
  · obtain ⟨t,ht,rfl⟩ := h
    simp only [G.terminal_injective.eq_iff]
    rw [Finset.sum_eq_single_of_mem t ht]
    · simpa using abs_le.mpr (terminalValue_bound i t)
    · intro b _ ne
      simp [ne]
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro t ht
      exact if_neg (fun eq => h ⟨t,ht,eq⟩)

theorem offset_value (G : Network n m) (i : Coordinate n m) (v : Fin G.nV) :
    slot i (owners G)[v.val] = offset G i v := by
  cases h : (owners G)[v.val] with
  | none => simp [slot,offset,fixed,(owner_none G v).mp h]
  | some t =>
    have pin := (owner_some G v t).mp h
    have fixedAt : fixed G v = true := by simp [fixed,show ∃ a,G.terminal a=v from ⟨t,pin⟩]
    simp only [slot,offset,fixedAt,if_true]
    rw [←pin,start_pin]

end Multiflow.DoubleClique.PreparedRowExecution
