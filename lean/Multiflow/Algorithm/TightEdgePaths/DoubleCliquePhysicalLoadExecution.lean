import Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
import Mathlib.Data.Nat.Size

/-! The integer part of a measured-basis slack row reads each route until
the first matching physical edge, then adds its units to the suffix load. -/
namespace Multiflow.DoubleClique.PhysicalLoadExecution

open RawPaths CapacityRays GeneratorAssembly
open private RawPriceProjection.scan RawPriceProjection.scan_spec from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
variable {n m : ℕ} {G : Network n m}

inductive Op where
  | edge (target current : ℕ)
  | add (term tail : ℕ)

def Op.registers : Op → List ℕ
  | .edge a b => [a,b]
  | .add a b => [a,b,a+b]

private def hit {k l : ℕ} (e : Fin k) : List (Fin k × Fin l) → Bool × List Op
  | [] => (false,[])
  | p::ps =>
    if p.1=e then (true,[.edge e.val p.1.val]) else
      let a := hit e ps
      (a.1,.edge e.val p.1.val::a.2)

private theorem hit_spec {k l : ℕ} (e : Fin k) (ps : List (Fin k × Fin l)) :
    (hit e ps).1=(RawPriceProjection.scan e ps).1 ∧
    (hit e ps).2.length=(RawPriceProjection.scan e ps).2 := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => by_cases h : p.1=e <;> simp [hit,RawPriceProjection.scan,h,ih.1,ih.2]

private theorem edge_bounds {k l : ℕ} (e : Fin k) (ps : List (Fin k × Fin l)) :
    ∀ op∈(hit e ps).2,∀ t∈op.registers,t<k := by
  induction ps with
  | nil => simp [hit]
  | cons p ps ih =>
    intro op hop
    by_cases h : p.1=e
    · simp only [hit,if_pos h,List.mem_singleton] at hop
      subst op
      simp [Op.registers]
    · simp only [hit,if_neg h,List.mem_cons] at hop
      rcases hop with rfl|rest
      · simp [Op.registers]
      · exact ih op rest

def run (e : Fin G.nE) : Counts G → ℕ × List Op
  | [] => (0,[])
  | (p,z)::ps =>
    let test := hit e p.steps
    let t := if test.1 then z else 0
    let tail := run e ps
    (t+tail.1,test.2++tail.2++[.add t tail.1])

private theorem uses (p : Route G) (e : Fin G.nE) : (hit e p.steps).1=p.uses e :=
  (hit_spec ..).1.trans (RawPriceProjection.scan_spec ..).1

theorem value (e : Fin G.nE) (ps : Counts G) : (run e ps).1=loadUnits ps e := by
  induction ps with
  | nil => rfl
  | cons z ps ih => rcases z with ⟨p,z⟩; simp only [run,uses,ih,loadUnits,List.map_cons,List.sum_cons]

theorem charge (e : Fin G.nE) (ps : Counts G) : (run e ps).2.length≤ps.length*(G.nE+1) := by
  induction ps with
  | nil => simp [run]
  | cons z ps ih =>
    rcases z with ⟨p,z⟩
    have len : p.steps.length≤G.nE := by simpa using (edges_nodup _ p.walksTo p.simple).length_le_card
    have test := (RawPriceProjection.scan_spec e p.steps).2.trans len
    simp only [run,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,(hit_spec ..).2,Nat.succ_mul]
    omega

/-- All native comparisons and additions for every returned slack-row load
on either original-capacity branch. -/
theorem registers (e : Fin G.nE) (ps : Counts G) (W : ℕ) (ids : ∀ i : Fin G.nE,i.val.size≤W)
    (rows : ∀ z∈ps,z.2.size≤W) (load : ∀ xs : Counts G, xs.Sublist ps → (loadUnits xs e).size≤W) :
    ∀ op∈(run e ps).2,∀ t∈op.registers,t.size≤W := by
  have all (xs : Counts G) (sub : xs.Sublist ps) : ∀ op∈(run e xs).2,∀ t∈op.registers,t.size≤W := by
    induction xs with
    | nil => simp [run]
    | cons z xs ih =>
      rcases z with ⟨p,z⟩
      have tail := (List.Sublist.cons (p,z) (List.Sublist.refl xs)).trans sub
      have total := load _ sub
      have rest := load _ tail
      have one := rows _ (sub.subset List.mem_cons_self)
      have term : (if p.uses e then z else 0).size≤W := by split <;> simp_all only [Nat.size_zero,Nat.zero_le]
      intro op hop t ht
      simp only [run,List.mem_append,List.mem_singleton] at hop
      rcases hop with (h|h)|rfl
      · exact ids ⟨t,edge_bounds e p.steps op h t ht⟩
      · exact ih tail op h t ht
      · simp only [Op.registers,uses,value,List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl|rfl|rfl
        · exact term
        · exact rest
        · simpa only [loadUnits,List.map_cons,List.sum_cons] using total
  exact all _ (.refl _)

end Multiflow.DoubleClique.PhysicalLoadExecution
