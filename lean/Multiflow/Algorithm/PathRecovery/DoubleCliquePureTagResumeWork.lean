import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagResume

/-! Scalar arithmetic in the resumed phase. Previously failed remote
vertices cost no scalar calls, including on the last unsuccessful scan. -/
namespace Multiflow.DoubleClique.Island.PureTagResume
open ForkPhaseWork ForkPhaseSchedule PersistentForkLoop PersistentCost
open private runWork runWork_spec LocalBound from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
open private solver scalar_le from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
variable {n m : ℕ} {G : Network n m}

def resumeWithWork (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (e : Fin G.nE)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) (base : ℕ) (rest : List (Fin G.nV)) :=
  let H := tagNetwork e red blue
  let d := cornerCapacity c e r
  runWork (solver hn hm) (base+4) ((∑ j,d j)+1) H d (queue G e rest)

/-- From the cached parent value and the two refreshed endpoints, count
only the scalar queries actually executed. Successful later splits each
contribute at most twelve extra probes. -/
theorem resume_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (e : Fin G.nE)
    (one : c e=1) (four : UnitFour G c) (red : Bool→Fin n) (blue : Bool→Fin m)
    (r : Bool) (base : ℕ) (rest : List (Fin G.nV)) :
    let H := tagNetwork e red blue
    let d := cornerCapacity c e r
    let s := ForkPhaseSchedule.size H d
    let out := resumeWithWork hn hm c e red blue r base rest
    out.value=resume hn hm c e red blue r base rest ∧
      out.ops ≤ (3*rest.length+6+12*out.value.edits.length)*(query s*multiplier s) := by
  let H := tagNetwork e red blue
  let d := cornerCapacity c e r
  let s := ForkPhaseSchedule.size H d
  let M := H.nE+∑ j,d j
  let vs := queue G e rest
  let F := solver hn hm
  let fuel := (∑ j,d j)+1
  have units := (unitFour_corner c e one red blue r four).1
  have within : Within H.nV M H d := ⟨le_rfl,le_rfl,units⟩
  have bound : LocalBound F H.nV M (query s*multiplier s) := by
    intro T z ok
    apply scalar_le hn hm T z ok.unit _ le_rfl
    have v := ok.vertices
    have edges := (Nat.le_add_right _ _).trans ok.slots
    let live := ∑ j : Fin H.nE,d j
    change T.nE ≤ H.nE+live at edges
    change 1+T.nV+T.nE ≤ 1+H.nV+H.nE+2*live
    omega
  obtain ⟨eq,ops⟩ := runWork_spec F (base+4) fuel H d vs within bound
  refine ⟨eq,?_⟩
  have count := run_count (values F) (base+4) fuel H d vs
  rw [←eq] at count
  have extra : 3*vs.length = 3*rest.length+6 := by simp only [vs,queue,List.length_cons];omega
  rw [extra] at count
  exact ops.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans count))

end Multiflow.DoubleClique.Island.PureTagResume
