import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeFastStep

/-! Price both tagged arms using the live shore capacity. A submitted
zero-weight row costs one input scan; path traversal and output copies are
charged only to the physical units they use. -/
namespace Multiflow.DoubleClique.Island.BridgeFastStep

open AlgorithmArithmeticSparse GeneratorAssembly BridgeRepair BridgePacketRead BridgeRouting CornerReadWork
open private copy_spec from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerCopyRead
open private rows_le from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
variable {n m : ℕ} {G : Network n m}

theorem childRead_work {e : Fin G.nE} {g : Bool} {t : Terminal n m}
    (d : Fin (child G (gateVertex e g) t).nE→ℕ) (ans : Table (child G (gateVertex e g) t) d)
    (tag : d ((0 : Fin 1).natAdd G.nE)=1) :
    let b := ∑j,d j
    childRead ans.val≤ans.val.length+(G.nV+2)*(2*b)+(4*G.nV+n+m+16)*(2*b+2)+4 := by
  let D := child G (gateVertex e g) t
  let ps := RawPaths.positiveCounts ans.val
  have ok : Optimal D d (interpret 2 ps) := RawPaths.positiveCounts_optimal ans.property
  have positive (z) (hz : z∈ps) : 0<z.2 := of_decide_eq_true (List.mem_filter.mp hz).2
  let P := CornerCopyRead.copies ps
  let j : Fin (G.nE+1) := (0 : Fin 1).natAdd G.nE
  let b := ∑i,d i
  have units (i : Fin D.nE) : RawPaths.loadUnits ps i≤2*d i := by
    have h := ok.1.2 i
    rw [RawPaths.load_interpret,div_le_iff₀ (by norm_num : 0<((2:ℕ):ℝ))] at h
    rw [Nat.mul_comm]
    exact_mod_cast h
  have steps : visits P≤2*b := by
    rw [visits_eq_load (by decide : 0<2),Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => units i)
  have nr := (copies_length P).trans steps
  have count := (rows_le ps positive).trans nr
  have edge : (P.filter (fun p => p.uses j)).length≤2 := by
    have h := ((copy_spec 2 (by decide) ps).2.1 j).le.trans (units j)
    simpa only [j,tag,Nat.mul_one] using h
  change ans.val.length+CornerReadWork.measureCounts ps j j≤_
  rw [CornerReadWork.measureCounts_eq]
  unfold CornerReadWork.measure
  change ans.val.length+(ps.length+(G.nV+1)*P.length+(4*G.nV+n+m+16)*(visits P+min _ _)+_+_)≤_
  rw [min_self]
  have a := Nat.mul_le_mul_left (G.nV+1) nr
  have h := Nat.mul_le_mul_left (4*G.nV+n+m+16) (Nat.add_le_add steps edge)
  change _≤ans.val.length+(G.nV+2)*(2*b)+(4*G.nV+n+m+16)*(2*b+2)+4
  rw [show (G.nV+2)*(2*b)=(G.nV+1)*(2*b)+2*b by ring]
  dsimp only [P,b] at *
  omega

end Multiflow.DoubleClique.Island.BridgeFastStep
