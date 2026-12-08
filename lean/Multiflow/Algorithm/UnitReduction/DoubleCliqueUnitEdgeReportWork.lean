import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitEdgeReport
import Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork
import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork

/-! The physical restoration can be summed over blocks. Its quadratic
term is multiplied by the number of live compact edges, while a dead
ambient slot is visited only during array construction. -/
namespace Multiflow.DoubleClique.Island.Frozen.UnitEdgeReport
open GeneratorAssembly RawPaths UnitCopyRead CornerReadWork Multiflow.AlgorithmArithmeticCG
open private rows_le edge_cap from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
open private parsed_positive from Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend
variable {n m : ℕ} (G : Network n m) (c : Fin G.nE→ℕ)

def measured (unit : ∀e,c e≤1) (r : LocalReports.Checked (graph G c) (fun _ => 1)) :
    Work (LocalReports.Checked G c) := by
  let H := graph G c
  let parsed := RawParseWork.parseWithWork H r.val.rows
  let child := parsed.value.getD []
  let projected := mergeCopies G c child
  let den := r.val.denominator
  let t := prices G c r.val.prices den
  let result : Report G := ⟨projected.map render,den,fun e => t[e.val]⟩
  have eq : child=r.val.counts := congrArg (fun x => Option.getD x []) (RawParseWork.parse_spec H r.val.rows).1
  have same : result=(recover G c unit r).val := by
    change Report.mk ((mergeCopies G c child).map render) _ _=Report.mk ((mergeCopies G c r.val.counts).map render) _ _
    rw [eq]
  let rowWork := 6*(child.map (fun a => a.1.steps.length)).sum+5*child.length
  exact ⟨⟨result,same ▸ (recover G c unit r).property⟩,parsed.ops+10*G.nE+9*H.nE+rowWork+4⟩

theorem measured_eq (unit : ∀e,c e≤1) (r : LocalReports.Checked (graph G c) (fun _ => 1)) :
    (measured G c unit r).value=recover G c unit r := by
  apply Subtype.ext
  change Report.mk ((mergeCopies G c ((RawParseWork.parseWithWork _ _).value.getD [])).map render) _ _=
    Report.mk ((mergeCopies G c r.val.counts).map render) _ _
  rw [(RawParseWork.parse_spec _ _).1]
  rfl

theorem measured_bound (unit : ∀e,c e≤1) (r : LocalReports.Checked (graph G c) (fun _ => 1)) :
    (measured G c unit r).ops≤G.nV+10*G.nE+4+(graph G c).nE*(18*(G.nV+1)^2+6*G.nV+14) := by
  let H := graph G c
  let qs := r.val.counts
  obtain ⟨parse,best⟩ := r.val.accepted _ r.property
  have mass : visits (CornerCopyRead.copies qs)≤H.nE := by
    rw [visits_eq_load (by decide : 0<1)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => edge_cap (by decide : 0<1) qs
      (fun _ => le_refl 1) best.1 j)
  have small := (rows_le qs (parsed_positive parse)).trans ((copies_length _).trans mass)
  have len : r.val.rows.length=qs.length := by rw [←parse_render _ parse];simp [qs]
  have steps : (qs.map (fun a => a.1.steps.length)).sum≤qs.length*G.nV := by
    calc
      _ ≤ (qs.map fun _ => G.nV).sum := List.sum_le_sum fun a _ => by
        have h := a.1.simple.length_le_card
        simp only [List.length_cons,List.length_map,Fintype.card_fin] at h
        change _≤G.nV at h
        omega
      _ = _ := by simp [List.map_const']
  have parseCost := RawParseWork.parse_accepted H parse
  rw [len] at parseCost
  change (RawParseWork.parseWithWork H r.val.rows).ops≤G.nV+qs.length*(18*(G.nV+1)^2) at parseCost
  have p := parseCost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _)
  have q := steps.trans (Nat.mul_le_mul_right _ small)
  let scan := RawParseWork.parseWithWork H r.val.rows
  have ok : scan.value.getD []=qs := congrArg (fun x => Option.getD x []) (RawParseWork.parse_spec H r.val.rows).1
  change scan.ops+10*G.nE+9*H.nE+(6*((scan.value.getD []).map (fun a => a.1.steps.length)).sum+
    5*(scan.value.getD []).length)+4≤_
  rw [ok]
  change scan.ops≤_ at p
  change _ ≤ G.nV+10*G.nE+4+H.nE*(18*(G.nV+1)^2+6*G.nV+14)
  nlinarith only [p,q,small]

end Multiflow.DoubleClique.Island.Frozen.UnitEdgeReport
