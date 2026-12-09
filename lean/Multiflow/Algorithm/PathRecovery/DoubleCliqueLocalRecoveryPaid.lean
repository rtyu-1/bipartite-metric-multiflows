import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecovery
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryFees

/-! A tight constant row at real capacities certifies each positive local
route. Its first and last physical stubs pay the two terminal fees. -/
namespace Multiflow.DoubleClique.CutParity.Recovery

open Island Island.PortGeometry
open private weightedLength interchange value_le_weighted tight_of_weighted_eq from Multiflow.Model.Duality.DoubleCliquePrice

variable {n m p q : ℕ} {G : Network n m}

/-- The fee inequality expresses equality in the site metric triangle. -/
theorem price_eq_of_pays {site : Site p q} {s t : Terminal p q} (paid : Pays site s t) :
    siteDist (natural s) site + siteDist (natural t) site = 2 * dist s t := by
  apply Nat.le_antisymm paid
  simpa only [natural_distance,siteDist_symm site (natural t)] using
    siteDist_triangle (natural s) site (natural t)

private theorem real_tight {H : Network p q} (l : Fin H.nE → ℝ) (adm : Admissible H l)
    (C : Fin H.nE → ℝ) (F : Stock H) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (cap : ∀ e, load F e ≤ C e) (target : (∑ e, l e * C e) ≤ value F)
    {r : Route H} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w) :
    pathLength l r = (dist r.src r.dst : ℝ) := by
  apply tight_of_weighted_eq adm F nn _ (r,w) mem pos
  apply (value_le_weighted adm F nn).antisymm
  rw [interchange]
  exact (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (cap e) (adm.1 e))).trans target

theorem local_route_pays (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
    (base : ↥U) (conn : ∀ v : ↥U, ∃ xs, G.WalksTo base.val xs v.val ∧ ∀ w ∈ xs.map Prod.snd, w ∈ U)
    (site : Site p q) (C : Fin (localNetwork G U label).nE → ℝ) (F : Stock (localNetwork G U label))
    (nn : ∀ z ∈ F, 0 ≤ z.2) (cap : ∀ e, load F e ≤ C e)
    (target : (physicalIsland G U label base conn).constantRow site C ≤ value F)
    {r : Route (localNetwork G U label)} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w) :
    Pays site r.src r.dst := by
  classical
  let I := physicalIsland G U label base conn
  obtain ⟨f,row⟩ := I.constant_row_realized site
  let l := lengthOf (G := localNetwork G U label) f.val
  have adm := pinned_admissible f.val f.property
  have tight := real_tight l adm C F nn cap ((row C).trans_le target) mem pos
  obtain ⟨P,hs,ht,ids⟩ := recover_route G U label r
  let price (k : Copies G) := l (copyId G k)
  have stub (a : Arm G U) : I.stub (copyId G a.key) = some (label a.edge a.bit) := by
    change physicalStub G U label (copyId G a.key) = _
    rcases a.joins with h|h <;> simp [physicalStub,copyId,Arm.key,h,a.gate.property,a.exterior]
  have fee (a : Arm G U) : price a.key = (siteDist (natural (label a.edge a.bit)) site : ℝ) / 2 := by
    let j := copyId G a.key
    have coeff := row (fun i => if i = j then 1 else 0)
    simpa [LocalIsland.constantRow,mul_ite,j,stub,l,price] using coeff
  have listEq : (r.steps.map (fun z => l z.1)).sum = (P.keys.map price).sum := by
    have h := congrArg (fun es => (es.map l).sum) ids
    simpa [price,List.map_map,Function.comp_def] using h
  rw [pathLength_eq_steps,listEq] at tight
  have nonneg : 0 ≤ (P.core.keys.map price).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    exact adm.1 _
  simp only [Segment.keys,List.map_cons,List.map_append,List.map_nil,List.sum_cons,
    List.sum_append,List.sum_nil,add_zero,fee,hs,ht] at tight
  have bound : (siteDist (natural r.src) site : ℝ) + (siteDist (natural r.dst) site : ℝ) ≤
      2 * (dist r.src r.dst : ℝ) := by linarith
  exact_mod_cast bound

end Multiflow.DoubleClique.CutParity.Recovery
