import Multiflow.Model.Networks.Minimum
import Multiflow.Algorithm.Certificates.AlgorithmNumbering
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Port indices for routing through a degree-four replacement. The two ends
of a loop give distinct ports. -/
namespace Multiflow.DegreeFour

def portEndpoint (G : Instance) (h : Fin G.nE × Bool) : Fin G.nV :=
  if h.2 then (G.edge h.1).2 else (G.edge h.1).1

abbrev Port (G : Instance) (v : Fin G.nV) := { h : Fin G.nE × Bool // portEndpoint G h = v }

theorem port_card (G : Instance) (unit : ∀ e, G.capacity e = 1) (v : Fin G.nV) :
    Fintype.card (Port G v) = G.supplyDegree v := by
  unfold Instance.supplyDegree Port
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange, Fintype.card_subtype,
    Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]; simp [portEndpoint, unit, Nat.add_comm]

theorem demandDegree_zero (G : Instance) (v : Fin G.nV) (hv : Minimum.ordinary G v = true) :
    G.demandDegree v = 0 := by
  have hn (b : Bool) (i : Fin 3) : G.terminal b i ≠ v := by
    intro he
    have h : (List.finRange 3).any (fun j => G.terminal false j == v || G.terminal true j == v) :=
      List.any_eq_true.mpr ⟨i, List.mem_finRange _, by cases b <;> simp_all⟩
    simp [Minimum.ordinary, h] at hv
  simp [Instance.demandDegree,Instance.source,Instance.target,hn,Commodity.all]

theorem ordinary_even (G : Instance) (he : Enlarged.JointEuler G) (v : Fin G.nV)
    (hv : Minimum.ordinary G v = true) : G.supplyDegree v % 2 = 0 := by
  simpa [demandDegree_zero G v hv] using he v

def portEquiv (G : Instance) (unit : ∀ e, G.capacity e = 1)
    (he : Enlarged.JointEuler G) (v : Fin G.nV) (hv : Minimum.ordinary G v = true) :
    Port G v ≃ Fin (2 * (G.supplyDegree v / 2)) :=
  let num := ((Numbering.fin G.nE).prod Numbering.bool).subtype (fun h => portEndpoint G h = v)
  num.cardinal.trans (finCongr (by rw [port_card G unit]; have := ordinary_even G he v hv; omega))

end Multiflow.DegreeFour
