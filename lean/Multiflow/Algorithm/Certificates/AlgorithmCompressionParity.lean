import Multiflow.Existence.Splitting.SaturatedTerminals
import Multiflow.Model.Networks.ChangeData

/-! Removing an arbitrary integral path stock preserves joint Euler parity.
At an endpoint the supply and demand incidences match. Each internal visit
contributes two further supply incidences. -/

namespace Multiflow.AlgorithmCompression
open SaturatedTerminals
variable {G : Instance}

private theorem reserved_charge (B : NatStock G) (v : Fin G.nV) :
    (∑ e, B.load e * incidences G v e) =
      (Commodity.all.map (fun k => B.amount k * endpoints G v k)).sum +
        2 * (B.map (fun pw => pw.2 * interior v pw.1.steps)).sum := by
  induction B with
  | nil => simp [Commodity.all]
  | cons pw rest ih =>
    obtain ⟨p,w⟩ := pw
    have load e : NatStock.load ((p,w)::rest) e =
        (if p.uses e then w else 0) + NatStock.load rest e := rfl
    have amount k : NatStock.amount ((p,w)::rest) k =
        (if p.commodity = k then w else 0) + NatStock.amount rest k := by
      simp [NatStock.amount, Stock.amount, Stock.weightWhere]
    have edge : (∑ e, (if p.uses e then w else 0) * incidences G v e) =
        w * (endpoints G v p.commodity + 2 * interior v p.steps) := by
      rw [← route_charge, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp
    have dem : (Commodity.all.map (fun k =>
        (if p.commodity = k then w else 0) * endpoints G v k)).sum =
        w * endpoints G v p.commodity := by
      rcases h : p.commodity with ⟨b,i⟩
      cases b <;> cases i <;> simp [Commodity.all]
    simp only [load,amount,add_mul,Finset.sum_add_distrib,ih,List.sum_map_add,edge,dem,
      List.map_cons,List.sum_cons]
    ring

/-- Subtracting all routed integer reservations simultaneously preserves joint
Euler parity on the actual physical vertices, including isolated vertices. -/
theorem subtract_stock_euler (B : NatStock G)
    {c : Fin G.nE → Nat} {d : Commodity → Nat}
    (hc : ∀ e, c e + B.load e = G.capacity e)
    (hd : ∀ k, d k + B.amount k = G.demand k) :
    (G.withData c d).JointEuler ↔ G.JointEuler := by
  let H := G.withData c d
  have supply (v : Fin G.nV) : H.supplyDegree v + (∑ e, B.load e * incidences G v e) =
      G.supplyDegree v := by
    rw [← supply_charge H, ← supply_charge G]
    change (∑ e, c e * incidences G v e) + _ = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change c e * incidences G v e + _ = _
    rw [← add_mul,hc]
  have demand (v : Fin G.nV) : H.demandDegree v +
      (Commodity.all.map (fun k => B.amount k * endpoints G v k)).sum = G.demandDegree v := by
    rw [← demand_charge H, ← demand_charge G]
    change (Commodity.all.map (fun k => d k * endpoints G v k)).sum + _ = _
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k _
    change d k * endpoints G v k + _ = _
    rw [← add_mul,hd]
  change H.JointEuler ↔ G.JointEuler
  constructor <;> intro h v <;> have hs := supply v <;> have hdv := demand v <;>
    have hr := reserved_charge B v <;> have he := h v <;> omega

end Multiflow.AlgorithmCompression
