import Multiflow.Model.Duality.GammaRecovery
import Multiflow.Model.Duality.ExteriorParity
import Multiflow.Existence.Splitting.DegreeFourPorts

/-! Physical minimizers certifying failed unit splits of an enlarged minimum
counterexample. The only external input is the explicitly stated real
free-packing min–max theorem. -/
namespace Multiflow.Gamma
open SaturatedTerminals

/-- Every original edge ID contributes its full price, including parallel copies. -/
def physicalEdges (G : Instance) : List (SupplyEdge (Fin G.nV)) :=
  (List.finRange G.nE).map fun e => ⟨(G.edge e).1,(G.edge e).2,G.capacity e⟩

def natMapCost (G : Instance) (f : Fin G.nV → Label) : Nat :=
  ∑ e, G.capacity e * dist (f (G.edge e).1) (f (G.edge e).2)

theorem cost_physicalEdges (G : Instance) (f : Fin G.nV → Label) :
    cost f (physicalEdges G) = natMapCost G f := by
  unfold physicalEdges natMapCost
  rw [← List.toFinset_finRange G.nE,List.sum_toFinset _ (List.nodup_finRange _)]
  induction List.finRange G.nE with
  | nil => rfl
  | cons e es ih => simp [cost,ih]

theorem degreeAt_physicalEdges (G : Instance) (v : Fin G.nV) :
    degreeAt v (physicalEdges G) = G.supplyDegree v := by
  unfold physicalEdges Instance.supplyDegree
  induction List.finRange G.nE with
  | nil => rfl
  | cons e es ih => simp [degreeAt,ih]

theorem natMapCost_cast (G : Instance) (f : Fin G.nV → Label) :
    (natMapCost G f : ℝ) = realMapCost (G:=G) (fun e => (G.capacity e : ℝ)) f := by
  simp [natMapCost,realMapCost,edgePrice]

/-- Every naturally pinned map in a joint Euler instance has even integral cost.
Odd-degree terminals never contribute midpoint flags. -/
theorem natMapCost_even (G : Instance) (he : Enlarged.JointEuler G) (f : Fin G.nV → Label)
    (pin : NaturalPins G f) : 2 ∣ natMapCost G f := by
  rw [← cost_physicalEdges]
  apply even_cost
  intro v hmid
  have hn (b : Bool) (i : Fin 3) : G.terminal b i ≠ v := by
    rintro rfl
    rw [pin] at hmid
    change 7 ≤ (if b then 4 else 1) + i.val at hmid
    cases b <;> simp at hmid <;> omega
  have ho : Minimum.ordinary G v = true := by
    simp [Minimum.ordinary, List.any_eq_false, hn]
  rw [degreeAt_physicalEdges]
  exact Nat.dvd_of_mod_eq_zero (DegreeFour.ordinary_even G he v ho)

noncomputable def enlargedQuota (G : Instance) (k : Commodity) : ℝ := (G.demand k : ℝ)/2

theorem enlargedTarget_cast (G : Instance) :
    prescribedTarget (enlargedQuota G) = ((2 * Enlarged.sixSum G.demand : Nat) : ℝ) := by
  simp [prescribedTarget,Enlarged.sixSum,Commodity.all,enlargedQuota]
  ring

/-- The enlarged fractional stock and the physically prescribed real stock
are the same stock with identical path weights. -/
theorem prescribed_enlarged_iff (G : Instance) :
    PrescribedFeasible G (fun e => (G.capacity e : ℝ)) (enlargedQuota G) ↔
    Enlarged.FractionallyFeasible G := by
  constructor <;> rintro ⟨F,hn,hq,hc⟩ <;> refine ⟨F,hn,fun k => ?_,hc⟩
  · have h := hq k
    unfold enlargedQuota at h
    linarith
  · have h := hq k
    unfold enlargedQuota
    linarith

theorem degreeFor_enlarged (G : Instance) (v : Fin G.nV) :
    2 * degreeFor G (enlargedQuota G) v = (G.demandDegree v : ℝ) := by
  rw [← demand_charge]
  unfold degreeFor enlargedQuota
  induction Commodity.all with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,mul_add,ih]
    ring

theorem terminalCaps_enlarged (G : Instance) (hi : Enlarged.IntegralDegrees G)
    (hs : ∀ s i, G.supplyDegree (G.terminal s i) = G.demandDegree (G.terminal s i) / 2) :
    TerminalCaps G (fun e => (G.capacity e : ℝ)) (enlargedQuota G) := by
  intro a
  obtain ⟨b,i,rfl⟩ := Stems.tag_surj a
  rw [Stems.site_tag]
  have hsup : (∑ e, (G.capacity e : ℝ) * (incidences G (G.terminal b i) e : ℝ)) =
      (G.supplyDegree (G.terminal b i) : ℝ) := by exact_mod_cast supply_charge G (G.terminal b i)
  rw [hsup]
  have hnat : 2 * G.supplyDegree (G.terminal b i) = G.demandDegree (G.terminal b i) := by
    have h := hi (G.terminal b i)
    rw [hs]
    omega
  have hr : 2 * (G.supplyDegree (G.terminal b i) : ℝ) = (G.demandDegree (G.terminal b i) : ℝ) := by
    exact_mod_cast hnat
  linarith [degreeFor_enlarged G (G.terminal b i)]

/-- On saturated enlarged instances the fractional decision criterion is
exactly the finite set of pinned integer Γ inequalities. -/
theorem enlarged_iff_all_pins (mm : KarzanovMinMax) (G : Instance) (hi : Enlarged.IntegralDegrees G)
    (hs : ∀ s i, G.supplyDegree (G.terminal s i) = G.demandDegree (G.terminal s i) / 2) :
    Enlarged.FractionallyFeasible G ↔ ∀ f, NaturalPins G f → 2 * Enlarged.sixSum G.demand ≤ natMapCost G f := by
  rw [← prescribed_enlarged_iff, prescribed_iff mm _ _ _ (fun _ => Nat.cast_nonneg _) (terminalCaps_enlarged G hi hs)]
  simp only [enlargedTarget_cast, ← natMapCost_cast, Nat.cast_le]

/-- A failed enlarged instance meeting the actual terminal degree bounds has
a single global minimizing map with at least a two-unit deficit. -/
theorem enlarged_minimizing_blocker (mm : KarzanovMinMax) (G : Instance) (hi : Enlarged.IntegralDegrees G)
    (he : Enlarged.JointEuler G)
    (hs : ∀ s i, G.supplyDegree (G.terminal s i) = G.demandDegree (G.terminal s i) / 2)
    (fail : ¬Enlarged.FractionallyFeasible G) :
    ∃ f, NaturalPins G f ∧ natMapCost G f + 2 ≤ 2 * Enlarged.sixSum G.demand ∧
      ∀ g, NaturalPins G g → natMapCost G f ≤ natMapCost G g := by
  have hfree : ¬ ∃ F : FreeStock G, FreeValid (fun e => (G.capacity e : ℝ)) F ∧
      prescribedTarget (enlargedQuota G) ≤ objective F := by
    rintro ⟨F,ok,hv⟩
    exact fail ((prescribed_enlarged_iff G).mp (recover_prescribed (terminalCaps_enlarged G hi hs) F ok hv))
  obtain ⟨f,pin,strict,least⟩ := failure_witness mm G _ (fun _ => Nat.cast_nonneg _) _ hfree
  rw [← natMapCost_cast,enlargedTarget_cast,Nat.cast_lt] at strict
  obtain ⟨n,hn⟩ := natMapCost_even G he f pin
  refine ⟨f,pin,by omega,fun g hp => ?_⟩
  exact_mod_cast (show (natMapCost G f : ℝ) ≤ (natMapCost G g : ℝ) by
    simpa only [natMapCost_cast] using least g hp)

end Multiflow.Gamma

namespace Multiflow.Minimum
open UnitSplit Gamma

/-- In the minimum-counterexample proof every real ordinary four-port unit
split carries an actual naturally pinned minimizing potential with two units
or more of deficit. Port order specifies the pairing, including repeated
port vertices and ports that happen to be true terminals. -/
theorem split_blocker (mm : KarzanovMinMax) (G : Instance) (v : Fin G.nV)
    (port : Fin 4 → Fin G.nV) (hv : ordinary G v = true) (hmin : Minimal (original G v port)) :
    ∃ f, NaturalPins (splitGraph G port) f ∧ natMapCost (splitGraph G port) f + 2 ≤ 2 * Enlarged.sixSum G.demand ∧
      ∀ g, NaturalPins (splitGraph G port) g → natMapCost (splitGraph G port) f ≤ natMapCost (splitGraph G port) g := by
  let O := original G v port
  let S := splitGraph G port
  have fail := no_feasible_split G v port hv hmin
  obtain ⟨⟨⟨sat,_⟩,hi,he,_,_⟩,_⟩ := hmin
  have parity : Enlarged.JointEuler S := by
    intro x
    have h := he x
    change (O.supplyDegree x + G.demandDegree x / 2) % 2 = 0 at h
    rw [show O.supplyDegree x = S.supplyDegree x + _ from original_degree G v port x] at h
    change (S.supplyDegree x + G.demandDegree x / 2) % 2 = 0
    split at h <;> omega
  have satS (s : Bool) (i : Fin 3) :
      S.supplyDegree (S.terminal s i) = S.demandDegree (S.terminal s i) / 2 := by
    have ne : v ≠ G.terminal s i := by
      intro hx
      have hx' := hx ▸ hv
      simp [ordinary,List.any_eq_true,List.mem_finRange] at hx'
      have hp := hx' i
      cases s <;> simp_all
    have h := original_degree G v port (G.terminal s i)
    rw [if_neg ne, Nat.add_zero] at h
    exact h.symm.trans (sat s i)
  exact enlarged_minimizing_blocker mm S hi parity satS fail

end Multiflow.Minimum
