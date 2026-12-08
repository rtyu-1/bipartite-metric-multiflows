import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedSharpInput
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOracleVisits
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceLedger

/-! Observe the live outer rank search of the sharp certificate and dual.
A charge is added at the native bounded oracle, before the new column is
chosen. The full ordered sum includes the final stationary query. -/
namespace Multiflow.DoubleClique.RoundedSharpInput
open Island OptimizedPricing ProjectionExecution ProjectionQueryBits
open private observed observed_eq visitCost sum_cost from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOracleVisits
variable {n m : ℕ} {G : Network n m}

def markedOracle (hn : 0<n) (hm : 0<m) (θ : (Fin G.nE→ℕ)→ℕ) :
    RawStepWork.MeteredOracle G (PhysicalPricing.allowance G) :=
  fun b h => let r := RoundedPriceLedger.oracle hn hm b h; (r.1,r.2+θ b)

def rankWithFee (hn : 0<n) (hm : 0<m) (d : Fin G.nE→ℕ) (θ : (Fin G.nE→ℕ)→ℕ) :=
  RawStepWork.solve d (PhysicalPricing.allowance G) (markedOracle hn hm θ)

theorem rank_fee (hn : 0<n) (hm : 0<m) (d : Fin G.nE→ℕ) (θ : (Fin G.nE→ℕ)→ℕ) :
    let r := RoundedPriceLedger.solve hn hm d
    let m := rankWithFee hn hm d θ
    (m.label,m.calls,m.projectionOps)=(r.label,r.calls,r.projectionOps) ∧
    m.oracleOps=r.oracleOps+((ProjectionSearchBits.sites hn hm d).map fun a => θ (queryAt d a.rays)).sum := by
  let f := RoundedPriceLedger.oracle (G:=G) hn hm
  let g := markedOracle hn hm θ
  have erased (u : RawStepWork.MeteredOracle G (PhysicalPricing.allowance G))
      (same : MeasuredProjection.forget u=fun b _ => RoundedGridReply.reply hn hm b) :
      (RawStepWork.solve d _ u).oracleOps=((ProjectionSearchBits.sites hn hm d).map (visitCost d u)).sum := by
    have h := sum_cost d u G.nE [] (by simp [RawPriceLoop.Kept]) (by simp) (by omega)
    rw [observed_eq,same] at h
    exact h
  have fe : MeasuredProjection.forget f=fun b _ => RoundedGridReply.reply hn hm b := by
    funext b h
    unfold MeasuredProjection.forget f RoundedPriceLedger.oracle RoundedGridReply.reply RoundedGridReply.assemble
    rfl
  have ge : MeasuredProjection.forget g=fun b _ => RoundedGridReply.reply hn hm b := fe
  have e1 := MeasuredProjection.solve_eq d f
  have e2 := MeasuredProjection.solve_eq d g
  dsimp only at e1 e2
  rw [fe] at e1
  rw [ge] at e2
  refine ⟨e2.trans e1.symm,?_⟩
  change (RawStepWork.solve d _ g).oracleOps = (RawStepWork.solve d _ f).oracleOps + _
  rw [erased _ ge,erased _ fe]
  change ((ProjectionSearchBits.sites hn hm d).map (fun a => visitCost d f a + θ (queryAt d a.rays))).sum=_
  exact List.sum_map_add ..

noncomputable def rankWidthFee (G : Network n m) (W : ℕ) (d : Fin G.nE→ℕ) : ℕ := by
  classical
  exact if PricingRunWrites.Endpoint G d W then 0 else 1

theorem RawRegisters.rank_quiet {hn : 0<n} {hm : 0<m} {c : Fin G.nE→ℕ} {W : ℕ}
    (reg : RawRegisters hn hm c W) (d : Fin G.nE→ℕ) (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) :
    let x := rankWithFee hn hm d (rankWidthFee G W)
    let r := RoundedPriceLedger.solve hn hm d
    (x.label,x.calls,x.projectionOps,x.oracleOps)=(r.label,r.calls,r.projectionOps,r.oracleOps) := by
  obtain ⟨same,fees⟩ := rank_fee hn hm d (rankWidthFee G W)
  have zero : ((ProjectionSearchBits.sites hn hm d).map fun a => rankWidthFee G W (queryAt d a.rays)).sum=0 := by
    apply List.sum_eq_zero_iff.mpr
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact if_pos (reg.prices d mode a ha)
  rw [zero,Nat.add_zero] at fees
  simp only [Prod.mk.injEq] at same ⊢
  exact ⟨same.1,same.2.1,same.2.2,fees⟩

end Multiflow.DoubleClique.RoundedSharpInput
