import Multiflow.Algorithm.Certificates.AlgorithmCertificateLP
import Multiflow.Algorithm.Certificates.AlgorithmFlow

/-! The sparse solver matrix and the validated, common-denominator arc point
used by path extraction have the same balances and shared-capacity rows. -/
namespace Multiflow.AlgorithmCertificate.LP
open AlgorithmFlow (ArcPoint)

/-- Numerators are in column order: edge ID, commodity, then forward/reverse. -/
structure RawPoint where
  denominator : Nat
  numerators : Array Nat
  deriving Repr, DecidableEq

def columnIndex {G : Instance} (a : Arc G) : Nat :=
  12*a.2.1.val + 2*commodityIndex a.1 + (if a.2.2 then 1 else 0)

def RawPoint.numerator (r : RawPoint) (G : Instance) (k : Commodity) (a : AlgorithmFlow.Arc G) : Nat :=
  r.numerators[columnIndex (G:=G) (k,a)]?.getD 0

def activity (G : Instance) (row : Row G) (n : Commodity → AlgorithmFlow.Arc G → Nat) : ℤ :=
  ∑ i ∈ commodities, ∑ a, coefficient row (i,a) * (n i a : ℤ)

theorem balance_activity (G : Instance) (k : Commodity) (v : Fin G.nV) (n : Commodity → AlgorithmFlow.Arc G → Nat) :
    activity G (.balance k v) n = ThreeTerminal.divergence (AlgorithmFlow.tail G) (AlgorithmFlow.head G)
      (fun a => (n k a : ℤ)) v := by
  have part (j : Commodity) : (∑ a, coefficient (.balance k v) (j,a) * (n j a : ℤ)) =
      if j=k then ThreeTerminal.divergence (AlgorithmFlow.tail G) (AlgorithmFlow.head G)
        (fun a => (n k a : ℤ)) v else 0 := by
    by_cases eqn : j=k
    · subst j
      simp only [balance_coefficient,if_true,ThreeTerminal.divergence]
      apply Finset.sum_congr rfl
      intro a _
      simp [tail,head,AlgorithmFlow.tail,AlgorithmFlow.head,sub_mul,ite_mul]
    · simp [balance_coefficient,eqn]
  simp [activity,part]

theorem capacity_activity (G : Instance) (e : Fin G.nE) (n : Commodity → AlgorithmFlow.Arc G → Nat) :
    activity G (.capacity e) n = ((Commodity.all.map (fun k => n k (e,false) + n k (e,true))).sum : Nat) := by
  have part (k : Commodity) : (∑ a : Fin G.nE × Bool, coefficient (.capacity e) (k,a) * (n k a : ℤ)) =
      ↑(n k (e,false) + n k (e,true)) := by
    rw [Fintype.sum_prod_type]
    simp [capacity_coefficient,Fintype.sum_bool,ite_mul,← ite_add_zero,add_comm]
  unfold activity
  simp_rw [part]
  change (∑ k ∈ Commodity.all.toFinset, _) = _
  rw [List.sum_toFinset _ (by decide : Commodity.all.Nodup)]
  simp [Function.comp_def]

theorem balance_rhs (G : Instance) (k : Commodity) (v : Fin G.nV) (d : Nat) :
    (d : ℤ) * (Row.balance k v : Row G).rhs =
    AlgorithmFlow.netValue (G.source k) (G.target k) (d*G.demand k) v := by
  simp [Row.rhs,AlgorithmFlow.netValue,mul_sub,mul_ite]

/-- An exact solver may submit integer coordinates scaled by any positive denominator. -/
def checkedPoint (G : Instance) (raw : RawPoint) : Option (ArcPoint G) :=
  let n := raw.numerator G
  if den : 0 < raw.denominator then
    if raw.numerators.size = 12*G.nE then
      if b : ∀ k ∈ commodities, ∀ v, ThreeTerminal.divergence (AlgorithmFlow.tail G) (AlgorithmFlow.head G)
          (fun a => (n k a : ℤ)) v = AlgorithmFlow.netValue (G.source k) (G.target k) (raw.denominator * G.demand k) v then
        if c : ∀ e, (Commodity.all.map fun k => n k (e,false) + n k (e,true)).sum ≤ raw.denominator * G.capacity e then
          some ⟨raw.denominator,den,n,fun k => b k (mem_commodities _),c⟩
        else none
      else none
    else none
  else none

/-- Every returned point satisfies every emitted equality or inequality after clearing its denominator. -/
theorem point_rows (G : Instance) (point : ArcPoint G) (r : Row G) :
    match r.sense with
    | .eq => activity G r point.numerator = (point.denominator : ℤ) * r.rhs
    | .le => activity G r point.numerator ≤ (point.denominator : ℤ) * r.rhs := by
  cases r with
  | balance k v =>
    change activity G (.balance k v) point.numerator = _
    rw [balance_activity,balance_rhs,point.balance]
  | capacity e =>
    change activity G (.capacity e) point.numerator ≤ _
    rw [capacity_activity]
    simpa only [Row.rhs,Nat.cast_mul] using (Int.ofNat_le.mpr (point.capacity e))

end Multiflow.AlgorithmCertificate.LP
