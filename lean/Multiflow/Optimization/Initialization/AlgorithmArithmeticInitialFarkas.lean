import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhysical
import Multiflow.Algorithm.Certificates.AlgorithmOracle

/-! A Farkas multiplier on the initial nonnegative arc-and-slack equality
system yields the original-graph infeasibility certificate expected by the
constructor. All row signs use the emitted sparse incidence matrix. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical
open AlgorithmCertificate AlgorithmCertificate.LP AlgorithmArithmetic.Residue Finset
variable {G : Instance}

def rowSum (G : Instance) (f : Row G→ℚ) :=
  (∑ e,f (.capacity e)) + ∑ k ∈ commodities,∑ v,f (.balance k v)

def transposeValue (y : Row G→ℚ) (c : Column G) : ℚ :=
  rowSum G (fun r=>(c.entry r:ℚ)*y r)

def rhsValue (y : Row G→ℚ) := rowSum G (fun r=>(r.rhs:ℚ)*y r)

def dualOfRows (y : Row G→ℚ) : Dual G :=
  ⟨fun e=>y (.capacity e),fun k v=>y (.balance k v)⟩

theorem transpose_slack (y : Row G→ℚ) (e : Fin G.nE) :
    transposeValue y (.slack e)=y (.capacity e) := by
  simp [transposeValue,rowSum,Column.entry,ite_mul]

theorem transpose_arc (y : Row G→ℚ) (a : Arc G) :
    transposeValue y (.arc a)=y (.capacity a.2.1)+y (.balance a.1 (tail G a))-y (.balance a.1 (head G a)) := by
  have bal (k : Commodity) :
      (∑ v : Fin G.nV,(coefficient (.balance k v) a:ℚ)*y (.balance k v))=
        if a.1=k then y (.balance k (tail G a))-y (.balance k (head G a)) else 0 := by
    by_cases eq : a.1=k
    · simp [balance_coefficient,eq,sub_mul,sum_sub_distrib,ite_mul]
    · simp [balance_coefficient,eq]
  simp only [transposeValue,rowSum,Column.entry,bal,capacity_coefficient]
  simp [ite_mul,add_sub_assoc]

theorem rhs_gap (y : Row G→ℚ) : rhsValue y=(dualOfRows y).cost-(dualOfRows y).demandValue := by
  have part (k : Commodity) : (∑ v : Fin G.nV,((Row.balance k v : Row G).rhs:ℚ)*y (.balance k v)) =
      -(G.demand k:ℚ)*(y (.balance k (G.target k))-y (.balance k (G.source k))) := by
    simp [Row.rhs,sub_mul,sum_sub_distrib,ite_mul]
    ring
  unfold rhsValue rowSum
  simp_rw [part]
  simp only [Row.rhs,Dual.cost,Dual.demandValue,Dual.gap,dualOfRows,Int.cast_natCast,
    neg_mul,sum_neg_distrib,sub_eq_add_neg]

def Farkas (y : Row G→ℚ) : Prop := (∀ c : Column G,0≤transposeValue y c) ∧ rhsValue y<0

/-- Strict negativity of bᵀy gives the required strict demand-price gap.
Each unused-capacity unit column certifies a nonnegative physical edge
length, and its two arc orientations bound both potential differences. -/
theorem farkas_iff (y : Row G→ℚ) : Farkas y ↔ checkDual G (dualOfRows y)=true := by
  rw [checkDual_iff]
  constructor
  · rintro ⟨cols,gap⟩
    refine ⟨fun e=>by simpa [transpose_slack,dualOfRows] using cols (.slack e),fun k e=>?_,?_⟩
    · have f := cols (.arc (k,e,false))
      have b := cols (.arc (k,e,true))
      rw [transpose_arc] at f b
      simp only [tail,head,Bool.false_eq_true,if_false,if_true] at f b
      change _-_≤_ ∧ _-_≤_
      simp only [dualOfRows]
      constructor <;> linarith
    · rw [rhs_gap] at gap
      linarith
  · rintro ⟨nonneg,edges,gap⟩
    refine ⟨?_,by rw [rhs_gap]; linarith⟩
    intro c
    cases c with
    | slack e => simpa only [transpose_slack] using nonneg e
    | arc a =>
      obtain ⟨k,e,b⟩ := a
      have pair := edges k e
      unfold Dual.edgeOK dualOfRows at pair
      rw [transpose_arc]
      cases b <;> simp only [tail,head,Bool.false_eq_true,if_false,if_true] <;> linarith [pair.1,pair.2]

def negativeAnswer (y : Row G→ℚ) (separates : Farkas y) : Algorithm.LPAnswer G :=
  .infeasible (dualOfRows y) ((farkas_iff y).mp separates)

theorem farkas_infeasible (y : Row G→ℚ) (separates : Farkas y) : ¬G.FractionallyFeasible :=
  checkDual_sound ((farkas_iff y).mp separates)

end Multiflow.AlgorithmArithmetic.InitialBox.Physical
