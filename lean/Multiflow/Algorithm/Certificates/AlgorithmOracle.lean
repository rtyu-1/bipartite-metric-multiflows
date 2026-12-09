import Multiflow.Algorithm.Certificates.AlgorithmFlow
import Multiflow.Algorithm.Certificates.AlgorithmCertificatePoint
import Multiflow.Algorithm.Certificates.AlgorithmCertificate
import Multiflow.Algorithm.Certificates.AlgorithmBaseEnlarged
import Multiflow.Model.Networks.Wrapper

/-! The external numerical primitive solves the ordinary rational arc LP.
Both alternatives carry checkable data. All graph recursion and path
reconstruction are outside this interface. -/
namespace Multiflow.Algorithm

inductive LPAnswer (G : Instance) where
  | point (primal : AlgorithmFlow.ArcPoint G)
  | infeasible (dual : AlgorithmCertificate.Dual G)
      (valid : AlgorithmCertificate.checkDual G dual = true)

abbrev ArcLP := (G : Instance) → LPAnswer G

def fractional (lp : ArcLP) (G : Instance) : Decidable G.FractionallyFeasible :=
  match lp G with
  | .point p => isTrue (AlgorithmFlow.feasible G p).real
  | .infeasible d hd => isFalse (AlgorithmCertificate.checkDual_sound hd)

theorem double_iff (G : Instance) :
    (AlgorithmBase.doubled G).FractionallyFeasible ↔ Enlarged.FractionallyFeasible G := by
  let c e := 2*G.capacity e
  constructor
  · rintro ⟨T,nn,q,cap⟩
    let F : RealStock G := T.map fun x => (x.1.forgetData,x.2 / 2)
    have trans (keep : Route G → Bool) :
        Stock.weightWhere F keep = Stock.weightWhere T (fun p => keep p.forgetData) / 2 :=
      Stock.weightWhere_map T Route.forgetData (· / 2) (by norm_num) (fun _ _ => add_div ..) keep
    refine ⟨F,?_,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact div_nonneg (nn y hy) (by norm_num)
    · intro k
      change 2 * Stock.weightWhere F _ = _
      rw [trans]
      change 2 * (T.amount k / 2) = _
      rw [q]; change 2 * ((G.demand k : ℝ)/2) = _; ring
    · intro e
      change Stock.weightWhere F _ ≤ _
      rw [trans]
      have h := cap e
      change T.load e ≤ ((2 * G.capacity e : Nat) : ℝ) at h
      change T.load e / 2 ≤ _
      push_cast at h; linarith
  · rintro ⟨F,nn,q,cap⟩
    let T : RealStock (AlgorithmBase.doubled G) :=
      F.map fun x => (x.1.withData c G.demand,2*x.2)
    have trans (keep : Route (AlgorithmBase.doubled G) → Bool) :
        Stock.weightWhere T keep = 2 * Stock.weightWhere F (fun p => keep (p.withData c G.demand)) :=
      Stock.weightWhere_map F (fun p => p.withData c G.demand) (fun x : ℝ => 2*x) (mul_zero _) (mul_add _) keep
    refine ⟨T,?_,fun k => (trans _).trans (q k),?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (by norm_num) (nn y hy)
    · intro e
      change Stock.weightWhere T _ ≤ ((2 * G.capacity e : Nat) : ℝ)
      rw [trans,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (cap e) (by norm_num)

def enlargedFractional (lp : ArcLP) (G : Instance) : Decidable (Enlarged.FractionallyFeasible G) :=
  letI := fractional lp (AlgorithmBase.doubled G)
  decidable_of_iff _ (double_iff G)

structure Ready (G : Instance) : Prop where
  degrees : Enlarged.IntegralDegrees G
  euler : Enlarged.JointEuler G
  feasible : Enlarged.FractionallyFeasible G

def Fits (G : Instance) (F : NatStock G) : Prop :=
  (∀ k, F.amount k = G.demand k) ∧ ∀ e, F.load e ≤ 2*G.capacity e

abbrev Solution (G : Instance) := {F : NatStock G // Fits G F}

end Multiflow.Algorithm
