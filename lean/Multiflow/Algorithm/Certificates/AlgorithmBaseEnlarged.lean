import Multiflow.Algorithm.Certificates.AlgorithmBaseZero
import Multiflow.Algorithm.Certificates.AlgorithmBasePaths

/-! Pass the enlarged half-quota base through the five-terminal solver
on doubled physical capacities. The old edge identities and the stored
half-unit multiplicities survive projection unchanged. -/
namespace Multiflow.AlgorithmBase

def doubled (G : Instance) : Instance := G.withData (fun e => 2*G.capacity e) G.demand

def solveEnlarged (O : ZeroSolver) (G : Instance) (m : Commodity) : NatStock G :=
  (O.solve (doubled G) m).map fun z => (z.1.forgetData,z.2)

theorem solveEnlarged_spec (O : ZeroSolver) (G : Instance) (m : Commodity) (zero : G.demand m=0)
    (hi : Enlarged.IntegralDegrees G) (hf : Enlarged.FractionallyFeasible G) :
    (∀ k,(solveEnlarged O G m).amount k=G.demand k) ∧
    (∀ e,(solveEnlarged O G m).load e≤2*G.capacity e) := by
  let c e := 2 * G.capacity e
  let H := G.withData c G.demand
  have parity : H.JointEuler := by
    intro v
    have sup : H.supplyDegree v = 2 * G.supplyDegree v := by
      unfold Instance.supplyDegree
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro e _
      change (if (G.edge e).1 = v then 2*G.capacity e else 0) +
        (if (G.edge e).2 = v then 2*G.capacity e else 0) = _
      by_cases h : (G.edge e).1 = v <;> by_cases j : (G.edge e).2 = v <;> simp [h,j,mul_add]
    rw [sup]
    change (2*G.supplyDegree v + G.demandDegree v) % 2 = 0
    have := hi v
    omega
  obtain ⟨R,nn,q,load⟩ := hf
  let T : RealStock H := R.map (fun z => (z.1.withData c G.demand, 2*z.2))
  have trans (test : Route H → Bool) :
      Stock.weightWhere T test = 2 * Stock.weightWhere R (fun p => test (p.withData c G.demand)) :=
    Stock.weightWhere_map R (fun p => p.withData c G.demand) (fun x : ℝ => 2*x) (mul_zero _) (mul_add _) test
  have feasible : H.FractionallyFeasible := by
    refine ⟨T,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact mul_nonneg (by norm_num) (nn w hw)
    · intro j
      exact (trans _).trans (q j)
    · intro e
      change Stock.weightWhere T _ ≤ ((2*G.capacity e : Nat) : ℝ)
      rw [trans]
      change 2*R.load e ≤ _
      push_cast
      exact mul_le_mul_of_nonneg_left (load e) (by norm_num)
  let F := O.solve H m
  have ok := O.solve_spec H m zero parity feasible
  have back (test : Route G → Bool) :
      Stock.weightWhere (solveEnlarged O G m) test=Stock.weightWhere F (fun p => test p.forgetData) :=
    Stock.weightWhere_map F _ id rfl (fun _ _ => rfl) test
  exact ⟨fun j => (back _).trans (ok.1 j),fun e => (back _).le.trans (ok.2 e)⟩

end Multiflow.AlgorithmBase
