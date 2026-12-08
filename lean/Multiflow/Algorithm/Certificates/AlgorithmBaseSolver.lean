import Multiflow.Algorithm.Certificates.AlgorithmBaseAccounting
import Multiflow.Existence.Reassembly.TagStocks

/-! A feasible real six-commodity stock earns the sum of the six spoke
capacities. Every optimal integer five-terminal stock must saturate every
spoke; the two triangle endpoint-degree systems then fix all six quotas. -/
namespace Multiflow.AlgorithmBase
open Gamma
variable {G : Instance}

private theorem six_add {W : Type} [AddCommMonoid W] (p q : Bool → Fin 3 → W) :
    sixTotal (fun b i => p b i+q b i)=sixTotal p+sixTotal q := by
  dsimp [sixTotal]
  ac_rfl

def spokeUse {W : Type} [Zero W] [Add W] (F : List (FreeRoute G × W)) (b : Bool) (i : Fin 3) : W :=
  tally (fun r => hits r b i) F

private theorem total_spokes (F : List (FreeRoute G × Nat)) :
    sixTotal (spokeUse F)=2*(F.map Prod.snd).sum := by
  induction F with
  | nil => rfl
  | cons x F ih =>
    rcases x with ⟨r,w⟩
    have total := congrArg (w*·) (hits_count r)
    simp only [sixTotal,Nat.mul_add,mul_ite,mul_one,mul_zero] at total
    change sixTotal (fun b i => (if hits r b i then w else 0)+spokeUse F b i)=2*(w+(F.map Prod.snd).sum)
    rw [six_add,ih]
    dsimp only [sixTotal]
    omega

private theorem value_bound (m : Commodity) (F : List (FreeRoute G × Nat)) :
    value m F+crossMass F≤2*(F.map Prod.snd).sum := by
  induction F with
  | nil => exact le_rfl
  | cons x F ih =>
    obtain ⟨r,w⟩ := x
    cases r with
    | same p =>
      simp only [value,crossMass,reward_same,List.map_cons,List.sum_cons,Nat.cast_id]
      split_ifs <;> omega
    | cross p =>
      simp only [value,crossMass,reward_cross,Nat.cast_one,mul_one,List.map_cons,List.sum_cons]
      omega

private theorem promote_value (m : Commodity) (F : RealStock G) :
    value m (promote F)+2*F.amount m=2*(F.map Prod.snd).sum := by
  induction F with
  | nil => simp [promote,value,Stock.amount,Stock.weightWhere]
  | cons x F ih =>
    obtain ⟨p,w⟩ := x
    simp only [promote,List.map_cons,value,reward_same,Nat.cast_ite,Nat.cast_zero,Nat.cast_ofNat,
      List.sum_cons] at ih ⊢
    rw [show (RealStock.amount ((p,w)::F) m)=(if p.commodity=m then w else 0)+RealStock.amount F m from
      congrFun (stock_amount_cons p w F) m]
    by_cases eq : p.commodity=m <;> simp only [eq,if_true,if_false,mul_zero,zero_add] <;>
      linarith only [ih]

private theorem compare_real (O : Oracle) (G : Instance) (m : Commodity) (zero : G.demand m=0)
    (he : G.JointEuler) (hf : G.FractionallyFeasible) :
    sixTotal (quotaDegree G.demand)≤value m (O.run G (query G m)) := by
  obtain ⟨F,nn,hq,hc⟩ := hf
  let P := promote F
  have nP (x) (hx : x∈P) : 0≤x.2 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact nn _ hy
  have fits : (query G m).fits P := by
    refine ⟨fun e => (promote_edges F e).le.trans (hc e),?_⟩
    intro b i
    rw [show tally (fun r => hits r b i) P=quotaDegree F.amount b i from promote_spokes F b i]
    change quotaDegree F.amount b i ≤ ((quotaDegree G.demand b i : Nat) : ℝ)
    unfold quotaDegree
    split_ifs <;> simp [hq]
  have paths : (query G m).terminalPaths P := by
    intro x hx pos
    obtain ⟨⟨r,w⟩,mem,rfl⟩ := List.mem_map.mp hx
    change 0<reward m (.same r)
    rw [reward_same]
    have neq : r.commodity≠m := by
      intro eq
      have le := FullEdgeTags.wt_mem F (fun p => decide (p.commodity=m)) nn (r,w) mem (by simp [eq])
      change w≤F.amount m at le
      rw [hq,zero,Nat.cast_zero] at le
      exact (not_lt_of_ge le) pos
    simp [neq]
  have high := O.optimal G (query G m) (query_euler _ _ he) P nP fits paths
  have score := promote_value m F
  rw [hq,zero,Nat.cast_zero,mul_zero,add_zero] at score
  have mass := quota_sum G F
  rw [←mass] at score
  change value m (promote F)≤((value m (O.run G (query G m)) : Nat) : ℝ) at high
  rw [score] at high
  have bounds : ((sixTotal (quotaDegree G.demand) : Nat) : ℝ)≤(value m (O.run G (query G m)):Nat) := by
    simp only [Commodity.all,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hq] at high
    unfold sixTotal quotaDegree
    have nz : (2 : Fin 3)≠0 := by decide
    have no : (2 : Fin 3)≠1 := by decide
    norm_num [nz,no]
    linarith only [high]
  exact_mod_cast bounds

/-- One call to the integer maximum weighted K₂,₃ routine constructs the
prescribed *integer* original stock, for any missing pair on either side. -/
theorem solve_spec (O : Oracle) (G : Instance) (m : Commodity) (zero : G.demand m=0)
    (he : G.JointEuler) (hf : G.FractionallyFeasible) :
    (∀ k,(solve O G m).amount k=G.demand k) ∧ (∀ e,(solve O G m).load e≤G.capacity e) := by
  let F := O.run G (query G m)
  obtain ⟨⟨edge,spoke⟩,_⟩ := O.feasible G (query G m) (query_euler _ _ he)
  change ∀ b i,spokeUse F b i≤quotaDegree G.demand b i at spoke
  have upper : sixTotal (spokeUse F)≤sixTotal (quotaDegree G.demand) := by
    unfold sixTotal
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (spoke false 0)
      (spoke false 1)) (spoke false 2)) (spoke true 0)) (spoke true 1)) (spoke true 2)
  have lower : sixTotal (quotaDegree G.demand)≤value m F := compare_real O G m zero he hf
  have score := value_bound m F
  rw [←total_spokes] at score
  have z : crossMass F=0 := by omega
  have saturated := six_eq spoke (by omega)
  constructor
  · intro k
    apply degree_injective (k:=k)
    intro b i
    exact (recover_spoke F z b i).trans (saturated b i)
  · intro e
    exact (recovered_load F e).trans (edge e)

def integralPacking (O : Oracle) : TriangleStar.IntegralPacking :=
  fun G m z he hf => ⟨solve O G m,solve_spec O G m z he hf⟩

/-- The projection performs one case distinction per oracle output row and
retains at most that many paths. Binary weights are passed through intact. -/
theorem recover_length_le (F : List (FreeRoute G × Nat)) : (recover F).length≤F.length := by
  induction F with
  | nil => exact le_rfl
  | cons x F ih =>
    obtain ⟨r,w⟩ := x
    cases r <;> simp [recover] <;> omega

end Multiflow.AlgorithmBase
