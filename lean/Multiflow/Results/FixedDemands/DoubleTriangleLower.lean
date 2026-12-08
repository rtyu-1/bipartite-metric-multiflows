import Multiflow.Results.FixedDemands.DoubleTriangleLowerPaths
import Multiflow.Results.FixedDemands.DoubleTriangleLowerFeasible

/-! Every routing of the four-tree integer demand instance saturates its 36
unit edges. The signed prices on its first tree recover four times the
integer numerator on the marked red paths. -/
namespace Multiflow.FixedLower
open Finset

private def bill (F : NatStock supply) (f : Route supply → ℕ) : ℕ :=
  (F.map fun a => f a.1 * a.2).sum

private theorem bill_cons (a : Route supply × ℕ) (F : NatStock supply) (f : Route supply → ℕ) :
    bill (a::F) f = f a.1*a.2+bill F f := rfl

private theorem counts (F : NatStock supply) (pick : Fin 36 → Bool) :
    bill F (fun p => edgeCount p pick) = ∑ e : Fin 36, if pick e then F.load e else 0 := by
  induction F with
  | nil => simp [bill,NatStock.load,Stock.load,Stock.weightWhere]
  | cons a F ih =>
    rw [bill_cons]
    change edgeCount a.1 pick*a.2+bill F (fun p => edgeCount p pick)=∑ e : Fin 36, if pick e then
      (if a.1.uses e then a.2 else 0)+NatStock.load F e else 0
    rw [ih,edgeCount,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    cases hp : pick e <;> cases hu : a.1.uses e <;> simp [hp,hu]

private theorem all_edges (p : Route supply) : edgeCount p (fun _ => true)=p.steps.length := by
  have supp : univ.filter (fun e : Fin 36 => p.uses e=true)=(p.steps.map Prod.fst).toFinset := by
    ext e
    simp [Route.uses,List.contains_iff_mem]
  simp only [edgeCount,Bool.true_and,←sum_filter,supp,sum_const,nsmul_eq_mul,mul_one,
    List.toFinset_card_of_nodup (Gamma.edges_nodup _ p.walksTo p.simple),List.length_map,Nat.cast_id]

private theorem all_quotas (F : NatStock supply) :
    (Commodity.all.map F.amount).sum = (F.map Prod.snd).sum := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    obtain ⟨p,w⟩ := a
    obtain ⟨s,q,h⟩ : ∃ s q, p.commodity=⟨s,q⟩ := ⟨_,_,rfl⟩
    simp only [Commodity.all,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at ih
    cases s <;> cases q <;>
      simp [Commodity.all,NatStock.amount,Stock.amount,Stock.weightWhere,h] at ih ⊢ <;> omega

private theorem path_account (F : NatStock supply) :
    bill F (fun p => p.steps.length) = 4*(F.map Prod.snd).sum+bill F (fun p => p.steps.length-4) := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    simp only [bill_cons,List.map_cons,List.sum_cons]
    rw [ih,Nat.mul_add]
    have eq := congrArg (fun x : ℕ => x*a.2) (Nat.sub_add_cancel (shortest a.1))
    simp only [Nat.add_mul] at eq
    omega

private theorem signed_bill (F : NatStock supply)
    (tight : bill F (fun p => p.steps.length-4)=0) :
    bill F (fun p => edgeCount p positive) = bill F (fun p => edgeCount p negative)+4*Stock.weightWhere F marked := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [bill_cons] at tight
    have tail := ih (by omega)
    simp only [bill_cons,Stock.weightWhere]
    rw [tail,Nat.mul_add]
    rcases Nat.mul_eq_zero.mp (show (a.1.steps.length-4)*a.2=0 by omega) with len|zero
    · rw [signed_shortest a.1 (by have := shortest a.1; omega),Nat.add_mul]
      cases h : marked a.1 <;> simp [h] <;> omega
    · simp [zero,Nat.add_assoc]

/-- Every denominator representing these integer quotas is divisible by four. -/
theorem denominator_dvd (k : ℕ) (F : NatStock supply)
    (quota : ∀ j, F.amount j = k*supply.demand j) (cap : ∀ e, F.load e≤k*supply.capacity e)
    : 4∣k := by
  have mass := (all_quotas F).symm
  simp only [Commodity.all,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,quota] at mass
  change (F.map Prod.snd).sum=k*1+(k*1+(k*1+(k*2+(k*2+(k*2+0))))) at mass
  have all := counts F (fun _ => true)
  simp only [all_edges,if_true,decide_true,Bool.true_eq] at all
  change ∀ e : Fin 36, F.load e≤k*1 at cap
  simp only [Nat.mul_one] at cap
  have bound := sum_le_sum (s := univ) (fun e _ => cap e)
  have acct := path_account F
  have total : (∑ e : Fin 36, F.load e) = ∑ _ : Fin 36, k := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound ⊢
    omega
  have tight : bill F (fun p => p.steps.length-4)=0 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    omega
  have saturated := (sum_eq_sum_iff_of_le (s := univ) (fun e _ => cap e)).mp total
  have signed := signed_bill F tight
  rw [counts,counts] at signed
  simp_rw [fun e => saturated e (mem_univ e)] at signed
  have eval (pick : Fin 36 → Bool) : (∑ e, if pick e then k else 0) = (univ.filter (fun e => pick e=true)).card*k := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [eval,eval] at signed
  have pos : (univ.filter (fun e => positive e=true)).card=5 := by decide
  have neg : (univ.filter (fun e => negative e=true)).card=4 := by decide
  rw [pos,neg] at signed
  exact ⟨Stock.weightWhere F marked,by omega⟩

end Multiflow.FixedLower

namespace Multiflow

/-- The four-tree integer demand instance forces a multiple of four in every
universal fixed-demand denominator. -/
theorem fixedTriangle_denominator_dvd {k : ℕ} (bound : FixedTriangleBound k) : 4∣k := by
  obtain ⟨F,quota,cap⟩ := bound _ FixedLower.feasible
  exact FixedLower.denominator_dvd k F quota cap

theorem fixedTriangleLower : FixedTriangleLower := by
  intro k pos bound
  exact Nat.le_of_dvd pos (fixedTriangle_denominator_dvd bound)

end Multiflow
