import Multiflow.Existence.Splitting.DoubleCliqueShavingInterpolation
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourOriginalGate
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourHalfPartners

/-! A price-four leg and either of its two ordinary partners can each
be shaved by one half. First perturb both partners by strictly positive
amounts, then use integrality of every physical doubled price. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open Finset ShavingRegion
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ} {G : Network n m} {B : CenterCase n m centerOrigin} {x : Fin B.G.nV}

private def shave (e : Fin G.nE) (a : ℝ) (j : Fin G.nE) : ℝ := if j=e then a else 0

private theorem sum_pay (e : Fin B.G.nE) (a : ℝ) (f : Pinned B.G) :
    charge B (shave (G:=B.G) e a) f = (price f e : ℝ)/2 * a := by simp [charge,shave,mul_ite,lengthOf,price]

private theorem combine_pay (p q : Fin B.G.nE) (a b : ℝ) (f : Pinned B.G) :
    charge B (fun j => shave (G:=B.G) p a j + shave (G:=B.G) q b j) f =
      (price f p : ℝ)/2*a + (price f q : ℝ)/2*b := by
  simp [charge,shave,mul_ite,mul_add,Finset.sum_add_distrib,lengthOf,price]

private theorem index_ord {v : Fin G.nV} {c : Fin G.nE → ℕ} (D : FourFork G c v) (i : FourPorts)
    (o : CutParity.Ordinary G (D.neighbor i)) : IsOrdinaryEdge G (D.arm i) := by
  rcases D.joined i with h|h <;> rw [IsOrdinaryEdge,h]
  · exact ⟨D.ordinary,o⟩
  · exact ⟨o,D.ordinary⟩

/-- The local geometric input concerns a single stock maximally tight
for the blocking pin. Its two inequalities come from positive actual
paths through each of the two possible turns. -/
theorem half_corner_of_turns (D : FourFork B.G B.c x) (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (i p q : FourPorts) (pi : p ≠ i) (qi : q ≠ i) (qp : q ≠ p)
    (four : price f (D.arm i) = 4) (oi : CutParity.Ordinary B.G (D.neighbor i))
    (op : CutParity.Ordinary B.G (D.neighbor p)) (oq : CutParity.Ordinary B.G (D.neighbor q))
    (turns : ∀ (F : Stock B.G) (g : Pinned B.G), Feasible B.G B.c F → SaturatedPairing B.G B.c F →
      load F (D.arm i) = 1/2 → load F (D.arm p) < 1 → load F (D.arm q) < 1 →
      (∀ z ∈ F, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst) →
      (∀ z ∈ F, 0 < z.2 → pathLength (lengthOf g.val) z.1 = dist z.1.src z.1.dst) →
      price g (D.arm i) + price g (D.arm p) ≤ 4 ∧ price g (D.arm i) + price g (D.arm q) ≤ 4) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      load F (D.arm i) ≤ 1/2 ∧ load F (D.arm p) ≤ 1/2 := by
  classical
  let e := D.arm i
  let j := D.arm p
  let k := D.arm q
  have je : j ≠ e := D.arm.injective.ne pi
  have ke : k ≠ e := D.arm.injective.ne qi
  have kj : k ≠ j := D.arm.injective.ne qp
  let a := shave (G:=B.G) e (1/2)
  let d (z) := shave (G:=B.G) j (7/16) z + shave (G:=B.G) k (1/16) z
  have base (h : Pinned B.G) : charge B a h = (price h e : ℝ)/4 := by rw [sum_pay]; ring
  have slope (h : Pinned B.G) : charge B d h = (7*(price h j : ℝ)+(price h k : ℝ))/32 := by
    rw [combine_pay]; ring
  have small (h : Pinned B.G) z : price h z ≤ 4 := by
    have bound := length_le_two h.val z
    change (price h z : ℝ)/2 ≤ 2 at bound
    exact_mod_cast (show (price h z : ℝ) ≤ 4 by linarith)
  have start (h : Pinned B.G) : charge B a h ≤ 1 := by
    rw [base]; have s : (price h e : ℝ) ≤ 4 := by exact_mod_cast small h e
    linarith
  have zero (h : Pinned B.G) (hs : pinnedCost B.c h = terminalCeiling B.G B.c + 1) (hi : price h e = 4) :
      charge B d h = 0 := by
    rw [slope,original_side_zero B dual D h hs i p pi hi oi op,original_side_zero B dual D h hs i q qi hi oi oq]
    norm_num
  have an z : 0 ≤ a z := by simp [a,shave]; split <;> norm_num
  have dn z : 0 ≤ d z := by dsimp [d,shave]; split_ifs <;> norm_num
  have ordinary z (h : 0 < a z + d z) : IsOrdinaryEdge B.G z := by
    by_cases eq : z=e
    · exact eq ▸ index_ord D i oi
    by_cases l : z=j
    · exact l ▸ index_ord D p op
    by_cases r : z=k
    · exact r ▸ index_ord D q oq
    simp [a,d,shave,eq,l,r] at h
  have total : ∑ z, (a z + d z) ≤ 1 := by norm_num [a,d,shave,Finset.sum_add_distrib]
  have stats (t : ℝ) :
      interpolate (G:=B.G) a d t e = 1/2 ∧ interpolate (G:=B.G) a d t j = t * (7/16) ∧
      interpolate (G:=B.G) a d t k = t * (1/16) := by simp [interpolate,a,d,shave,je,ke,kj,je.symm,ke.symm,kj.symm]
  have first := stock_or_first_row B (dual _) a d an dn ordinary total (fun h _ => start h)
  have final : ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ z, load F z ≤ (B.c z : ℝ) - interpolate (G:=B.G) a d 1 z := by
    rcases first with possible|⟨t,g,F,tn,lt,gs,pos,eq,feas,sat,caps⟩
    · exact possible
    exfalso
    have combine (h : Pinned B.G) : charge B (interpolate (G:=B.G) a d t) h = charge B a h + t * charge B d h := by
      simp [charge,interpolate,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]
    have tpos : 0 < t := by
      by_contra! nonpos
      have t0 : t=0 := le_antisymm nonpos tn
      have rat := eq; rw [combine,base,t0,zero_mul,add_zero] at rat
      have gi : price g e = 4 := by exact_mod_cast (show (price g e : ℝ)=4 by linarith)
      linarith [zero g gs gi]
    have fPaid : charge B (interpolate (G:=B.G) a d t) f = 1 := by rw [combine,base,four,zero f slack four]; norm_num
    obtain ⟨fgeo,used⟩ := tight_routes B _ f F slack fPaid feas sat caps
    have ggeo := (tight_routes B _ g F gs eq feas sat caps).1
    have epos : 0 < lengthOf f.val e := by change 0 < (price f _ : ℝ)/2; rw [four]; norm_num
    have full := used e epos
    rw [(stats t).1,B.one] at full
    have lp := caps j
    have lq := caps k
    rw [(stats t).2.1,B.one] at lp
    rw [(stats t).2.2,B.one] at lq
    obtain ⟨xj,xk⟩ := turns F g feas sat (by change load F e = _; linarith)
      (by change load F j < _; linarith) (by change load F k < _; linarith) fgeo ggeo
    have jd : (price g e : ℝ) + price g j ≤ 4 := by exact_mod_cast xj
    have kd : (price g e : ℝ) + price g k ≤ 4 := by exact_mod_cast xk
    have stop := eq
    rw [combine] at stop
    have later : 1 < charge B a g + charge B d g := by nlinarith only [stop,mul_pos (sub_pos.mpr lt) pos]
    rw [base,slope] at later
    linarith
  obtain ⟨F,valid,sat,caps⟩ := final
  have interior := (ShavingRegion.exact B (dual _) _ (fun z => by simpa [interpolate] using add_nonneg (an z) (dn z))
    (fun z h => ordinary z (by simpa [interpolate] using h)) (by simpa [interpolate] using total)).mp ⟨F,valid,sat,caps⟩
  let δ (z) := a z + shave (G:=B.G) j (1/2) z
  have nn z : 0 ≤ δ z := by dsimp [δ,a,shave]; split_ifs <;> norm_num
  have ord z (h : 0 < δ z) : IsOrdinaryEdge B.G z := by
    by_cases eq : z=e
    · exact eq ▸ index_ord D i oi
    by_cases l : z=j
    · exact l ▸ index_ord D p op
    simp [δ,a,shave,eq,l] at h
  have tot : ∑ z, δ z ≤ 1 := by norm_num [δ,a,shave,Finset.sum_add_distrib]
  obtain ⟨H,valid,sat,loads⟩ := (ShavingRegion.exact B (dual _) δ nn ord tot).mpr (fun g gs => by
    have bound := interior g gs
    have lin : charge B (interpolate (G:=B.G) a d 1) g = charge B a g + charge B d g := by
      simp [charge,interpolate,mul_add,Finset.sum_add_distrib]
    rw [lin,base,slope] at bound
    have sum : price g e + price g j ≤ 4 := by
      by_contra! bad
      have high : (5:ℝ) ≤ (price g e : ℝ) + price g j := by exact_mod_cast (show 5 ≤ price g e + price g j by omega)
      have p4 : (price g j : ℝ) ≤ 4 := by exact_mod_cast small g j
      have nonneg : 0 ≤ (price g k : ℝ) := Nat.cast_nonneg _
      linarith
    have rs : (price g e : ℝ) + price g j ≤ 4 := by exact_mod_cast sum
    change charge B (fun z => shave (G:=B.G) e (1/2) z + shave (G:=B.G) j (1/2) z) g ≤ 1
    rw [combine_pay]; linarith)
  refine ⟨H,valid,sat,?_,?_⟩
  · have h := loads e; norm_num [δ,a,shave,je.symm,B.one] at h; exact h
  · have h := loads j; norm_num [δ,a,shave,je,B.one] at h; exact h

open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching

/-- Every ordinary partner of a price-four leg can be shaved to half
in the same original saturated stock as that leg. -/
theorem half_corner (D : FourFork B.G B.c x) (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (i p : FourPorts)
    (pi : p ≠ i) (four : price f (D.arm i) = 4) (oi : CutParity.Ordinary B.G (D.neighbor i))
    (op : CutParity.Ordinary B.G (D.neighbor p)) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      load F (D.arm i) ≤ 1/2 ∧ load F (D.arm p) ≤ 1/2 := by
  obtain ⟨s,r,t,h,root,_,_,arm,opposite,hi,rest,_⟩ := original_gate B dual D f slack i four oi
  have ph : p ≠ h := by intro eq; exact op t (eq ▸ arm)
  have fourth : ∀ a b c : FourPorts, b≠a → c≠a → c≠b →
      ∃ d, d≠a ∧ d≠b ∧ d≠c ∧ ∀ l, l=a ∨ l=b ∨ l=c ∨ l=d := by decide +kernel
  obtain ⟨q,qi,qh,qp,cover⟩ := fourth i h p hi pi ph
  have last k (ki : k ≠ i) (kh : k ≠ h) := ((cover k).resolve_left ki).resolve_left kh
  have fee : 0 < price f (D.arm h) := by rw [price_arm,root,arm,f.property,natural_distance,opposite]; decide
  apply half_corner_of_turns D dual f slack i p q pi qi qp four oi op (rest q qh)
  intro F g feas sat half lp lq geoF geoG
  have unused k (ki : k ≠ i) (kh : k ≠ h) : load F (D.arm k) < 1 :=
    (last k ki kh).elim (fun eq => eq ▸ lp) (fun eq => eq ▸ lq)
  have pairs := both_half_partners B dual D f F feas sat geoF i h hi four fee half unused
  have bound (j : FourPorts) (ji : j ≠ i) (jh : j ≠ h) : price g (D.arm i) + price g (D.arm j) ≤ 4 := by
    obtain ⟨z,hz,pos,_,_,paid⟩ := pairs j ji jh
    exact paid g (geoG z hz pos)
  exact ⟨bound p pi ph,bound q qi qh⟩

end
end Multiflow.DoubleClique.Island.PriceFour
