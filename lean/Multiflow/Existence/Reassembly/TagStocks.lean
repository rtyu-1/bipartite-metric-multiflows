import Multiflow.Existence.Splitting.TagSurgery
import Multiflow.Model.Duality.MinimumGammaBlockers

/-! Lift the actual per-route full-edge cut to an arbitrary finite real
stock. All capacity estimates are on the same physical edge identities. -/
namespace Multiflow.FullEdgeTags
open Gamma
variable {G H : Instance}

def massAt (e : Fin G.nE) (s : Bool) (F : RealStock G) : ℝ :=
  Stock.weightWhere F (fun r => r.uses e && decide (r.commodity.side = s))

theorem wt_nonneg (R : RealStock G) (P : Route G → Bool) (nn : ∀ z ∈ R, 0 ≤ z.2) :
    0 ≤ Stock.weightWhere R P := by
  induction R with
  | nil => exact le_rfl
  | cons z R ih =>
    obtain ⟨r,w⟩ := z
    have hp := ih (fun z h => nn z (List.mem_cons_of_mem _ h))
    change 0 ≤ (if P r then w else 0) + Stock.weightWhere R P
    apply add_nonneg _ hp
    split <;> first | exact nn _ List.mem_cons_self | exact le_rfl

theorem wt_mem (R : RealStock G) (P : Route G → Bool) (nn : ∀ z ∈ R, 0 ≤ z.2)
    (z : Route G × ℝ) (mem : z ∈ R) (keep : P z.1) : z.2 ≤ Stock.weightWhere R P := by
  induction R with
  | nil => cases mem
  | cons x R ih =>
    obtain ⟨r,w⟩ := x
    have Nt : ∀ a ∈ R, 0 ≤ a.2 := fun a h => nn a (List.mem_cons_of_mem _ h)
    change _ ≤ (if P r then w else 0) + Stock.weightWhere R P
    rcases List.mem_cons.mp mem with rfl | hr
    · simp only [keep,ite_true]; linarith [wt_nonneg R P Nt]
    · have := ih Nt hr
      have hw := nn (r,w) List.mem_cons_self
      split <;> linarith

private theorem wt_append (F T : RealStock G) (test : Route G → Bool) :
    Stock.weightWhere (F ++ T) test = Stock.weightWhere F test + Stock.weightWhere T test := by
  induction F with
  | nil => simp [Stock.weightWhere]
  | cons z F ih =>
    obtain ⟨r,w⟩ := z
    simp [Stock.weightWhere,ih,add_assoc]

private def scaled (N : NatStock H) (w : ℝ) : RealStock H :=
  N.map fun pw => (pw.1,w*pw.2)

private theorem wt_scaled (N : NatStock H) (w : ℝ) (test : Route H → Bool) :
    Stock.weightWhere (scaled N w) test = w*(Stock.weightWhere N test : ℕ) := by
  exact Stock.weightWhere_map N id (fun n : Nat => w*n) (by simp) (fun a b => by simp [mul_add]) test

theorem addRange (e : Fin G.nE) (B : Bool → Bank) (F : RealStock G)
    (f : Fin G.nV → Label) (pin : NaturalPins G f) (diff : f (G.edge e).1 ≠ f (G.edge e).2)
    (nn : ∀ z ∈ F, 0 ≤ z.2) (geo : ∀ z ∈ F, 0 < z.2 → routeLength f z.1 = 4)
    (rep : ∀ z ∈ F, 0 < z.2 → z.1.uses e →
      Crosses z.1.commodity.side (f (G.edge e).1) (f (G.edge e).2)
        (B z.1.commodity.side).leftEnd (B z.1.commodity.side).rightEnd) :
    ∃ T : RealStock (tagged G e B), (∀ z ∈ T, 0 ≤ z.2) ∧
      (∀ k, T.amount k = F.amount k + if k.pair = (B k.side).pair then massAt e k.side F else 0) ∧
      (∀ j : Fin G.nE, T.load (j.castAdd 4) ≤ (if j = e then 0 else F.load j)) ∧
      (∀ i : Fin 4, T.load (i.natAdd G.nE) ≤ massAt e (decide (2 ≤ i.val)) F) := by
  induction F with
  | nil =>
    exact ⟨[],by simp,by simp [RealStock.amount,Stock.amount,massAt,Stock.weightWhere],
      by simp [RealStock.load,Stock.load,Stock.weightWhere],by simp [massAt,RealStock.load,Stock.load,Stock.weightWhere]⟩
  | cons z F ih =>
    obtain ⟨r,w⟩ := z
    have nn₀ := nn (r,w) List.mem_cons_self
    obtain ⟨T,hT,Tq,Te,Ti⟩ := ih (fun z h => nn z (List.mem_cons_of_mem _ h))
      (fun z h => geo z (List.mem_cons_of_mem _ h)) (fun z h => rep z (List.mem_cons_of_mem _ h))
    by_cases hz : w = 0
    · subst w
      refine ⟨T,hT,?_,?_,?_⟩
      · intro k; simpa [RealStock.amount,Stock.amount,Stock.weightWhere,massAt] using Tq k
      · intro j; simpa [RealStock.load,Stock.load,Stock.weightWhere] using Te j
      · intro i; simpa [massAt,Stock.weightWhere] using Ti i
    have pos : 0 < w := lt_of_le_of_ne nn₀ (Ne.symm hz)
    obtain ⟨N,Nq,Nedge,Ni⟩ := replace_one e B r f pin diff (geo _ List.mem_cons_self pos)
      (rep _ List.mem_cons_self pos)
    refine ⟨scaled N w ++ T,?_,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with h | h
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        exact mul_nonneg nn₀ (Nat.cast_nonneg _)
      · exact hT _ h
    · intro k
      change Stock.weightWhere (scaled N w ++ T) _ = _
      rw [wt_append,wt_scaled]
      change w * (N.amount k : ℝ) + T.amount k = _
      rw [Nq,Tq]
      have eqb : (⟨r.commodity.side,(B r.commodity.side).pair⟩ : Commodity) = k ↔
          r.commodity.side = k.side ∧ k.pair = (B k.side).pair := by
        cases k with
        | mk side p =>
          by_cases b : r.commodity.side = side
          · simp [b,eq_comm]
          · simp [b,Ne.symm b]
      simp only [eqb]
      change w * ((if r.commodity = k then 1 else 0) +
        (if r.uses e ∧ r.commodity.side = k.side ∧ k.pair = (B k.side).pair then 1 else 0) : Nat) +
        (RealStock.amount F k + if k.pair = (B k.side).pair then massAt e k.side F else 0) =
        (if decide (r.commodity = k) then w else 0) + RealStock.amount F k +
        if k.pair = (B k.side).pair then
          (if r.uses e && decide (r.commodity.side = k.side) then w else 0) + massAt e k.side F else 0
      by_cases b : r.commodity.side = k.side <;> by_cases m : k.pair = (B k.side).pair <;>
        by_cases a : r.commodity = k <;> by_cases h : r.uses e <;>
        simp only [b,m,a,h, true_and, false_and, and_true, and_false, if_pos,if_neg,
          decide_true,decide_false,Bool.true_and,Bool.false_and] <;> push_cast <;> ring
    · intro j
      change Stock.weightWhere (scaled N w ++ T) _ ≤ _
      rw [wt_append,wt_scaled]
      change w * (N.load (j.castAdd 4) : ℝ) + T.load (j.castAdd 4) ≤ _
      have nr : (N.load (j.castAdd 4) : ℝ) ≤ ((if j ≠ e ∧ r.uses j then 1 else 0 : Nat) : ℝ) :=
        Nat.cast_le.mpr (Nedge j)
      apply (add_le_add (mul_le_mul_of_nonneg_left nr nn₀) (Te j)).trans
      by_cases he : j=e <;> by_cases h : r.uses j <;>
        simp [he,h,RealStock.load,Stock.load,Stock.weightWhere]
    · intro i
      change Stock.weightWhere (scaled N w ++ T) _ ≤ _
      rw [wt_append,wt_scaled]
      change w * (N.load (i.natAdd G.nE) : ℝ) + T.load (i.natAdd G.nE) ≤ _
      have nr : (N.load (i.natAdd G.nE) : ℝ) ≤
          ((if r.uses e ∧ r.commodity.side = decide (2 ≤ i.val) then 1 else 0 : Nat) : ℝ) :=
        Nat.cast_le.mpr (Ni i)
      apply (add_le_add (mul_le_mul_of_nonneg_left nr nn₀) (Ti i)).trans
      by_cases hb : r.commodity.side = decide (2 ≤ i.val) <;> by_cases h : r.uses e <;>
        simp [hb,h,massAt,Stock.weightWhere]

/-- Given a tight positively priced full edge and its integral color shares
on an actual feasible stock, the tagged enlarged instance is fractionally
feasible. No assumption about alternate routes between its gates is used. -/
theorem tagged_fractional (e : Fin G.nE) (B : Bool → Bank) (F : RealStock G)
    (f : Fin G.nV → Label) (pin : NaturalPins G f) (diff : f (G.edge e).1 ≠ f (G.edge e).2)
    (tight : 2*mapCost G f = targetCost G) (nn : ∀ z ∈ F, 0 ≤ z.2)
    (hq : ∀ k, 2*F.amount k = (G.demand k : ℝ)) (hc : ∀ j, F.load j ≤ (G.capacity j : ℝ))
    (share : ∀ s, massAt e s F = ((B s).mass : ℝ))
    (reps : ∀ s, 0 < (B s).mass → Crosses s (f (G.edge e).1) (f (G.edge e).2)
      (B s).leftEnd (B s).rightEnd) : Enlarged.FractionallyFeasible (tagged G e B) := by
  have geom := enlarged_geodesic f pin F nn hq hc tight
  obtain ⟨T,Tn,Tq,Te,Ti⟩ := addRange e B F f pin diff nn geom (fun z hz hp use => by
    apply reps
    have positive := wt_mem F (fun r => r.uses e && decide (r.commodity.side = z.1.commodity.side))
      nn z hz (by simp [use])
    change z.2 ≤ massAt e z.1.commodity.side F at positive
    rw [share] at positive
    exact Nat.cast_pos.mp (hp.trans_le positive))
  refine ⟨T,Tn,?_,?_⟩
  · intro k
    rw [Tq,mul_add, hq,share]
    by_cases h : k.pair = (B k.side).pair <;> simp [tagged,h]
  · intro j
    refine Fin.addCases (motive := fun j => T.load j ≤ ((tagged G e B).capacity j : ℝ)) ?_ ?_ j
    · intro i
      apply (Te i).trans
      by_cases h : i=e <;> simp [tagged,Fin.addCases_left,h,hc i]
    · intro i
      simpa [tagged,Fin.addCases_right,share] using Ti i


theorem mass_witness (F : RealStock G) (e : Fin G.nE) (s : Bool) (h : 0 < massAt e s F) :
    ∃ z ∈ F, 0 < z.2 ∧ z.1.uses e ∧ z.1.commodity.side = s := by
  induction F with
  | nil => exact False.elim ((lt_irrefl 0) h)
  | cons z F ih =>
    obtain ⟨r,w⟩ := z
    change 0 < (if r.uses e && decide (r.commodity.side = s) then w else 0) + massAt e s F at h
    by_cases ht : 0 < massAt e s F
    · obtain ⟨z,hz,pos,u,side⟩ := ih ht
      exact ⟨z,List.mem_cons_of_mem _ hz,pos,u,side⟩
    · by_cases u : r.uses e <;> by_cases hs : r.commodity.side = s <;> simp [u,hs] at h
      · exact ⟨(r,w),List.mem_cons_self,by change 0<w; linarith,u,hs⟩
      all_goals exact False.elim (ht h)

theorem bothMass (F : RealStock G) (e : Fin G.nE) :
    massAt e false F + massAt e true F = F.load e := by
  induction F with
  | nil => simp [massAt, RealStock.load, Stock.load, Stock.weightWhere]
  | cons z F ih =>
    obtain ⟨r,w⟩ := z
    cases hs : r.commodity.side <;> cases h : r.uses e <;>
      simp [massAt,Stock.weightWhere,RealStock.load,Stock.load,h,hs,← add_assoc,add_left_comm,add_comm] at ih ⊢ <;>
      linarith

/-- From universal fullness and one integral-share stock, obtain the actual
smaller tagged instance with real feasibility, normalized Euler data and
an inherited tight potential. The only external input used here is the
published Γ minimax theorem on free terminal paths. -/
theorem forward_of_universally_full (mm : KarzanovMinMax) (e : Fin G.nE)
    (pos : 0 < G.capacity e) (ho : Minimum.ordinary G (G.edge e).1)
    (ht : Minimum.ordinary G (G.edge e).2) (di : Enlarged.IntegralDegrees G)
    (eu : Enlarged.JointEuler G) (norm : Minimum.Normalized G)
    (full : ∀ F : RealStock G, (∀ z ∈ F, 0 ≤ z.2) → (∀ k, 2*F.amount k = (G.demand k : ℝ)) →
       (∀ j, F.load j ≤ (G.capacity j : ℝ)) → F.load e = (G.capacity e : ℝ))
    (F : RealStock G) (nn : ∀ z ∈ F, 0 ≤ z.2) (hq : ∀ k, 2*F.amount k = (G.demand k : ℝ))
    (hc : ∀ j, F.load j ≤ (G.capacity j : ℝ)) (m : Bool → Nat)
    (share : ∀ s, massAt e s F = (m s : ℝ)) :
    ∃ (B : Bool → Bank) (f : Fin G.nV → Label),
      (∀ s, (B s).mass = m s) ∧ NaturalPins G f ∧ f (G.edge e).1 ≠ f (G.edge e).2 ∧
      (∀ s, 0 < (B s).mass → Crosses s (f (G.edge e).1) (f (G.edge e).2)
        (B s).leftEnd (B s).rightEnd) ∧ 2*mapCost (tagged G e B) f = targetCost (tagged G e B) ∧
      Minimum.key (tagged G e B) < Minimum.key G ∧ Enlarged.IntegralDegrees (tagged G e B) ∧
      Enlarged.JointEuler (tagged G e B) ∧ Minimum.Normalized (tagged G e B) ∧
      Enlarged.FractionallyFeasible (tagged G e B) := by
  obtain ⟨f,pin,cost,price⟩ := full_edge_witness mm (fun j => Nat.cast_nonneg (G.capacity j))
    (terminalCaps_enlarged G di norm.1) ((prescribed_enlarged_iff G).mpr ⟨F,nn,hq,hc⟩)
    e (Nat.cast_pos.mpr pos) (fun R Rn Rq Rc => full R Rn (fun k => by
      have h := Rq k
      unfold enlargedQuota at h
      linarith) Rc)
  have diff : f (G.edge e).1 ≠ f (G.edge e).2 := by
    intro h
    simp [edgePrice,h,(dist_eq_zero _ _).mpr rfl] at price
  have tight : 2 * mapCost G f = targetCost G := by
    change prescribedTarget (enlargedQuota G) = mapCost G f at cost
    rw [← cost]
    simp [prescribedTarget,enlargedQuota,targetCost,Commodity.all]
    ring
  have geom := enlarged_geodesic f pin F nn hq hc tight
  have chooseBank (s : Bool) : ∃ b : Bank, b.mass = m s ∧ (0 < b.mass →
      Crosses s (f (G.edge e).1) (f (G.edge e).2) b.leftEnd b.rightEnd) := by
    by_cases hs : 0 < m s
    · obtain ⟨z,hz,hp,use,side⟩ := mass_witness F e s (by rw [share]; exact Nat.cast_pos.mpr hs)
      obtain ⟨i,j,_,_,cr,_⟩ := orient_crossing e z.1 f pin (geom _ hz hp) use
      rw [side] at cr
      rcases bankPair_ends i j cr.1 with eq | eq
      · refine ⟨⟨bankPair i j,false,m s⟩,rfl,fun _ => ?_⟩
        simpa [Bank.leftEnd,Bank.rightEnd,eq] using cr
      · refine ⟨⟨bankPair i j,true,m s⟩,rfl,fun _ => ?_⟩
        simpa [Bank.leftEnd,Bank.rightEnd,eq] using cr
    · exact ⟨⟨.p01,false,m s⟩,rfl,fun h => False.elim (hs h)⟩
  choose B sizes reps using chooseBank
  have hfull : (B false).mass + (B true).mass = G.capacity e := by
    have hm := bothMass F e
    rw [share,share,full F nn hq hc] at hm
    rw [sizes,sizes]
    exact_mod_cast hm
  obtain ⟨D,E,N⟩ := tagged_induction_data e B hfull di eu norm
  exact ⟨B,f,sizes,pin,diff,reps,tagged_tight _ _ _ pin diff hfull reps tight,
    key_lt _ _ pos ho ht,D,E,N,tagged_fractional _ _ F _ pin diff tight nn hq hc
      (fun s => by rw [sizes,share]) reps⟩

end Multiflow.FullEdgeTags
