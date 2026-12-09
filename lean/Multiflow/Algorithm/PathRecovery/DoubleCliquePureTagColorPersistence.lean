import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerColorLedger

/-! A passed physical tag can lift a grid optimum without increasing either
color load on any other old slot. In particular, a formerly frozen unit
retains both half shares on the child. -/
namespace Multiflow.DoubleClique.Island.CornerColorLedger
open CornerPackets Sewing
open private indicator_hit length_le_two hit_sum from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m k : ℕ} {G H : Network n m}

private def fee (e : Fin G.nE) (color : Bool) (i : Fin G.nE × Option Bool) :=
  if i.1=e ∧ (i.2=none ∨ i.2=some color) then 1 else 0

private theorem total_color (qs : List (Route G)) (j : Fin G.nE) (a b : Bool)
    (same : ∀ p∈qs,terminalBlue p.src=a) :
    total qs (charge · j (some b))=if a=b then bill qs j else 0 := by
  induction qs with
  | nil => simp [bill]
  | cons p qs ih =>
    have tl := ih (fun q mem => same q (.tail _ mem))
    rw [total_cons,tl]
    by_cases eq : a=b <;> simp [charge,same p List.mem_cons_self,eq,bill,←count_route]

private theorem per_pair {e : Fin G.nE} {red : Bool→Fin n} {blue : Bool→Fin m}
    (ord : IsOrdinaryEdge G e) (c : Bool) (p : Bool→Route (tagNetwork e red blue))
    (roots : ∀ b,terminalBlue (p b).src=c ∧ terminalBlue (p b).dst=c)
    (qs : List (Route G)) (budget : ∀ j,bill qs j≤hit (p false) (j.castAdd 4)+hit (p true) (j.castAdd 4)+
        (if j=e then 1 else 0)) (i : Fin G.nE × Option Bool) :
    total qs (charge · i.1 i.2) ≤ charge (p false) (i.1.castAdd 4) i.2+
      charge (p true) (i.1.castAdd 4) i.2+fee e c i := by
  obtain ⟨j,_|b⟩ := i
  · simpa [charge,total_hit,fee] using budget j
  · have same := CornerColorPackets.paired_color ord c p roots qs budget
    change total qs (charge · j (some b))≤_
    rw [total_color qs j c b same]
    by_cases eq : c=b
    · subst b
      simpa [charge,fee,(roots false).1,(roots true).1] using budget j
    · simp [charge,fee,eq,(roots false).1,(roots true).1]

noncomputable def traffic (F : Stock G) (j : Fin G.nE) : Option Bool → ℝ
  | none => load F j
  | some b => tagColorLoad F j (fun p => terminalBlue p.src) b

private theorem sum_traffic (F : Stock G) (j : Fin G.nE) (b : Option Bool) :
    (F.map (fun z => z.2*(charge z.1 j b:ℝ))).sum=traffic F j b := by
  induction F with
  | nil => cases b <;> rfl
  | cons z F ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases b with
    | none => cases h : z.1.uses j <;> simp [traffic,charge,load,hit,h]
    | some b =>
      change z.2*(charge z.1 j (some b):ℝ)+traffic F j (some b)=
        (if z.1.uses j=true ∧ terminalBlue z.1.src=b then 1 else 0)*z.2+traffic F j (some b)
      cases h : z.1.uses j <;> by_cases co : terminalBlue z.1.src=b <;> simp [charge,hit,h,co]

private theorem unit_traffic (qs : List (Route G)) (j : Fin G.nE) (b : Option Bool) :
    traffic (unitStock k qs) j b=(total qs (charge · j b):ℕ)/(k:ℝ) := by
  rw [←sum_traffic]
  induction qs with
  | nil => simp [unitStock]
  | cons p qs ih =>
    change (1/(k:ℝ))*(charge p j b:ℝ)+(List.map (fun z => z.2*(charge z.1 j b:ℝ)) (unitStock k qs)).sum = ((charge p j b+total qs (charge · j b):ℕ):ℝ)/(k:ℝ)
    rw [ih,Nat.cast_add,add_div]
    ring

/-- One list of parent routes serves every retained edge and both colors.
On the replaced slot only the restored color can acquire a unit. -/
theorem lift (hk : 0<k) (c : Fin G.nE→ℕ) (e : Fin G.nE)
    (ord : IsOrdinaryEdge G e) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) (pass : UnitEdgeDecision.Pass c e red blue f r)
    (F : Stock (tagNetwork e red blue)) (opt : Optimal _ (cornerCapacity c e r) F) (grid : OnGrid k F) :
    ∃ A : Stock G,Optimal G c A ∧ OnGrid k A ∧
      ∀ j b,traffic A j b≤traffic F (j.castAdd 4) b+(fee e (!r) (j,b):ℕ) := by
  let H := tagNetwork e red blue
  let d := cornerCapacity c e r
  let tag (b : Bool) := if b then (rightActive r).natAdd G.nE else (leftActive r).natAdd G.nE
  have offset := TagRewards.bankShape_offset c e one red blue f banks (if r then 1 else 0)
  have expensive := active_tags_expensive c e one red blue r f priced offset
  rw [taggedPrice_corner] at offset
  have gain : value F=pinnedCost c f+2 := by
    obtain ⟨_,K,nn,cap,ge⟩ := pass
    have bound := weakDuality (pinned_admissible (tagPin e red blue f).val (tagPin e red blue f).property) opt.1
    exact (bound.trans_eq offset).antisymm (ge.trans (opt.2 K ⟨nn,cap⟩))
  have eq := gain.trans offset.symm
  have full (b : Bool) : load F (tag b)=1 := by
    let len := lengthOf (G:=H) f.val
    have price : 2<len (tag false)+len (tag true) := expensive
    have l := length_le_two (H:=H) f.val (tag false)
    have h := length_le_two (H:=H) f.val (tag true)
    change len (tag false)≤2 at l
    change len (tag true)≤2 at h
    have pos : 0<len (tag b) := by cases b <;> linarith
    have tight := full_of_positive_price (pinned_admissible _ (tagPin e red blue f).property) opt.1 eq pos
    have cap : d (tag b)=1 := by cases b <;> cases r <;> simp [tag,d,leftActive,rightActive,cornerCapacity,Fin.addCases_right]
    exact tight.trans (by exact_mod_cast cap)
  obtain ⟨P,supp,test⟩ := copies_of_onGrid hk F grid
  have metric (s : Route H→ℕ) : ((total P s:ℕ):ℝ)=(k:ℝ)*(F.map fun z => z.2*(s z.1:ℝ)).sum := by
    simpa [total] using test (fun p => (s p:ℝ))
  have loads (j : Fin H.nE) (b : Option Bool) :
      ((total P (charge · j b):ℕ):ℝ)=(k:ℝ)*traffic F j b := (metric _).trans (by rw [sum_traffic])
  have price : ((total P score:ℕ):ℝ)=(k:ℝ)*value F := by simpa [value,score,mul_comm] using metric score
  have count (b : Bool) : (P.filter (fun p => p.uses (tag b))).length=k := by
    have h := loads (tag b) none
    change (((P.map (hit · (tag b))).sum:ℕ):ℝ)=(k:ℝ)*load F (tag b) at h
    rw [full,mul_one,hit_sum] at h
    exact_mod_cast h
  have unique {p : Route H} (hp : p∈P) {a b : Fin 4}
      (ha : p.uses (a.natAdd G.nE)) (hb : p.uses (b.natAdd G.nE)) : a=b := by
    obtain ⟨w,hm,pos⟩ := supp p hp
    exact corner_tag_unique c e red blue r (tagPin e red blue f) opt.1 eq expensive hm pos ha hb
  let input (p : Route H) (i : Fin G.nE × Option Bool) := charge p (i.1.castAdd 4) i.2
  let output (p : Route G) (i : Fin G.nE × Option Bool) := charge p i.1 i.2
  obtain ⟨R,budget,rewards⟩ := reconcile input output score score (fee e (!r)) P
      (fun p b => p.uses (tag b)) k (by
    intro p hp hx
    cases hy : p.uses (tag true) with
    | false => exact hy
    | true =>
      have neq : leftActive r≠rightActive r := by cases r <;> decide
      exact (neq (unique hp hx hy)).elim) count (by
    intro p hp hx hy
    have old (a : Fin 4) (mem : a.natAdd G.nE∈p.steps.map Prod.fst) : False := by
      have use := List.contains_iff_mem.mpr mem
      obtain ⟨w,hm,pos⟩ := supp p hp
      have live := positive_used_capacity opt.1 hm pos use
      simp only [cornerCapacity,Fin.addCases_right] at live
      have active : a=leftActive r ∨ a=rightActive r := by cases r <;> fin_cases a <;> simp_all [leftActive,rightActive]
      rcases active with rfl|rfl
      · exact Bool.noConfusion (use.symm.trans hx)
      · exact Bool.noConfusion (use.symm.trans hy)
    let q := CornerColorPackets.plain p old
    refine ⟨[q.val],fun i => ?_,?_⟩
    · obtain ⟨j,_|b⟩ := i <;> simp [total,input,output,charge,hit,q.property.1,q.property.2.2]
    · simp [total,score,q.property.1,q.property.2.1]) (by
    intro p hp hx q hq hy
    let part (b : Bool) := if b then q else p
    have mem (b) : part b∈P := by cases b <;> assumption
    have used (b) : (part b).uses ((tagIndex b (!r)).natAdd G.nE)=true := by
      have ix : tagIndex false (!r)=leftActive r := by cases r <;> rfl
      have iy : tagIndex true (!r)=rightActive r := by cases r <;> rfl
      cases b
      · simpa only [part,cond_false,ix] using hx
      · simpa only [part,cond_true,iy] using hy
    obtain ⟨other,ends,w,prices⟩ := recover_corner_pair e red blue (!r) part used (fun b _ h => unique (mem b) h (used b))
    obtain ⟨qs,cap,reward⟩ := packet_of_walk w (fun j => hit p (j.castAdd 4)+hit q (j.castAdd 4)+if j=e then 1 else 0) (by
      intro j
      rw [prices,indicator_hit,indicator_hit]
      change hit p (j.castAdd 4)+(if e=j then 1 else 0)+hit q (j.castAdd 4)≤_
      by_cases h : j=e
      · simp [h,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      · simp [h,Ne.symm h])
    choose mass hm pos using (fun b => supp (part b) (mem b))
    have earn := recovered_pair_reward_of_allowed e f red blue banks (!r) pass.1 opt.1 eq part mass hm pos used other ends
    have strong : score (part false)+score (part true)=4 := earn.2.trans (by rw [earn.1])
    have roots := CornerColorPackets.paired_input_colors (!r) part used strong
    exact ⟨qs,per_pair ord (!r) part roots qs cap,earn.2.le.trans (Nat.add_le_add_right reward 2)⟩)
  have pos : 0<(k:ℝ) := by exact_mod_cast hk
  have cost (j : Fin G.nE) (b : Option Bool) : traffic (unitStock k R) j b ≤
      traffic F (j.castAdd 4) b+(fee e (!r) (j,b):ℕ) := by
    rw [unit_traffic,div_le_iff₀ pos,add_mul]
    have h := budget (j,b)
    have lifted : ((total R (charge · j b):ℕ):ℝ) ≤ (total P (charge · (j.castAdd 4) b):ℕ)+
        (k:ℝ)*(fee e (!r) (j,b):ℕ) := by exact_mod_cast h
    rw [loads] at lifted
    simpa [mul_comm] using lifted
  have tight := unitPacket_tight hk c R (lengthOf f.val) (pinned_admissible _ f.property) (by
    intro j
    have h := budget (j,none)
    change total R (hit · j)≤total P (charge · (j.castAdd 4) none)+k*fee e (!r) (j,none) at h
    rw [total_hit] at h
    apply h.trans
    have child := opt.1.2 (j.castAdd 4)
    have room := mul_le_mul_of_nonneg_left child pos.le
    change (k:ℝ)*traffic F (j.castAdd 4) none ≤ _ at room
    rw [←loads] at room
    by_cases same : j=e
    · subst j
      simp [fee,cornerCapacity,Fin.addCases_left,one] at room ⊢
      exact_mod_cast room
    · simp [fee,cornerCapacity,Fin.addCases_left,same] at room ⊢
      exact_mod_cast room) (by
    have rr : ((total P score:ℕ):ℝ) ≤ (total R score:ℕ)+2*(k:ℝ) := by exact_mod_cast rewards
    rw [price,gain,mul_add] at rr
    change (k:ℝ)*pinnedCost c f≤(total R score:ℕ)
    linarith)
  exact ⟨_,tight.1,tight.2.1,cost⟩

end Multiflow.DoubleClique.Island.CornerColorLedger
