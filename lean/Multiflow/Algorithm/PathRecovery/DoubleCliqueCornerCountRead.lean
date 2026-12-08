import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerCopyRead
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitEdgeDecision

/-! Lift a supplied grid optimum of a successful tagged corner using the
given physical path counts. Copies meeting the two active tag edges are
paired in list order, then projected and cut at intermediate terminals. -/
namespace Multiflow.DoubleClique.Island.CornerCountRead
open CornerPackets GeneratorAssembly Sewing RawPaths
open private copy_spec from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerCopyRead
open private length_le_two indicator_hit from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m k : ℕ} {G : Network n m}

private def physical (hk : 0<k) (c : Fin G.nE → ℕ) (e : Fin G.nE) (one : c e=1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool) (f : Pinned G)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (allow : TagColorAllowed (!r) (f.val (G.edge e).1) (f.val (G.edge e).2))
    (expensive : 2 < lengthOf (G:=tagNetwork e red blue) f.val ((leftActive r).natAdd G.nE)+
      lengthOf (G:=tagNetwork e red blue) f.val ((rightActive r).natAdd G.nE))
    (ps : Counts (tagNetwork e red blue))
    (valid : Feasible _ (cornerCapacity c e r) (interpret k ps))
    (gain : value (interpret k ps)=pinnedCost c f+2)
    (eq : value (interpret k ps)=pinnedCost (cornerCapacity c e r) (tagPin e red blue f)) :
    {rs : Counts G // Optimal G c (interpret k rs)} := by
  let H := tagNetwork e red blue
  let d := cornerCapacity c e r
  let F := interpret k ps
  let x := (leftActive r).natAdd G.nE
  let y := (rightActive r).natAdd G.nE
  let P := CornerCopyRead.copies ps
  have data := copy_spec k hk ps
  have pos : (0:ℝ)<k := by exact_mod_cast hk
  have loads (j : Fin H.nE) : ((P.filter fun p => p.uses j).length : ℝ)=(k:ℝ)*load F j := by
    rw [data.2.1,RawPaths.load_interpret,mul_comm (k:ℝ),div_mul_cancel₀ _ pos.ne']
  have price : (((P.map score).sum : ℕ) : ℝ)=(k:ℝ)*value F := by
    rw [data.2.2,RawPaths.value_interpret,mul_comm (k:ℝ),div_mul_cancel₀ _ pos.ne']
  let len := lengthOf (G:=H) f.val
  have ad : Admissible H len := pinned_admissible _ (tagPin e red blue f).property
  have ax := length_le_two (H:=H) f.val x
  have ay := length_le_two (H:=H) f.val y
  have cost : 2<len x+len y := expensive
  have fullx := full_of_positive_price ad valid eq (e:=x) (by linarith : 0<len x)
  have fully := full_of_positive_price ad valid eq (e:=y) (by linarith : 0<len y)
  have cx : d x=1 := by cases r <;> simp [d,x,leftActive,cornerCapacity,Fin.addCases_right]
  have cy : d y=1 := by cases r <;> simp [d,y,rightActive,cornerCapacity,Fin.addCases_right]
  have countx : (P.filter fun p => p.uses x).length=k := by
    have h := loads x
    change load F x=(d x:ℝ) at fullx
    rw [fullx,cx,Nat.cast_one,mul_one] at h
    exact_mod_cast h
  have county : (P.filter fun p => p.uses y).length=k := by
    have h := loads y
    change load F y=(d y:ℝ) at fully
    rw [fully,cy,Nat.cast_one,mul_one] at h
    exact_mod_cast h
  have unique {p : Route H} (hp : p∈P) {a b : Fin 4}
      (ha : p.uses (a.natAdd G.nE)) (hb : p.uses (b.natAdd G.nE)) : a=b := by
    obtain ⟨w,mem,positive⟩ := data.1 p hp
    exact corner_tag_unique c e red blue r (tagPin e red blue f) valid eq expensive mem positive ha hb
  let R := CornerCopyRead.reconcile P (fun j : Fin G.nE => j.castAdd 4) e x y k (by
    intro p hp hx
    cases hy : p.uses y with
    | false => rfl
    | true =>
      have neq : leftActive r ≠ rightActive r := by cases r <;> decide
      exact (neq (unique hp hx hy)).elim) countx county (by
    intro p hp hx hy
    have no (j : Fin 4) (mem : j.natAdd G.nE ∈ p.steps.map Prod.fst) : False := by
      have used : p.uses (j.natAdd G.nE) := List.contains_iff_mem.mpr mem
      obtain ⟨w,hm,pos⟩ := data.1 p hp
      have h := positive_used_capacity valid hm pos used
      simp only [cornerCapacity,Fin.addCases_right] at h
      have active : j=leftActive r ∨ j=rightActive r := by
        cases r <;> fin_cases j <;> simp_all [leftActive,rightActive]
      rcases active with rfl|rfl
      · exact (Bool.noConfusion (used.symm.trans hx))
      · exact (Bool.noConfusion (used.symm.trans hy))
    let walk := CornerWalkRead.plain p no
    let ans := CornerWalkRead.packet walk.val
    exact ⟨ans.val,fun j => (ans.property.1 j).trans_eq ((walk.property _).trans (indicator_hit p j)),
      ans.property.2⟩) (by
    intro p hp hx q hq hy
    let part (b : Bool) := if b then q else p
    have mem (b) : part b∈P := by cases b <;> assumption
    have used (b) : (part b).uses ((tagIndex b (!r)).natAdd G.nE) := by
      have ix : tagIndex false (!r)=leftActive r := by cases r <;> rfl
      have iy : tagIndex true (!r)=rightActive r := by cases r <;> rfl
      cases b
      · simpa only [part,cond_false,ix] using hx
      · simpa only [part,cond_true,iy] using hy
    let both := CornerWalkRead.join e red blue (!r) part used (fun b _ h => unique (mem b) h (used b))
    let ans := CornerWalkRead.packet both.walk
    refine ⟨ans.val,fun j => ?_,?_⟩
    · apply (ans.property.1 j).trans
      rw [both.price,indicator_hit,indicator_hit]
      change hit p (j.castAdd 4)+(if e=j then 1 else 0)+hit q (j.castAdd 4) ≤ _
      by_cases h : e=j <;> simp [h,Ne.symm, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · have h : ∀ b, supported F (part b) := fun b => data.1 _ (mem b)
      choose mass hm positive using h
      have reward := (recovered_pair_reward_of_allowed e f red blue banks (!r) allow valid eq
        part mass hm positive used both.ends both.correct).2.le
      exact reward.trans (Nat.add_le_add_right ans.property.2 2))
  let output := R.val.map (fun p => (p,1))
  have interpretation : interpret k output=unitStock k R.val := by
    simp [interpret,output,unitStock,List.map_map,Function.comp_def]
  refine ⟨output,interpretation.symm ▸ (unitPacket_tight hk c R.val (lengthOf f.val)
    (pinned_admissible _ f.property) ?_ ?_).1⟩
  · intro j
    apply (R.property.1 j).trans
    have cap := valid.2 (j.castAdd 4)
    change load F (j.castAdd 4)≤(cornerCapacity c e r (j.castAdd 4):ℝ) at cap
    have h := mul_le_mul_of_nonneg_left cap pos.le
    rw [←loads] at h
    by_cases isCut : j=e
    · subst j
      simp [cornerCapacity,Fin.addCases_left,one] at h ⊢
      exact h
    · simp [cornerCapacity,Fin.addCases_left,isCut] at h ⊢
      exact_mod_cast h
  · have rr : (((P.map score).sum : ℕ):ℝ) ≤ (((R.val.map score).sum : ℕ):ℝ)+2*(k:ℝ) := by
      exact_mod_cast R.property.2
    rw [price] at rr
    change value F=pinnedCost c f+2 at gain
    rw [gain] at rr
    change (k:ℝ)*pinnedCost c f≤(((R.val.map score).sum : ℕ):ℝ)
    linarith

/-- Every tested legal color can reverse an actual child table at the same
denominator. The real flow proving that the color passed is proof-only. -/
def liftPass (hk : 0<k) (c : Fin G.nE → ℕ) (e : Fin G.nE) (one : c e=1)
    (red : Bool → Fin n) (blue : Bool → Fin m) (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) (pass : UnitEdgeDecision.Pass c e red blue f r)
    (answer : {ps : Counts (tagNetwork e red blue) // Optimal _ (cornerCapacity c e r) (interpret k ps)}) :
    {ps : Counts G // Optimal G c (interpret k ps)} := by
  let S := interpret k answer.val
  have offset := TagRewards.bankShape_offset c e one red blue f banks (if r then 1 else 0)
  have expensive := active_tags_expensive c e one red blue r f priced offset
  rw [taggedPrice_corner] at offset
  have gain : value S=pinnedCost c f+2 := by
    obtain ⟨_,F,nn,cap,ge⟩ := pass
    have bound := weakDuality (pinned_admissible (tagPin e red blue f).val (tagPin e red blue f).property)
      answer.property.1
    change value S ≤ pinnedCost (cornerCapacity c e r) (tagPin e red blue f) at bound
    exact (bound.trans_eq offset).antisymm (ge.trans (answer.property.2 F ⟨nn,cap⟩))
  exact physical hk c e one red blue r f banks pass.1 expensive answer.val answer.property.1 gain
    (gain.trans offset.symm)

end Multiflow.DoubleClique.Island.CornerCountRead
