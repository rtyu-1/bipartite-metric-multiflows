import Multiflow.Center.TerminalArms.DoubleCliqueTwoArmSmooth
import Multiflow.Complexity.Recursion.DoubleCliquePersistentScan

/-! Suppressing a unit pair preserves all three pairing prices away from
the two touched tips. Removing loops preserves every cached fork failure
on networks of ordinary degree at most four. -/
namespace Multiflow.DoubleClique.Island.SmoothForkCache
open ForkValueScan EdgePriceQuery PairRowsRead PersistentForkLoop
open private star chords bill_split from Multiflow.Complexity.Recursion.DoubleCliquePersistentScan
open private extend bills restriction_bound strip_eq strip_degrees strip_pin from Multiflow.Center.TerminalArms.DoubleCliqueTwoArmSmooth
open private ticks degree_ticks from Multiflow.Existence.Splitting.DoubleCliqueForkRows
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}

private theorem no_center (P : ForkRows 1 G c v) (e : Fin (graph P).nE) (live : 0<cap P e)
    (x y : Fin G.nV) (joins : (graph P).Joins e x y) : x≠v ∧ y≠v := by
  revert live joins
  refine Fin.addCases (fun j => ?_) (fun j => ?_) e
  · intro live joins
    by_cases keep : ForkRows.kept (v:=v) j
    · have both : G.Joins j x y := by simpa [Network.Joins,graph] using joins
      rcases both with h|h <;> simpa [ForkRows.kept,h,and_comm] using keep
    · simp [cap,keep] at live
  · intro _ joins
    rcases joins with h|h <;> simp [graph] at h <;> obtain ⟨rfl,rfl⟩ := h
    · exact ⟨P.away _,P.away _⟩
    · exact ⟨P.away _,P.away _⟩

private theorem pull (P : ForkRows 1 G c v) (far : ∀ i,P.neighbor i≠w)
    (Q : FourFork (graph P) (cap P) w) : ∃ D : FourFork G c w,D.neighbor=Q.neighbor := by
  have dist := (no_center P _ (by rw [Q.live]; decide) _ _ (Q.joined (0,false))).1
  have old (i : FourPorts) : ∃ e : Fin G.nE, e.castAdd 1 = Q.arm i := by
    have id (j : Fin (G.nE+1)) : (graph P).Joins j w (Q.neighbor i) → ∃ e : Fin G.nE,e.castAdd 1=j := by
      refine Fin.addCases (fun e _ => ⟨e,rfl⟩) (fun k joins => ?_) j
      rcases joins with h|h
      · exact (far (k,false) (by simpa [graph] using congrArg Prod.fst h)).elim
      · exact (far (k,true) (by simpa [graph] using congrArg Prod.snd h)).elim
    exact id _ (Q.joined i)
  choose arm key using old
  have kept (e : Fin G.nE) (hc : 0<c e) (hw : (G.edge e).1=w ∨ (G.edge e).2=w) : ForkRows.kept (v:=v) e := by
    by_contra h
    have hv : (G.edge e).1=v ∨ (G.edge e).2=v := by unfold ForkRows.kept at h; tauto
    obtain ⟨i,rfl⟩ := P.cover e hc hv
    rcases P.joined i with h|h <;> simp [h,Ne.symm dist,far] at hw
  refine ⟨{ordinary:=Q.ordinary,arm:=⟨arm,?_⟩,neighbor:=Q.neighbor,live:=?_,away:=Q.away,joined:=?_,cover:=?_},rfl⟩
  · intro i j h
    exact Q.arm.injective ((key i).symm.trans ((congrArg (Fin.castAdd 1) h).trans (key j)))
  · intro i
    have h := Q.live i
    rw [←key i] at h
    by_cases keep : ForkRows.kept (v:=v) (arm i)
    · simpa [cap,keep] using h
    · simp [cap,keep] at h
  · intro i
    have h := Q.joined i
    rw [←key i] at h
    simpa [Network.Joins,graph] using h
  · intro e hc hw
    have keep := kept e hc hw
    obtain ⟨i,eq⟩ := Q.cover (e.castAdd 1) (by simpa [cap,keep] using hc) (by simpa [graph] using hw)
    exact ⟨i,Fin.castAdd_inj.mp ((key i).trans eq)⟩

private theorem min_move {H J : Network n m} {d : Fin H.nE→ℕ} {e : Fin J.nE→ℕ}
    (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (law : ∀ K,ExactValue K (W K))
    (down : ∀ a : Pinned H,∃ b : Pinned J,bill e b≤bill d a)
    (up : ∀ b : Pinned J,∃ a : Pinned H,bill d a≤bill e b) : W H d=W J e := by
  obtain ⟨a,ma,va⟩ := law H d
  obtain ⟨b,mb,vb⟩ := law J e
  obtain ⟨p,pc⟩ := up b
  obtain ⟨q,qc⟩ := down a
  exact va.trans ((((minimum_iff _ _).mp ma p).trans pc).antisymm
    (((minimum_iff _ _).mp mb q).trans qc)) |>.trans vb.symm

private theorem agree {H : Network n m} {d : Fin H.nE→ℕ} {y : Fin H.nV}
    (A : FourFork G c w) (B : FourFork H d y) (a : Pinned G) (b : Pinned H)
    (ctr : a.val w=b.val y) (tip : ∀ i,a.val (A.neighbor i)=b.val (B.neighbor i)) :
    star A a=star B b ∧ chords A a=chords B b := by
  constructor
  · exact Finset.sum_congr rfl (fun i _ => congrArg₂ siteDist ctr (tip i))
  · exact Finset.sum_congr rfl (fun i _ => congrArg₂ siteDist (tip (i,false)) (tip (i,true)))

set_option maxHeartbeats 1600000 in
/-- A suppressed pair makes exactly its two tips pending. All other
ordered four-port tests reuse the old failed result. -/
theorem pair (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (law : ∀ K,ExactValue K (W K))
    (P : ForkRows 1 G c v) (vs : List (Fin G.nV)) (old : Cached W G c vs) :
    Cached W (graph P) (cap P) (P.neighbor (0,false)::P.neighbor (0,true)::vs) := by
  intro w miss Q
  have far (i : Fin 1 × Bool) : P.neighbor i≠w := by
    obtain ⟨i,b⟩ := i
    obtain rfl := Subsingleton.elim i 0
    cases b <;> apply Ne.symm <;> simpa using fun eq => miss (by simp [eq])
  have past : w∉vs := fun h => miss (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  obtain ⟨D,neigh⟩ := pull P far Q
  have keep (i) := no_center P _ (by rw [Q.live]; decide) _ _ (Q.joined i)
  rw [←old w past D]
  unfold queryScan
  rw [TwoArmSmooth.scalar P W law]
  apply congrArg (choose _)
  funext i
  let A := D.permuted (permutation i)
  let B := Q.permuted (permutation i)
  have tips (j) : A.neighbor j=B.neighbor j := congrFun neigh _
  have before (a : Pinned G) :=
    agree A B a (show Pinned (graph P) from a) rfl (fun j => congrArg a.val (tips j))
  have after (b : Pinned (graph P)) := agree A B (extend P b) b
    (by simp [extend,(keep (0,false)).1]) (fun j => by
      rw [tips j]; exact if_neg (keep _).2)
  apply Eq.symm
  apply min_move W law
  · intro a
    refine ⟨a,?_⟩
    change bill (queryCapacity B) a≤bill (queryCapacity A) a
    have h := bill_split A a
    have t := bill_split B a
    have bound := restriction_bound P a
    rw [(before a).1,(before a).2] at h
    dsimp only at h bound
    omega
  · intro b
    refine ⟨(show Pinned G from extend (G:=G) P b),?_⟩
    change bill (queryCapacity A) (extend (G:=G) P b)≤bill (queryCapacity B) b
    have h := bill_split A (extend (G:=G) P b)
    have t := bill_split B b
    rw [(after b).1,(after b).2,bills] at h
    omega

private theorem four_degree {d : Fin G.nE→ℕ} (Q : FourFork G d w) : degree G d w=4 := by
  rw [degree_ticks,←Q.asRows.sum_partition]
  have kept (e : Fin G.nE) : (if ForkRows.kept (v:=w) e then d e*ticks w (G.edge e) else 0)=0 := by
    by_cases h : ForkRows.kept (v:=w) e
    · simp [h,ticks,h.1,h.2]
    · simp [h]
  have atArm (i) : ticks w (G.edge (Q.asRows.arm i))=1 := by
    rcases Q.joined i with h|h <;> simp [FourFork.asRows,h,ticks,Q.away]
  simp [kept,atArm]

/-- No surviving four-arm center could have had an extra positive loop
under the degree-four ceiling. Its ordered pairing bills are unchanged. -/
theorem strip (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (law : ∀ K,ExactValue K (W K))
    (four : ∀ x,CutParity.Ordinary G x → degree G c x≤4)
    (vs : List (Fin G.nV)) (old : Cached W G c vs) : Cached W G (TwoArmSmooth.strip G c) vs := by
  intro w miss Q
  have size := four_degree Q
  have bound := four w Q.ordinary
  have degrees := strip_degrees (c:=c) w
  have live (e) (pos : 0<c e) (ends : (G.edge e).1=w ∨ (G.edge e).2=w) : (G.edge e).1≠(G.edge e).2 := by
    intro loop
    have flat : G.edge e=(w,w) := Prod.ext (by rcases ends with h|h <;> simp_all) (by rcases ends with h|h <;> simp_all)
    have term := Finset.single_le_sum (f:=fun j => if G.edge j=(w,w) then c j else 0)
      (fun i (_ : i∈Finset.univ) => Nat.zero_le _) (Finset.mem_univ e)
    simp [flat] at term
    omega
  let D : FourFork G c w :=
    {ordinary:=Q.ordinary,arm:=Q.arm,neighbor:=Q.neighbor,away:=Q.away,joined:=Q.joined,
     live:=fun i => by have h := Q.live i; rw [strip_eq] at h; split at h <;> omega
     cover:=fun e pos ends => Q.cover e (by simpa [strip_eq,live e pos ends] using pos) ends}
  rw [←old w miss D]
  unfold queryScan
  rw [TwoArmSmooth.strip_scalar W law]
  apply congrArg (choose _)
  funext i
  let A := D.permuted (permutation i)
  let B := Q.permuted (permutation i)
  have bills_eq (a : Pinned G) : bill (TwoArmSmooth.strip G c) a=bill c a := by
    have h : (bill (TwoArmSmooth.strip G c) a:ℝ)=(bill c a:ℝ) := by rw [bill_cast,bill_cast,strip_pin]
    exact_mod_cast h
  have cost (a : Pinned G) : bill (queryCapacity B) a=bill (queryCapacity A) a := by
    have h := bill_split B a
    rw [bills_eq] at h
    exact Nat.add_right_cancel (h.trans (bill_split A a).symm)
  exact min_move W law (fun a => ⟨a,(cost a).symm.le⟩) (fun a => ⟨a,(cost a).le⟩)

end Multiflow.DoubleClique.Island.SmoothForkCache
