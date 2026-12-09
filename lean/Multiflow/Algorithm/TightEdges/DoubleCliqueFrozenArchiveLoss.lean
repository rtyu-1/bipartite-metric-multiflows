import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPositive
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenArm
import Multiflow.Algorithm.PathRecovery.DoubleCliquePairArchive

/-! Count the recorded slots that subsequently lose capacity. A real
four-arm split retires at most four, a two-arm suppression at most two,
and neither a successful pure tag nor loop stripping kills a frozen unit. -/
namespace Multiflow.DoubleClique.Island.FrozenEdgeArchive.Archive
open FrozenColorCache ForkValueScan EdgePriceQuery PairRowsRead
open private strip_eq from Multiflow.Center.TerminalArms.DoubleCliqueTwoArmSmooth
variable {n m r : ℕ} {G H : Network n m} {c : Fin G.nE→ℕ} {d : Fin H.nE→ℕ}

def dead (a : Archive G c) : Finset ℕ :=
  a.ids.filter fun i => ∃j : Fin G.nE,j.val=i ∧ c j=0

def live (a : Archive G c) : Finset ℕ := a.ids\a.dead

theorem dead_iff (a : Archive G c) (j : Fin G.nE) :
    j.val∈a.dead ↔ j.val∈a.ids ∧ c j=0 := by
  simp only [dead,Finset.mem_filter]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨j,rfl,h⟩⟩
  rintro ⟨w,eq,h⟩
  exact Fin.ext eq ▸ h

theorem dead_live (a : Archive G c) : a.dead.card+a.live.card=a.ids.card := by
  rw [live,Nat.add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

theorem live_iff (a : Archive G c) (j : Fin G.nE) :
    j.val∈a.live ↔ j.val∈a.ids ∧ 0<c j := by
  rw [live,Finset.mem_sdiff,dead_iff]
  constructor
  · rintro ⟨mem,off⟩
    exact ⟨mem,Nat.pos_of_ne_zero (fun z => off ⟨mem,z⟩)⟩
  · rintro ⟨mem,pos⟩
    exact ⟨mem,fun h => pos.ne' h.2⟩

theorem live_positive (hn : 0<n) (hm : 0<m) (a : Archive G c) (unit : ∀i,c i≤1)
    (j : Fin G.nE) (mem : j.val∈a.live) : IsOrdinaryEdge G j ∧ 0<cutLength c j := by
  obtain ⟨stored,pos⟩ := (live_iff a j).mp mem
  exact ⟨FrozenColorCache.ordinary hn hm c j (a.sound j stored pos),archived_live hn hm a unit j stored pos⟩

theorem none_live (hn : 0<n) (hm : 0<m) (a : Archive G c) (unit : ∀i,c i≤1)
    (zero : ∀ j,IsOrdinaryEdge G j → 0<c j → cutLength c j=0) : a.live=∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro i mem
  let j : Fin G.nE := ⟨i,a.inside i (Finset.mem_sdiff.mp mem).1⟩
  have pos := live_positive hn hm a unit j mem
  exact pos.2.ne' (zero j pos.1 ((live_iff a j).mp mem).2)

/-- Charge surviving archive entries to the actual cut list, including
when a stopped graph has both empty and nonempty components. -/
theorem live_le_cut (hn : 0<n) (hm : 0<m) (a : Archive G c) (unit : ∀j,c j≤1)
    (edges : List (Fin G.nE))
    (covers : ∀j,IsOrdinaryEdge G j → 0<c j → 0<cutLength c j → j∈edges) :
    a.live.card≤edges.length := by
  have sub : a.live⊆edges.toFinset.image Fin.val := by
    intro i mem
    let j : Fin G.nE := ⟨i,a.inside i (Finset.mem_sdiff.mp mem).1⟩
    have p := live_positive hn hm a unit j mem
    exact Finset.mem_image.mpr ⟨j,List.mem_toFinset.mpr (covers j p.1 ((live_iff a j).mp mem).2 p.2),rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (List.toFinset_card_le _))

@[simp] theorem empty_dead : (empty G c).dead=∅ := by simp [dead,empty]

theorem add_dead (a : Archive G c) (newly : Finset (Fin G.nE)) (safe : ∀j∈newly,Frozen c j)
    (on : ∀j∈newly,0<c j) : (a.add newly safe).dead=a.dead := by
  ext i
  simp only [dead,Finset.mem_filter,add_ids,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨past|⟨j,mem,eq⟩,w,hw,zero⟩
    · exact ⟨past,w,hw,zero⟩
    · have he : j=w := Fin.ext (eq.trans hw.symm)
      exact False.elim ((on j mem).ne' (he ▸ zero))
  · rintro ⟨past,rest⟩;exact ⟨Or.inl past,rest⟩

private theorem loss (a : Archive G c) (b : Archive H d) (ids : b.ids=a.ids)
    (lift : Fin G.nE→Fin H.nE) (fixed : ∀j,(lift j).val=j.val) (removed : Finset ℕ)
    (kill : ∀j,j.val∈a.ids → 0<c j → d (lift j)=0 → j.val∈removed) :
    b.dead.card≤a.dead.card+removed.card := by
  have sub : b.dead⊆a.dead∪removed := by
    intro i hi
    have bi := (Finset.mem_filter.mp hi).1
    rw [ids] at bi
    let j : Fin G.nE := ⟨i,a.inside i bi⟩
    have mem : (lift j).val∈b.dead := fixed j ▸ hi
    have zero := ((dead_iff b _).mp mem).2
    by_cases off : c j=0
    · exact Finset.mem_union_left _ ((dead_iff a j).mpr ⟨bi,off⟩)
    · exact Finset.mem_union_right _ (kill j bi (Nat.pos_of_ne_zero off) zero)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le ..)

private theorem row_loss (a : Archive G c) (b : Archive H d) (ids : b.ids=a.ids) {v} (P : ForkRows r G c v)
    (lift : Fin G.nE→Fin H.nE) (fixed : ∀j,(lift j).val=j.val)
    (keep : ∀j,ForkRows.kept (v:=v) j → d (lift j)=c j) : b.dead.card≤a.dead.card+2*r := by
  let removed := Finset.univ.image (fun i : Fin r×Bool => (P.arm i).val)
  have nc : removed.card≤2*r := (Finset.card_image_le).trans_eq (by simp [Nat.mul_comm])
  apply (loss a b ids lift fixed removed ?_).trans (Nat.add_le_add_left nc _)
  intro j _ live gone
  by_cases still : ForkRows.kept (v:=v) j
  · exact (live.ne' ((keep j still).symm.trans gone)).elim
  · have incident : (G.edge j).1=v ∨ (G.edge j).2=v := by
      by_cases first : (G.edge j).1=v
      · exact Or.inl first
      · exact Or.inr (by by_contra h;exact still ⟨first,h⟩)
    obtain ⟨i,eq⟩ := P.cover j live incident
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,congrArg Fin.val eq⟩

theorem fork_dead (a : Archive G c) {v} (P : FourFork G c v)
    (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H,ExactValue H (W H))
    (dual : ∀ H : Network n m,PinnedDuality H) (same : W (queryGraph P) (queryCapacity P)=W G c)
    (unit : ∀e,c e≤1) : (a.fork P W exactW dual same unit).dead.card≤a.dead.card+4 := by
  apply row_loss a (a.fork P W exactW dual same unit) rfl P.asRows (fun j => j.castAdd 2) (fun _ => rfl)
  intro j keep;simp [queryCapacity,keep]

theorem pair_dead (a : Archive G c) {v} (P : ForkRows r G c v)
    (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H,ExactValue H (W H))
    (dual : ∀ H : Network n m,PinnedDuality H) (same : W (graph P) (cap P)=W G c)
    (unit : ∀e,c e≤1) : (a.pair P W exactW dual same unit).dead.card≤a.dead.card+2*r := by
  apply row_loss a (a.pair P W exactW dual same unit) rfl P (fun j => j.castAdd r) (fun _ => rfl)
  intro j keep;simp [cap,keep]

theorem tag_dead (a : Archive G c) (hn : 0<n) (hm : 0<m) (e : Fin G.nE) (unit : ∀j,c j≤1)
    (ord : IsOrdinaryEdge G e) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) (pass : UnitEdgeDecision.Pass c e red blue f r) :
    (a.tag e unit ord one red blue f priced banks r pass).dead.card≤a.dead.card := by
  let b := a.tag e unit ord one red blue f priced banks r pass
  have estimate := loss a b rfl (fun j => j.castAdd 4) (fun _ => rfl) ∅ (fun j mem live gone => by
    by_cases eq : j=e
    · subst j
      exact (no_pass hn hm e (a.sound e mem live) ord one red blue f priced banks r pass).elim
    · simp only [cornerCapacity,Fin.addCases_left,eq,if_false] at gone
      exact (live.ne' gone).elim)
  simpa only [Finset.card_empty,Nat.add_zero] using estimate

theorem strip_dead (a : Archive G c) (hn : 0<n) (hm : 0<m) (unit : ∀j,c j≤1) :
    (a.strip hn hm).dead.card≤a.dead.card := by
  have estimate := loss a (a.strip hn hm) rfl id (fun _ => rfl) ∅ (fun j mem pos zero => by
    by_cases loop : (G.edge j).1=(G.edge j).2
    · have priced := archived_live hn hm a unit j mem pos
      exact (priced.ne' ((cutLength_zero_iff c j).mpr fun _ _ => congrArg _ loop)).elim
    · change TwoArmSmooth.strip G c j=0 at zero
      rw [strip_eq,if_neg loop] at zero
      exact (pos.ne' zero).elim)
  simpa only [Finset.card_empty,Nat.add_zero] using estimate

open FrozenBatchSelector FrozenBatchPhase PersistentForkLoop
open private ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork

theorem read_dead (hn : 2≤n) (hm : 2≤m) (o : Output n m)
    (unit : ∀ j,o.capacity j≤1) (eu : InnerEuler o.graph o.capacity)
    (a : Archive o.graph o.capacity) (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) :
    (read hn hm o unit eu a S room).next.dead=a.dead := by
  let owners := OptimizedPricing.SparseNewton.Prepared.ownerTable o.graph
  let U := (ordinaryList o.graph owners.value).toFinset.filter fun j => o.capacity j=1 ∧ j.val∉a.ids
  have elig (j) (h : j∈U) : IsOrdinaryEdge o.graph j ∧ o.capacity j=1 := by
    have hi := Finset.mem_filter.mp h
    exact ⟨(ordinaryList_spec j).mp (List.mem_toFinset.mp hi.1),hi.2.1⟩
  let sel := select hn hm o unit S room U elig
  apply a.add_dead sel.retired (fun j hj => sel.safe j hj eu)
  intro j hj
  rw [(elig j (sel.inSet hj)).2]
  decide

/-- Given the physical ending archive, the numerator charges only
retirements still alive at this leaf and actual destroyed old slots. -/
theorem credit {a : Archive G c} {b : Archive H d} {batches tags forks pairs phases : ℕ}
    (count : batches+a.ids.card≤b.ids.card+tags+phases)
    (spent : b.dead.card≤a.dead.card+4*forks+2*pairs) :
    batches+a.live.card≤b.live.card+4*forks+2*pairs+tags+phases := by
  have start := dead_live a
  have finish := dead_live b
  omega

end Multiflow.DoubleClique.Island.FrozenEdgeArchive.Archive
