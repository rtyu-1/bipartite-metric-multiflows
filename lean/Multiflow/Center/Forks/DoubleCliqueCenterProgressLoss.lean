import Multiflow.Center.Forks.DoubleCliqueCenterProgressDegree
import Multiflow.Center.Configuration.DoubleCliqueArmedSplitConnection

/-! On a bridgeless actual unique-center input, a miss of the three split
tests at every vertex forces the loss of each split to be exactly one
(in ordinary, not doubled, distance units). -/
namespace Multiflow.DoubleClique.Island.CenterProgress.Input
noncomputable section
open scoped Classical
open CenterSplit
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
open private constant_on_path same_across_rows from Multiflow.Center.Configuration.DoubleCliqueArmedSplitConnection
open private paid_after_rebate from Multiflow.Center.Configuration.DoubleCliqueArmedSplitSlack
variable {n m : ℕ}

/-- A single ordinary edge may be shaved by half; the center stays optimal. -/
theorem half_slack_on_edge (B : Input n m) (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ load F e ≤ 1/2 := by
  let cap (j : Fin B.G.nE) : ℝ := (B.c j : ℝ) - (if j = e then 1/2 else 0)
  have pos j : 0 ≤ cap j := by unfold cap; rw [B.one]; split <;> norm_num
  obtain ⟨F,g,nn,loads,tight⟩ := dual cap pos
  have valid : Feasible B.G B.c F := ⟨nn, fun j => (loads j).trans
    (sub_le_self _ (by split <;> norm_num))⟩
  have cost : value F = pinnedCost B.c g - lengthOf g.val e / 2 := by
    rw [tight]
    unfold pinnedCost dualCost cap
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have top := value_le_ceiling valid
  have reached : value F = terminalCeiling B.G B.c := by
    apply le_antisymm top
    by_cases eq : g = SaturatedCenter.pin B.G
    · subst g
      rw [cost,B.centerCost,lengthOf,SaturatedCenter.pin_ordinary ord.1,
        SaturatedCenter.pin_ordinary ord.2]
      simp [siteDist]
    · linarith [B.price_gap g eq, length_le_two g.val e]
  have spare := loads e
  norm_num [cap,B.one] at spare
  exact ⟨F,valid,(ceiling_iff_saturated valid).mp reached,spare⟩

private theorem flat_exterior_of_equality (B : Input n m) {x : Fin B.G.nV}
    (D : FourFork B.G B.c x) (dual : PinnedDuality B.G)
    (f : Pinned (D.permuted (Equiv.refl _)).network) (g : Pinned (D.permuted uncross).network)
    (h : Pinned (D.permuted outsidePair).network)
    (eq : 3 * terminalCeiling B.G B.c =
      pinnedCost (D.permuted (Equiv.refl _)).capacity f +
      pinnedCost (D.permuted uncross).capacity g + pinnedCost (D.permuted outsidePair).capacity h + 4)
    (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e) (off : e ∉ D.armSet) :
    let a := (B.G.edge e).1
    let b := (B.G.edge e).2
    (extension D _ f).val a = (extension D _ f).val b ∧
    (extension D _ g).val a = (extension D _ g).val b ∧
    (extension D _ h).val a = (extension D _ h).val b := by
  obtain ⟨F,feas,sat,slack⟩ := B.half_slack_on_edge dual e ord
  let w (j : Fin B.G.nE) : ℝ := (B.c j : ℝ) - (if j = e then 1/2 else 0)
  have cap (j) : load F j ≤ w j := by
    by_cases he : j = e
    · subst j
      norm_num [w,B.one]
      linarith only [slack]
    · simpa [w,he] using feas.2 j
  have loads (i : Fin 4) : load F ((ports D).edge i) ≤ 1 := by
    simpa [B.one] using feas.2 ((ports D).edge i)
  let A := extension D _ f
  let C := extension D _ g
  let E := extension D _ h
  have row := raw_three_split_real (ports D) w (covers_ports D B.one)
    (fun t => (D.ordinary t).symm) F feas.1 cap 1 loads A.val C.val E.val A.property C.property E.property
  change 6 * value F ≤ (∑ j, w j * toll (ports D) A.val j) +
    (∑ j, w j * toll (ports D) C.val j) + (∑ j, w j * toll (ports D) E.val j) +
    1 * SplitMetric.limit (atPorts D A) (atPorts D C) (atPorts D E) at row
  dsimp only [w] at row
  rw [paid_after_rebate,paid_after_rebate,paid_after_rebate,one_mul,
    (ceiling_iff_saturated feas).mpr sat] at row
  dsimp only [A,C,E] at row
  rw [limit_eq] at row
  have total : toll (ports D) A.val e + toll (ports D) C.val e + toll (ports D) E.val e ≤ 0 := by
    dsimp only [A,C,E]
    linarith only [row,eq,charge_eq D _ f,charge_eq D _ g,charge_eq D _ h]
  have away := mt (range_ports D e).mp off
  simp only [toll,if_neg away,SplitMetric.d] at total
  have zero : siteDist (A.val (B.G.edge e).1) (A.val (B.G.edge e).2) +
    siteDist (C.val (B.G.edge e).1) (C.val (B.G.edge e).2) +
    siteDist (E.val (B.G.edge e).1) (E.val (B.G.edge e).2) ≤ 0 := by exact_mod_cast total
  change A.val (B.G.edge e).1 = A.val (B.G.edge e).2 ∧
    C.val (B.G.edge e).1 = C.val (B.G.edge e).2 ∧ E.val (B.G.edge e).1 = E.val (B.G.edge e).2
  repeat' apply And.intro
  all_goals apply (siteDist_eq_zero _ _).mp; omega

private theorem recover (B : Input n m) {x : Fin B.G.nV} (D : FourFork B.G B.c x)
    (σ : Equiv.Perm FourPorts) (f : Pinned (D.permuted σ).network) (i j : FourPorts)
    (rows : (σ.symm i).1 ≠ (σ.symm j).1)
    (eq : (extension D σ f).val (D.neighbor i) = (extension D σ f).val (D.neighbor j)) :
    terminalCeiling B.G B.c ≤ pinnedCost (D.permuted σ).capacity f := by
  let A := D.permuted σ
  have labelAt (k : FourPorts) : A.asRows.portLabel f (σ.symm k) = (extension D σ f).val (D.neighbor k) := by
    have q : (extension D σ f).val (D.neighbor (σ (σ.symm k))) = A.asRows.portLabel f (σ.symm k) := by
      rw [extension,A.asRows.replacement_off f .center _ (D.away _)]
      rfl
    simpa using q.symm
  obtain ⟨z,matchCost⟩ := same_across_rows A f _ _ rows (by rw [labelAt,labelAt,eq])
  have price := A.asRows.price_replacement f z
  rw [matchCost] at price
  have mem : SaturatedCenter.pin B.G ∈ minimizers B.G B.c := by rw [B.uniquePin]; simp
  have ge := (mem_minimizers B.c _).mp mem (A.asRows.replacement f z)
  rw [B.centerCost] at ge
  change _ = 2 * pinnedCost A.capacity f + _ at price
  change _ ≤ pinnedCost A.capacity f
  linarith

/-- If two distinct ports are joined by exterior ordinary edges, all
three integral losses are exactly one in units of the terminal metric. -/
theorem unit_losses_on_exterior_connection (B : Input n m) {x : Fin B.G.nV}
    (D : FourFork B.G B.c x) (dual : ∀ H : Network n m, PinnedDuality H)
    (i j : FourPorts) (ne : i ≠ j)
    (path : Relation.ReflTransGen (ExteriorLink D) (D.neighbor i) (D.neighbor j)) :
    ∃ (f : Pinned (D.permuted (Equiv.refl _)).network) (g : Pinned (D.permuted uncross).network)
      (h : Pinned (D.permuted outsidePair).network),
      f ∈ minimizers _ (D.permuted (Equiv.refl _)).capacity ∧ g ∈ minimizers _ (D.permuted uncross).capacity ∧
      h ∈ minimizers _ (D.permuted outsidePair).capacity ∧
      pinnedCost (D.permuted (Equiv.refl _)).capacity f + 1 = terminalCeiling B.G B.c ∧
      pinnedCost (D.permuted uncross).capacity g + 1 = terminalCeiling B.G B.c ∧
      pinnedCost (D.permuted outsidePair).capacity h + 1 = terminalCeiling B.G B.c := by
  obtain ⟨a,f,X,ha,_,mf,fx,ca,_⟩ := B.split_certificate (D.permuted (Equiv.refl _)) (dual _)
  obtain ⟨b,g,Y,hb,_,mg,gy,cb,_⟩ := B.split_certificate (D.permuted uncross) (dual _)
  obtain ⟨d,h,Z,hd,_,mh,hz,cd,_⟩ := B.split_certificate (D.permuted outsidePair) (dual _)
  rw [fx] at ca
  rw [gy] at cb
  rw [hz] at cd
  obtain ⟨S,feas,sat⟩ := B.saturated (dual _)
  have bound := three_child_costs D B.one S feas 1 le_rfl (fun i => by simpa [B.one] using feas.2 (D.arm i)) f g h
  rw [(ceiling_iff_saturated feas).mpr sat] at bound
  have different : 3 * terminalCeiling B.G B.c ≠
      pinnedCost (D.permuted (Equiv.refl _)).capacity f +
      pinnedCost (D.permuted uncross).capacity g + pinnedCost (D.permuted outsidePair).capacity h + 4 := by
    intro high
    have flat := B.flat_exterior_of_equality D (dual _) f g h high
    have possibilities : ∀ p q : FourPorts, p ≠ q → p.1 ≠ q.1 ∨ (uncross.symm p).1 ≠ (uncross.symm q).1 := by decide +kernel
    rcases possibilities i j ne with rows | rows
    · have price := recover B D (Equiv.refl _) f i j rows
        (constant_on_path D _ (fun e ord off => (flat e ord off).1) path)
      have pos : (0:ℝ) < a := by exact_mod_cast ha
      linarith only [price,ca,pos]
    · have price := recover B D uncross g i j rows
        (constant_on_path D _ (fun e ord off => (flat e ord off).2.1) path)
      have pos : (0:ℝ) < b := by exact_mod_cast hb
      linarith only [price,cb,pos]
  have strict : ((a:ℝ) + b + d) < 4 := by
    rcases lt_or_eq_of_le bound with low|eq
    · linarith
    · exfalso
      apply different
      simpa using eq
  have small : a+b+d < 4 := by exact_mod_cast strict
  obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=1 ∧ d=1 := by omega
  exact ⟨f,g,h,mf,mg,mh,by simpa using ca,by simpa using cb,by simpa using cd⟩


private theorem exterior_of_walk {B : Input n m} {v} (D : FourFork B.G B.c v) {u w}
    (xs : PhysicalSteps B.G) (walk : B.G.WalksTo u xs w)
    (ok : ∀ e ∈ xs.map Prod.fst, IsOrdinaryEdge B.G e ∧
      (B.G.edge e).1 ≠ v ∧ (B.G.edge e).2 ≠ v) :
    Relation.ReflTransGen (ExteriorLink D) u w := by
  induction xs generalizing u with
  | nil => change u = w at walk; rw [walk]
  | cons st xs ih =>
    obtain ⟨e,a⟩ := st
    have good := ok e (by simp)
    have off : e ∉ D.armSet := by
      intro mem
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp mem
      rcases D.joined j with eq|eq
      · exact good.2.1 (congrArg Prod.fst eq)
      · exact good.2.2 (congrArg Prod.snd eq)
    exact Relation.ReflTransGen.head ⟨e,good.1,off,walk.1⟩
      (ih walk.2 (fun j hj => ok j (List.mem_cons_of_mem _ hj)))

/-- Each specific reordered split loses exactly one when both the split
scan and the bridge search failed. No profile witnesses are input. -/
theorem every_split_unit_loss (B : Input n m) {v} (D : FourFork B.G B.c v)
    (dual : ∀ H : Network n m, PinnedDuality H) (conn : NoSleeves.Connected B.c)
    (miss : BridgeSearch.scan B.G = none) :
    ∃ (f : Pinned D.network) (S : Stock D.network), Optimal D.network D.capacity S ∧
      f ∈ minimizers D.network D.capacity ∧ value S = pinnedCost D.capacity f ∧
      value S + 1 = terminalCeiling B.G B.c := by
  have more := (B.degree_of_bridge_miss D dual miss).1
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp more
  obtain ⟨oa,ta⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨ob,tb⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨i,rfl⟩ := D.cover a (by rw [B.one]; decide) ta
  obtain ⟨j,rfl⟩ := D.cover b (by rw [B.one]; decide) tb
  have getOrd (l : FourPorts) (e : IsOrdinaryEdge B.G (D.arm l)) :
      CutParity.Ordinary B.G (D.neighbor l) := by
    rcases D.joined l with eq|eq
    · simpa only [eq] using e.2
    · simpa only [eq] using e.1
  obtain ⟨walk,path,inside⟩ := B.connected_after_deletion D dual conn miss
    (D.neighbor i) (D.neighbor j) (getOrd i oa) (getOrd j ob) (D.away i) (D.away j)
  obtain ⟨f,_,_,mf,_,_,loss,_,_⟩ := B.unit_losses_on_exterior_connection D dual i j
    (fun eq => ab (congrArg D.arm eq)) (exterior_of_walk D walk path inside)
  obtain ⟨_,g,S,_,opt,mg,eq,_,_⟩ := B.split_certificate D (dual _)
  have same : pinnedCost D.capacity g = pinnedCost D.capacity f :=
    le_antisymm ((mem_minimizers _ _).mp mg f) ((mem_minimizers _ _).mp mf g)
  exact ⟨f,S,opt,mf,eq.trans same,by simpa only [eq,same] using loss⟩

end
end Multiflow.DoubleClique.Island.CenterProgress.Input
