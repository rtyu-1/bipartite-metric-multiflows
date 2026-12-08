import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedIndexedSquare
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgePacketUnits

/-! A shore with two tight terminals of the same color pools its other
terminals and solves an integral two-pole instance. Its unit rows must
remain unit when their edge copies and terminal names are restored. -/
namespace Multiflow.DoubleClique.Island.RoundedRichBridge

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing BridgePacketRead EdgePriceQuery
open private scalar small run run_value from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
open private some_rows from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointRoadGrid
open private small_rows from Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledSquareRead
open private squareSmall from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf
open TwoSide.SmallPartDriver Frozen LocalReports
open private unitAt indexedSquare base_exact onEq from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedIndexedSquare
open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
open private pull_opt liftRows from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRichRead
open private tag_separates swap_dist from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreRounding
open private UnitGraph resized dims localEuler from Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact
open private read_units from Multiflow.Algorithm.Bridges.DoubleCliqueBridgePacketUnits
open BridgePacketUnits (Units)
open RoundedMidpointLeaf (AnySquareFee)
variable {n m r : ℕ} {G : Network n m}

private theorem small_units [NeZero r] (Q : Network 2 r) (c : Fin Q.nE → ℕ)
    (unit : ∀e,c e≤1) (eu : InnerEuler Q c) (four : MidpointGridLeaf.Four Q c)
    (base : ℕ) (same : scalar Q c=base) : Units (small Q c unit eu four base same).value.val := by
  have hit : (run base (List.finRange Q.nV) (initial Q c)).value=some (squareSmall Q c unit eu four base same).value.val := by
    rw [run_value,←MidpointSquareWork.result,←MidpointSquareWork.measured_value]
    exact some_rows Q c unit eu four base same
  have paths : (small Q c unit eu four base same).value.val=(squareSmall Q c unit eu four base same).value.val :=
    Option.some.inj ((Option.some_get _).trans hit)
  rw [paths]
  exact small_rows Q c unit eu four base same

private theorem square_units [NeZero r] (Q : Network 2 r) (c : Fin Q.nE→ℕ)
    (unit : ∀e,c e≤1) (eu : InnerEuler Q c) (base : ℕ) (same : scalar Q c=base) :
    Units (RoundedMidpointLeaf.square Q c unit eu base same).value.val := by
  unfold RoundedMidpointLeaf.square
  split
  · exact small_units Q c unit eu _ base same
  · intro z hz
    dsimp only at hz
    rw [BoundedReduction.project_eq_map] at hz
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hz
    exact small_units _ _ _ _ _ _ _ x mem

private theorem indexed_units [NeZero r] (Q : Network 2 r) (eu : InnerEuler Q (fun _ => 1)) :
    Units (indexedSquare Q eu).value.val := by
  have identical {P : Network 2 r} (eq : P=Q) : onEq P Q eq eu=unitAt Q eu := by cases eq; rfl
  unfold indexedSquare
  rw [identical]
  exact square_units Q _ (fun _ => le_rfl) eu _ (base_exact Q).symm

private def localSquare {p q : ℕ} (eq : p=2) (pos : 0<q) (H : Network p q)
    (eu : InnerEuler H (fun _ => 1)) (fee : AnySquareFee := fun {_} _ _ => 0) : Work (ForkGridPhase.Answer H (fun _ => 1) 1) := by
  subst p
  letI : NeZero q := ⟨pos.ne'⟩
  exact indexedSquare H eu fee

private theorem local_units {p q : ℕ} (eq : p=2) (pos : 0<q) (H : Network p q)
    (eu : InnerEuler H (fun _ => 1)) : ∀ z∈(localSquare eq pos H eu).value.val,z.2=1 := by
  subst p
  letI : NeZero q := ⟨pos.ne'⟩
  exact indexed_units H eu

private def twoPole (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) (fee : AnySquareFee := fun {_} _ _ => 0) : Work (Table Q c) := by
  let prep := resized Q c
  let T := prep.value
  let eq := dims hr Q c
  let result := localSquare eq.1 eq.2 T.graph (localEuler Q c) (@fee)
  let answer := T.recover (fun _ => 1) result.value
  let d := doubleCapacity (G:=Q) c
  let out := UnitCopyRead.mergeCopies Q d answer.val
  let scale := (from_doubled 1 (by decide) c out (UnitCopyRead.merge_opt Q d answer.val answer.property)).1
  let restore := 8*(Q.nE+(UnitGraph Q c).nE+1)+8*((UnitGraph Q c).nE+1)^2
  exact ⟨⟨out,scale⟩,prep.ops+result.ops+restore⟩

private theorem twoPole_units (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) :
    ∀ z∈(twoPole hr Q c).value.val,z.2=1 := by
  intro z hz
  unfold twoPole at hz
  simp only [UnitCopyRead.mergeCopies_eq,ActiveTerminals.View.recover,ActiveTerminals.View.counts,List.mem_map] at hz
  obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩ := hz
  exact local_units _ _ _ _ a ha

private def pooled (hr : 0<r) (tag : Terminal n m→Terminal 2 r)
    (metric : ∀ s t,tag s≠tag t → dist (tag s) (tag t)=dist s t) (c : Fin G.nE→ℕ)
    (sep : ∀ F : Stock G,Feasible G c F → ∀ z∈F,0<z.2 → tag z.1.src≠tag z.1.dst) (fee : AnySquareFee := fun {_} _ _ => 0) :
    Work (Table G c) :=
  let ans := twoPole hr (Pooling.network G tag) c (@fee)
  let read := Pooling.readCountsWithWork G tag 1 ans.value.val
  ⟨⟨read.value,by
    have eq : read.value=liftRows tag ans.value.val := by
      simpa only [read,liftRows,one_mul] using Pooling.readCountsWithWork_eq G tag 1 _
    rw [eq]
    exact pull_opt 2 tag metric c sep _ ans.value.property⟩,ans.ops+read.ops⟩

/-- Pool in the color of the tight pair. The root-interval theorem holds for
every positive route, so the pullback preserves the optimum and every count. -/
def ofIntervals (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) (s t : Terminal n m)
    (apart : dist s t = 2)
    (rooted : ∀ (F : Stock G), Feasible G c F → ∀ z ∈ F, 0 < z.2 →
      (dist s z.1.src + dist t z.1.src = 2) ∧ (dist s z.1.dst + dist t z.1.dst = 2)) (fee : AnySquareFee := fun {_} _ _ => 0) :
    Work (Table G c) := by
  cases s with
  | inl a =>
    cases t with
    | inr b => simp [dist] at apart
    | inl b =>
      apply pooled hm (Pooling.ownerTag a) (Pooling.owner_metric a) c (fee:=@fee)
      intro F valid z hz pos
      have ends := rooted F valid z hz pos
      exact tag_separates a b _ _ z.1.distinct ends.1 ends.2
  | inr a =>
    cases t with
    | inl b => simp [dist] at apart
    | inr b =>
      let tag (r : Terminal n m) := Pooling.ownerTag a r.swap
      have metric (x y : Terminal n m) (ne : tag x ≠ tag y) : dist (tag x) (tag y)=dist x y :=
        (Pooling.owner_metric a x.swap y.swap ne).trans (swap_dist x y)
      apply pooled hn tag metric c (fee:=@fee)
      intro F valid z hz pos
      have ends := rooted F valid z hz pos
      apply tag_separates a b _ _
      · intro eq
        exact z.1.distinct (by simpa using congrArg Sum.swap eq)
      · change dist (.inr a : Terminal n m).swap z.1.src.swap + dist (.inr b : Terminal n m).swap z.1.src.swap = 2
        simpa only [swap_dist] using ends.1
      · change dist (.inr a : Terminal n m).swap z.1.dst.swap + dist (.inr b : Terminal n m).swap z.1.dst.swap = 2
        simpa only [swap_dist] using ends.2

private theorem pooled_units {r : ℕ} (hr : 0<r) (tag : Terminal n m→Terminal 2 r) (c : Fin G.nE→ℕ) :
    Units (Pooling.readCountsWithWork G tag 1 (twoPole hr (Pooling.network G tag) c).value.val).value :=
  read_units tag _ (twoPole_units hr (Pooling.network G tag) c)

theorem rich_units (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (s t : Terminal n m) (apart rooted) :
    Units (ofIntervals hn hm c s t apart rooted).value.val := by
  cases s with
  | inl a =>
    cases t with
    | inl b => simpa only [ofIntervals,pooled] using pooled_units hm (Pooling.ownerTag a) c
    | inr b => simp [dist] at apart
  | inr a =>
    cases t with
    | inl b => simp [dist] at apart
    | inr b => simpa only [ofIntervals,pooled] using pooled_units hn (fun z => Pooling.ownerTag a z.swap) c

end Multiflow.DoubleClique.Island.RoundedRichBridge
