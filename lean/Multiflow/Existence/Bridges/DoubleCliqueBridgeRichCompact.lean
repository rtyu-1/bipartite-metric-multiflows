import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRichRead
import Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalRoutes
import Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork

/-! A rich shore is first pooled to two poles. Doubling its physical capacity
then makes exactly two unit copies per live edge, and no copies for edges
on the opposite shore. Reindex the incident vertices and terminals before
the two-pole solver. All restored paths retain their original identifiers. -/
namespace Multiflow.DoubleClique.Island.BridgeRichCompact

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing BridgePacketRead
open private pull_opt liftRows from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRichRead
open private tag_separates swap_dist from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreRounding
variable {n m r : ℕ} {G : Network n m}

private def localSquare {p q : ℕ} (eq : p=2) (pos : 0<q) (H : Network p q)
    (eu : InnerEuler H (fun _ => 1)) : Work (ForkGridPhase.Answer H (fun _ => 1) 1) := by
  subst p
  letI : NeZero q := ⟨pos.ne'⟩
  exact IndexedSquare.solve H eu

private theorem local_units {p q : ℕ} (eq : p=2) (pos : 0<q) (H : Network p q)
    (eu : InnerEuler H (fun _ => 1)) : ∀ z∈(localSquare eq pos H eu).value.val,z.2=1 := by
  subst p
  letI : NeZero q := ⟨pos.ne'⟩
  exact IndexedSquare.units H eu

private theorem local_work {p q : ℕ} (eq : p=2) (pos : 0<q) (H : Network p q)
    (eu : InnerEuler H (fun _ => 1)) (eight : ∀ v,CutParity.Ordinary H v → degree H (fun _ => 1) v≤8)
    (S : ℕ) (room : 1+9*H.nV+264*H.nE≤S) :
    (localSquare eq pos H eu).ops≤(3+3*S)*ForkTagPhases.rate S := by
  subst p
  letI : NeZero q := ⟨pos.ne'⟩
  exact IndexedSquare.ops_bound H eu eight S room

private abbrev UnitGraph (Q : Network 2 r) (c : Fin Q.nE→ℕ) := UnitCopyRead.graph Q (doubleCapacity (G:=Q) c)

private theorem edges (Q : Network 2 r) (c : Fin Q.nE→ℕ) : (UnitGraph Q c).nE=2*∑e,c e := by
  rw [UnitCopyRead.edge_count,Finset.mul_sum]
  rfl

private def resized (Q : Network 2 r) (c : Fin Q.nE→ℕ) := ActiveTerminals.prepare (UnitGraph Q c) 2 1

private theorem dims (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) :
    (resized Q c).value.red=2 ∧ 0<(resized Q c).value.blue := by
  let T := (resized Q c).value
  have h := ActiveTerminals.part_bounds (UnitGraph Q c) 2 1
  have o := T.arities
  change min 2 2≤T.red ∧ min 1 r≤T.blue at h
  have := Nat.min_eq_left (show 1≤r from hr)
  change T.red=2 ∧ 0<T.blue
  omega

private def localEuler (Q : Network 2 r) (c : Fin Q.nE→ℕ) :
    InnerEuler (resized Q c).value.graph (fun _ => 1) :=
  (resized Q c).value.euler _ (UnitCopyRead.innerEuler Q _ (innerEuler_doubleCapacity (G:=Q) c))

private def twoPole (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) : Work (Table Q c) := by
  let prep := resized Q c
  let T := prep.value
  let eq := dims hr Q c
  let result := localSquare eq.1 eq.2 T.graph (localEuler Q c)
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

/-- Size paid by the square, in the sum of live shore capacities. -/
def squareScope (b : ℕ) := 28+564*b

private theorem twoPole_work (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ)
    (four : ∀v,CutParity.Ordinary Q v → degree Q c v≤4) :
    let b := ∑ e,c e
    let S := squareScope b
    (twoPole hr Q c).ops ≤ 24*(4*b+4)^2+8*(2+r)*(4*b+4)+
      (3+3*S)*ForkTagPhases.rate S+8*(Q.nE+2*b+1)+8*(2*b+1)^2 := by
  let T := (resized Q c).value
  let U := UnitGraph Q c
  let b := ∑e,c e
  have units : U.nE=2*b := edges Q c
  have vs : T.graph.nV≤2*U.nE+2+1 := ActiveTerminals.size_bound U 2 1
  have es : T.graph.nE=U.nE := rfl
  have start := ActiveTerminals.prepare_ops U 2 1
  have eight (v : Fin T.graph.nV) (ordinary : CutParity.Ordinary T.graph v) : degree T.graph (fun _ => 1) v≤8 := by
    have old := (T.ordinary v).mp ordinary
    have physical : CutParity.Ordinary Q (T.vertex v) := old
    have d := UnitCopyRead.degree_eq Q (doubleCapacity (G:=Q) c) (T.vertex v)
    exact (T.degree_eq (fun _ => 1) v).trans_le (d.trans_le ((degree_doubleCapacity c _).trans_le
      (Nat.mul_le_mul_left 2 (four _ physical))))
  have room : 1+9*T.graph.nV+264*T.graph.nE≤squareScope b := by unfold squareScope;omega
  have solved := local_work (dims hr Q c).1 (dims hr Q c).2 T.graph (localEuler Q c) eight _ room
  change (resized Q c).ops+_+_≤_
  change (resized Q c).ops≤_ at start
  rw [units] at start
  change (resized Q c).ops≤24*(2*(2*b)+2+1+1)^2+8*(2+r)*(2*(2*b)+2+1+1) at start
  rw [show 2*(2*b)+2+1+1=4*b+4 by omega] at start
  change (resized Q c).ops+(localSquare _ _ T.graph (localEuler Q c)).ops+(8*(Q.nE+U.nE+1)+8*(U.nE+1)^2)≤_
  rw [units]
  exact (Nat.add_le_add_right (Nat.add_le_add start solved) _).trans_eq (by ring)

private def pooled (hr : 0<r) (tag : Terminal n m→Terminal 2 r)
    (metric : ∀ s t,tag s≠tag t → dist (tag s) (tag t)=dist s t) (c : Fin G.nE→ℕ)
    (sep : ∀ F : Stock G,Feasible G c F → ∀ z∈F,0<z.2 → tag z.1.src≠tag z.1.dst) :
    Work (Table G c) :=
  let ans := twoPole hr (Pooling.network G tag) c
  let read := Pooling.readCountsWithWork G tag 1 ans.value.val
  ⟨⟨read.value,by
    have eq : read.value=liftRows tag ans.value.val := by
      simpa only [read,liftRows,one_mul] using Pooling.readCountsWithWork_eq G tag 1 _
    rw [eq]
    exact pull_opt 2 tag metric c sep _ ans.value.property⟩,ans.ops+read.ops⟩

open private rows_le from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork

private theorem rows (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) :
    (twoPole hr Q c).value.val.length≤2*∑e,c e := by
  let ps := (twoPole hr Q c).value.val
  have positive (z) (hz : z∈ps) : 0<z.2 := by rw [twoPole_units hr Q c z hz]; decide
  have fit : Feasible Q c (interpret 2 ps) := (twoPole hr Q c).value.property.1
  have mass (e : Fin Q.nE) : RawPaths.loadUnits ps e≤2*c e := by
    have h := fit.2 e
    rw [RawPaths.load_interpret,div_le_iff₀ (by norm_num : 0<((2:ℕ):ℝ))] at h
    rw [Nat.mul_comm]
    exact_mod_cast h
  have size := (rows_le ps positive).trans (CornerReadWork.copies_length _)
  rw [CornerReadWork.visits_eq_load (by decide : 0<2)] at size
  exact size.trans ((Finset.sum_le_sum (s:=Finset.univ) (fun e _ => mass e)).trans_eq (Finset.mul_sum ..).symm)

def budget (G : Network n m) (b : ℕ) :=
  let S := squareScope b
  24*(4*b+4)^2+8*(2+n+m)*(4*b+4)+(3+3*S)*ForkTagPhases.rate S+
    8*(G.nE+2*b+1)+8*(2*b+1)^2+2*b*(72*(G.nV+1)^2+2)

private theorem pooled_work (hr : 0<r) (tag : Terminal n m→Terminal 2 r) (c : Fin G.nE→ℕ)
    (four : ∀v,CutParity.Ordinary G v → degree G c v≤4) (arity : r≤n+m) :
    let ans := twoPole hr (Pooling.network G tag) c
    ans.ops+(Pooling.readCountsWithWork G tag 1 ans.value.val).ops≤budget G (∑e,c e) := by
  let Q := Pooling.network G tag
  let b := ∑ e,c e
  let S := squareScope b
  have small : ∀v,CutParity.Ordinary Q v → degree Q c v≤4 :=
    Pooling.ordinary_degrees G tag c (·≤4) (by decide) four
  have square :=  twoPole_work hr Q c small
  have rd := (Pooling.readCountsWithWork_ops G tag 1 (twoPole hr Q c).value.val).trans
    (Nat.mul_le_mul_right _ (rows hr Q c))
  change _≤2*b*(72*(G.nV+1)^2+2) at rd
  have red := Nat.mul_le_mul_right (4*b+4) (Nat.mul_le_mul_left 8 (show 2+r≤2+n+m by omega))
  change (twoPole hr Q c).ops≤24*(4*b+4)^2+8*(2+r)*(4*b+4)+(3+3*S)*ForkTagPhases.rate S+8*(G.nE+2*b+1)+8*(2*b+1)^2 at square
  change (twoPole hr Q c).ops+_≤_
  unfold budget
  change _≤24*(4*b+4)^2+8*(2+n+m)*(4*b+4)+(3+3*S)*ForkTagPhases.rate S+8*(G.nE+2*b+1)+8*(2*b+1)^2+2*b*(72*(G.nV+1)^2+2)
  exact (Nat.add_le_add square rd).trans (by omega)

/-- Pool in the color of the tight pair. The root-interval theorem holds for
every positive route, so the pullback preserves the optimum and every count. -/
def ofIntervals (hn : 0 < n) (hm : 0 < m) (c : Fin G.nE → ℕ) (s t : Terminal n m)
    (apart : dist s t = 2)
    (rooted : ∀ (F : Stock G), Feasible G c F → ∀ z ∈ F, 0 < z.2 →
      (dist s z.1.src + dist t z.1.src = 2) ∧ (dist s z.1.dst + dist t z.1.dst = 2)) :
    Work (Table G c) := by
  cases s with
  | inl a =>
    cases t with
    | inr b => simp [dist] at apart
    | inl b =>
      apply pooled hm (Pooling.ownerTag a) (Pooling.owner_metric a) c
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
      apply pooled hn tag metric c
      intro F valid z hz pos
      have ends := rooted F valid z hz pos
      apply tag_separates a b _ _
      · intro eq
        exact z.1.distinct (by simpa using congrArg Sum.swap eq)
      · change dist (.inr a : Terminal n m).swap z.1.src.swap + dist (.inr b : Terminal n m).swap z.1.src.swap = 2
        simpa only [swap_dist] using ends.1
      · change dist (.inr a : Terminal n m).swap z.1.dst.swap + dist (.inr b : Terminal n m).swap z.1.dst.swap = 2
        simpa only [swap_dist] using ends.2

/-- The square has size at most 28 plus 564 times this shore's live
capacity. Reconstructing its at most twice that many rows is priced in
the original graph. -/
theorem ofIntervals_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (s t : Terminal n m) (apart rooted)
    (four : ∀v,CutParity.Ordinary G v → degree G c v≤4) :
    (ofIntervals hn hm c s t apart rooted).ops≤budget G (∑e,c e) := by
  cases s with
  | inl a =>
    cases t with
    | inl b => exact pooled_work hm (Pooling.ownerTag a) c four (by omega)
    | inr b => simp [dist] at apart
  | inr a =>
    cases t with
    | inl b => simp [dist] at apart
    | inr b => exact pooled_work hn (fun z => Pooling.ownerTag a z.swap) c four (by omega)

end Multiflow.DoubleClique.Island.BridgeRichCompact
