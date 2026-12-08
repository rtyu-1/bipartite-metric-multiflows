import Multiflow.Existence.Bridges.DoubleCliqueBridgeRichShore
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgePacketRead
import Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledSquareRead

/-! Read half-integral counts on a shore whose gate has two tight roots.
Doubling the shore makes its inner degrees even. The unit-four reduction
and the two-pole solver keep the paths indexed by physical edges. -/
namespace Multiflow.DoubleClique.Island.BridgeRichRead

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing BridgePacketRead
open private tag_separates swap_dist from Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreRounding
variable {n m p q : ℕ} {G : Network n m}

private def liftRows (tag : Terminal n m → Terminal p q)
    (rs : Counts (Pooling.network G tag)) : Counts G :=
  rs.map fun z => ((Pooling.readRoute G tag z.1).val,z.2)

private theorem lift_load (k : ℕ) (tag : Terminal n m → Terminal p q)
    (rs : Counts (Pooling.network G tag)) (e : Fin G.nE) :
    load (interpret k (liftRows tag rs)) e = load (interpret k rs) e := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [liftRows,interpret,load,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Pooling.readRoute_uses]

private theorem lift_value (k : ℕ) (tag : Terminal n m → Terminal p q)
    (metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t)
    (rs : Counts (Pooling.network G tag)) :
    value (interpret k (liftRows tag rs)) = value (interpret k rs) := by
  induction rs with
  | nil => rfl
  | cons z zs ih =>
    let s := Pooling.readRoute G tag z.1
    have src := s.property.1
    have dst := s.property.2.1
    have diff : tag s.val.src ≠ tag s.val.dst := by rw [src,dst]; exact z.1.distinct
    have score := metric _ _ diff
    rw [src,dst] at score
    simp only [liftRows,interpret,value,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,←score]


/-- Solve the doubled two-pole network on the integral grid and retain the
counts on the original shore's half-grid. -/
def twoPole {r : ℕ} (hr : 0 < r) (Q : Network 2 r) (c : Fin Q.nE → ℕ) : Work (Table Q c) := by
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let d := doubleCapacity (G:=Q) c
  let euler := innerEuler_doubleCapacity (G:=Q) c
  let H := BoundedReduction.child d euler
  let b := BoundedReduction.capacity d euler
  let normal := BoundedReduction.child_normal euler
  let price := BoundedQuery.scalarReport (G:=H) (by decide) hr b
  let out := MidpointGridLeaf.square H b normal.1 (fun v o => by rw [normal.2 v o]; decide)
    price.value rfl
  let ps := BoundedReduction.project euler out.value.val
  exact ⟨⟨ps,(from_doubled 1 (by decide) c ps (BoundedReduction.project_opt euler _ out.value.property)).1⟩,
    price.ops+out.ops⟩

/-- Projecting out the copy and switch layers retains the one-unit rows
returned by the normalized two-pole solver. -/
theorem twoPole_units {r : ℕ} (hr : 0 < r) (Q : Network 2 r) (c : Fin Q.nE → ℕ) :
    ∀ z ∈ (twoPole hr Q c).value.val,z.2=1 := by
  intro z hz
  unfold twoPole at hz
  dsimp only at hz
  rw [BoundedReduction.project_eq_map] at hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  exact MidpointGridLeaf.square_units _ _ _ _ _ _ q hq

/-- On a unit-capacity shore, all lifted rows fit within twice the number
of original edges, including any parallel edges at the two poles. -/
theorem read_bound {r : ℕ} (hr : 0 < r) (G : Network n m) (tag : Terminal n m → Terminal 2 r)
    (c : Fin G.nE → ℕ) (unit : ∀ e,c e≤1) :
    let rs := (twoPole hr (Pooling.network G tag) c).value
    (Pooling.readCountsWithWork G tag 1 rs.val).ops ≤ (2*G.nE)*(72*(G.nV+1)^2+2) := by
  let Q := Pooling.network G tag
  let rs := (twoPole hr Q c).value
  exact Pooling.readCountsWithWork_unit G tag (by decide : 0<2) 1 rs.val
    (fun z h => by rw [twoPole_units hr Q c z h]; decide) unit rs.property.1

private theorem pull_opt (k : ℕ) (tag : Terminal n m → Terminal p q)
    (metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t)
    (c : Fin G.nE → ℕ)
    (separated : ∀ F : Stock G, Feasible G c F → ∀ z ∈ F, 0 < z.2 → tag z.1.src ≠ tag z.1.dst)
    (rs : Counts (Pooling.network G tag)) (ok : Optimal (Pooling.network G tag) c (interpret k rs)) :
    Optimal G c (interpret k (liftRows tag rs)) := by
  refine ⟨⟨nonneg_interpret _ _,fun e => (lift_load k tag rs e).le.trans (ok.1.2 e)⟩,?_⟩
  intro F hf
  have sep := separated F hf
  obtain ⟨P,nn,bud,score⟩ := Pooling.project_stock tag F hf.1
    (fun x hx pos => ⟨sep x hx pos,metric _ _ (sep x hx pos)⟩)
  rw [lift_value k tag metric,← score]
  exact ok.2 P ⟨nn,fun e => (bud e).trans (hf.2 e)⟩

private def pooled {r : Nat} (hr : 0 < r) (tag : Terminal n m → Terminal 2 r)
    (metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t)
    (c : Fin G.nE → ℕ)
    (sep : ∀ F : Stock G, Feasible G c F → ∀ z ∈ F, 0 < z.2 → tag z.1.src ≠ tag z.1.dst) :
    Work (Table G c) :=
  let ans := twoPole hr (Pooling.network G tag) c
  let read := Pooling.readCountsWithWork G tag 1 ans.value.val
  ⟨⟨read.value,by
    have eq : read.value = liftRows tag ans.value.val := by
      simpa only [read,liftRows,one_mul] using Pooling.readCountsWithWork_eq G tag 1 ans.value.val
    rw [eq]
    exact pull_opt 2 tag metric c sep _ ans.value.property⟩,ans.ops+read.ops⟩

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

end Multiflow.DoubleClique.Island.BridgeRichRead
