import Multiflow.Center.Configuration.DoubleCliqueArmedSplitWall
import Multiflow.Center.Configuration.DoubleCliqueArmedSplitUnit

/-! A signed four-port price for a long port at an actual root.
Every path traversing that port has the root as its far endpoint.
The signs occur only on the port with a known exact load. -/
namespace Multiflow.DoubleClique.Island.CenterSplit.Rooted
noncomputable section
open scoped Classical
open SplitMetric
open private d_symm d_nonneg d_triangle d_le from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private walk_bound from Multiflow.Center.Configuration.DoubleCliqueCenterSplitInvoice
variable {n m : ℕ} {G : Network n m}

def fee (L : Labels n m) (i : Fin 4) : ℝ :=
  ![d (L 0) (L 2), d (L 0) (L 1) - d (L 0) (L 2), 0, d (L 2) (L 3)] i

private theorem residual (L : Labels n m) (j : Fin 4) (other : j ≠ 1) :
    d (L 0) (L 2) ≤ d (L 0) (L j) + fee L j := by
  fin_cases j <;> simp_all [fee,d]
  have tri := d_triangle (L 0) (L 3) (L 2)
  rw [d_symm (L 3) (L 2)] at tri
  exact tri

private theorem regular (L : Labels n m) (i j : Fin 4) (ne : i ≠ j) (a : i ≠ 1) (b : j ≠ 1) :
    d (L i) (L j) ≤ fee L i + fee L j := by
  have h := d_triangle (L 0) (L 2) (L 3)
  have s02 := d_symm (L 2) (L 0)
  have s03 := d_symm (L 3) (L 0)
  have s23 := d_symm (L 3) (L 2)
  fin_cases i <;> fin_cases j <;> simp_all [fee,add_comm]

private theorem turn (L : Labels n m) (a b : Site n m) (i j : Fin 4) (ne : i ≠ j)
    (farI : i = 1 → b = L 0) (farJ : j = 1 → a = L 0) :
    d a b ≤ d a (L i) + d (L j) b + fee L i + fee L j := by
  by_cases hi : i = 1
  · subst i
    rw [farI rfl]
    have r := residual L j (fun e => ne e.symm)
    have tri := d_triangle a (L 1) (L 0)
    rw [d_symm (L 1) (L 0)] at tri
    rw [d_symm (L j) (L 0)]
    change _ ≤ _ + _ + (d (L 0) (L 1) - d (L 0) (L 2)) + _
    linarith only [r,tri]
  by_cases hj : j = 1
  · subst j
    rw [farJ rfl]
    have r := residual L i ne
    have tri := d_triangle (L 0) (L 1) b
    change _ ≤ _ + _ + _ + (d (L 0) (L 1) - d (L 0) (L 2))
    linarith only [r,tri]
  have r := regular L i j ne hi hj
  linarith only [r,d_triangle a (L i) b,d_triangle (L i) (L j) b]

def edgeMetric (f : Pinned G) (e : Fin G.nE) : ℝ := d (f.val (G.edge e).1) (f.val (G.edge e).2)
def pathSum (l : Fin G.nE → ℝ) (xs : PhysicalSteps G) : ℝ := ((xs.map Prod.fst).map l).sum

private theorem chain (f : Pinned G) {u v : Fin G.nV} (xs : PhysicalSteps G) (h : G.WalksTo u xs v) :
    d (f.val u) (f.val v) ≤ pathSum (edgeMetric f) xs := by
  simpa only [pathSum,edgeMetric,List.map_map,Function.comp_def] using walk_bound f.val xs h

private theorem edge_on (P : Ports G) (f : Pinned G) (i : Fin 4) :
    edgeMetric f (P.edge i) = d (f.val P.center) (f.val (P.neighbor i)) := by
  rcases P.joins i with h|h <;> simp [edgeMetric,h,d_symm]

private theorem shape {P : Ports G} {a b : Fin G.nV} {xs : PhysicalSteps G} {i j : Fin 4}
    (T : Through (P := P) (s := a) (t := b) xs i j) (l : Fin G.nE → ℝ) :
    pathSum l xs = pathSum l T.head + l (P.edge i) + l (P.edge j) + pathSum l T.tail := by
  unfold pathSum
  rw [T.list_eq]
  simp [List.map_append,add_assoc]

private theorem framed (f : Pinned G) (p : Route G)
    (tight : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ)) :
    pathSum (edgeMetric f) p.steps = 2 * (dist p.src p.dst : ℝ) := by
  rw [← tight,pathLength_eq_steps]
  change ((p.steps.map Prod.fst).map (edgeMetric f)).sum = _
  rw [List.map_map]
  have eq : p.steps.map (fun z => edgeMetric f z.1) =
      (p.steps.map (fun z => lengthOf f.val z.1)).map (fun w => 2*w) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro z _
    simp [Function.comp_def,edgeMetric,d,lengthOf]
    ring
  rw [show (edgeMetric f ∘ Prod.fst) = (fun z : Fin G.nE × Fin G.nV => edgeMetric f z.1) from rfl,eq]
  induction p.steps.map (fun z => lengthOf f.val z.1) with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

private theorem anchored_far (P : Ports G) (f : Pinned G) (p : Route G)
    (s : Terminal n m) (root : f.val P.center = natural s)
    (long : 3 ≤ siteDist (f.val P.center) (f.val (P.neighbor 1)))
    (tight : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ))
    {i j : Fin 4} (T : Through (P := P) (s := G.terminal p.src) (t := G.terminal p.dst) p.steps i j) :
    (i = 1 → natural p.dst = natural s) ∧ (j = 1 → natural p.src = natural s) := by
  have total := framed f p tight
  rw [shape T,edge_on,edge_on] at total
  have head := chain f T.head T.left
  have tail := chain f T.tail T.right
  rw [f.property] at head tail
  have upper := d_le (natural p.src) (natural p.dst)
  simp only [d,natural_distance,Nat.cast_mul,Nat.cast_ofNat] at upper
  have positive : (3:ℝ) ≤ d (f.val P.center) (f.val (P.neighbor 1)) := by unfold d; exact_mod_cast long
  have same (x : Terminal n m) (short : d (natural s) (natural x) ≤ 1) : natural x = natural s := by
    have hh : siteDist (natural s) (natural x) ≤ 1 := by unfold d at short; exact_mod_cast short
    have h := natural_distance s x
    exact ((siteDist_eq_zero _ _).mp (by omega)).symm
  constructor
  · rintro rfl
    apply same
    have t := d_triangle (f.val P.center) (f.val (P.neighbor j)) (natural p.dst)
    rw [← root]
    linarith only [t,total,head,tail,upper,positive,d_nonneg (natural p.src) (f.val (P.neighbor 1))]
  · rintro rfl
    apply same
    have t := d_triangle (natural p.src) (f.val (P.neighbor i)) (f.val P.center)
    rw [d_symm (f.val (P.neighbor i)) (f.val P.center)] at t
    rw [← root,d_symm (f.val P.center)]
    linarith only [t,total,head,tail,upper,positive,d_nonneg (f.val (P.neighbor 1)) (natural p.dst)]

def signed (P : Ports G) (f : Pinned G) (e : Fin G.nE) : ℝ :=
  if he : e ∈ Set.range P.edge then fee (fun j => f.val (P.neighbor j)) he.choose else edgeMetric f e

theorem signed_arm (P : Ports G) (inj : Function.Injective P.edge) (f : Pinned G) (i : Fin 4) :
    signed P f (P.edge i) = fee (fun j => f.val (P.neighbor j)) i := by
  have hit : P.edge i ∈ Set.range P.edge := ⟨i,rfl⟩
  rw [signed,dif_pos hit,inj hit.choose_spec]

private theorem signed_outside (P : Ports G) (f : Pinned G) (xs : PhysicalSteps G) (out : Outside P xs) :
    pathSum (signed P f) xs = pathSum (edgeMetric f) xs := by
  unfold pathSum
  congr 1
  apply List.map_congr_left
  intro e he
  exact dif_neg (out _ he)

theorem route_bound (P : Ports G) (inj : Function.Injective P.edge)
    (all : ∀ e w, G.Joins e P.center w → e ∈ Set.range P.edge)
    (inner : ∀ t, G.terminal t ≠ P.center) (s : Terminal n m) (f g : Pinned G)
    (root : f.val P.center = natural s) (own : g.val (P.neighbor 0) = natural s)
    (long : 3 ≤ siteDist (f.val P.center) (f.val (P.neighbor 1)))
    (p : Route G) (tight : pathLength (lengthOf f.val) p = (dist p.src p.dst : ℝ)) :
    2 * (dist p.src p.dst : ℝ) ≤ pathSum (signed P g) p.steps := by
  let L : Labels n m := fun j => g.val (P.neighbor j)
  have price := natural_distance p.src p.dst
  have realPrice : d (natural p.src) (natural p.dst) = 2 * (dist p.src p.dst : ℝ) := by unfold d; exact_mod_cast price
  rw [← realPrice]
  rcases decompose P all p.steps p.walksTo p.simple (inner _) (inner _) with out | ⟨i,j,ne,⟨T⟩⟩
  · rw [signed_outside P g _ out]
    simpa only [g.property] using chain g p.steps p.walksTo
  · obtain ⟨one,two⟩ := anchored_far P f p s root long tight T
    have factor := turn L (natural p.src) (natural p.dst) i j ne
      (fun q => (one q).trans own.symm) (fun q => (two q).trans own.symm)
    have head := chain g T.head T.left
    have tail := chain g T.tail T.right
    rw [g.property] at head tail
    rw [shape T,signed_outside P g _ T.leftOutside,signed_outside P g _ T.rightOutside,signed_arm P inj,signed_arm P inj]
    dsimp only [L] at factor
    linarith only [head,tail,factor]

end
end Multiflow.DoubleClique.Island.CenterSplit.Rooted
