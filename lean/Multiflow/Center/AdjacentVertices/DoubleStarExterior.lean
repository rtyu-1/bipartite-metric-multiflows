import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorUncrossing

/-! The exterior left by removing two adjacent centers. Each cut incidence
has its own leaf, including when several incidences have the same neighbor. -/
namespace Multiflow.DoubleClique.DoubleStarExterior

open Island Island.SitePrice
open scoped Classical
variable {n m d : ℕ} {G : Network n m}

def exterior (G : Network n m) (v w : Fin G.nV) (e : Fin G.nE) : Prop :=
  (G.edge e).1 ≠ v ∧ (G.edge e).1 ≠ w ∧ (G.edge e).2 ≠ v ∧ (G.edge e).2 ≠ w

noncomputable def baseCost (c : Fin G.nE → ℕ) (v w : Fin G.nV) (f : Pinned G) : ℕ :=
  ∑ e, if exterior G v w e then c e * siteDist (f.val (G.edge e).1) (f.val (G.edge e).2) else 0

noncomputable def rowCost (c : Fin G.nE → ℕ) (v w : Fin G.nV) (ports : Fin d → Fin G.nV)
    (U : Fin d → Site n m) (f : Pinned G) : ℕ :=
  baseCost c v w f + ∑ i, siteDist (f.val (ports i)) (U i)

variable (c : Fin G.nE → ℕ) (v w : Fin G.nV) (ports : Fin d → Fin G.nV) (W : ℤ)

private theorem has_min (U : Fin d → Site n m) :
    ∃ f : Pinned G, ∀ g, rowCost c v w ports U f ≤ rowCost c v w ports U g := by
  classical
  letI : Fintype (Pinned G) := Fintype.ofFinite _
  obtain ⟨f,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Pinned G))
    (rowCost c v w ports U) ⟨SaturatedCenter.pin G,Finset.mem_univ _⟩
  exact ⟨f,fun g => least g (Finset.mem_univ _)⟩

noncomputable def minimizingPin (U : Fin d → Site n m) : Pinned G :=
  Classical.choose (has_min c v w ports U)

noncomputable def price (U : Fin d → Site n m) : ℤ :=
  (rowCost c v w ports U (minimizingPin c v w ports U) : ℤ) - W

theorem price_le (U : Fin d → Site n m) (f : Pinned G) :
    price c v w ports W U ≤ (rowCost c v w ports U f : ℤ) - W :=
  sub_le_sub_right (Int.ofNat_le.mpr ((Classical.choose_spec (has_min c v w ports U)) f)) W

theorem attained (U : Fin d → Site n m) :
    ∃ f : Pinned G, price c v w ports W U = (rowCost c v w ports U f : ℤ) - W :=
  ⟨minimizingPin c v w ports U,rfl⟩

private def combine (op : Site n m → Site n m → Site n m) (idem : ∀ z, op z z = z)
    (f g : Pinned G) : Pinned G :=
  ⟨fun j => op (f.val j) (g.val j),fun t => by simp [f.property,g.property,idem]⟩

private theorem sum_uncross {ι : Type*} [Fintype ι] (a b h x y : ι → ℕ)
    (each : ∀ i, 2 * a i + b i + h i ≤ 2 * (x i + y i)) :
    2 * (∑ i, a i) + (∑ i, b i) + (∑ i, h i) ≤ 2 * ((∑ i, x i) + (∑ i, y i)) := by
  simpa only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i))

theorem submodular (U V : Fin d → Site n m) :
    2 * price c v w ports W (fun i => meet (U i) (V i)) +
      price c v w ports W (fun i => join (U i) (V i)) +
      price c v w ports W (fun i => join (V i) (U i)) ≤
      2 * (price c v w ports W U + price c v w ports W V) := by
  let f := minimizingPin c v w ports U
  let g := minimizingPin c v w ports V
  let a := combine meet meet_self f g
  let b := combine join join_self f g
  let h := combine join join_self g f
  have base : 2 * baseCost c v w a + baseCost c v w b + baseCost c v w h ≤
      2 * (baseCost c v w f + baseCost c v w g) := by
    apply sum_uncross
    intro i
    by_cases live : exterior G v w i
    · simp only [if_pos live, a, b, h, combine]
      let l := (G.edge i).1
      let r := (G.edge i).2
      have t := Nat.mul_le_mul_left (c i) (edge_inequality (f.val l) (f.val r) (g.val l) (g.val r))
      simpa only [l,r,mul_add,mul_left_comm] using t
    · simp [live]
  have leaves : 2 * (∑ i, siteDist (a.val (ports i)) (meet (U i) (V i))) +
      (∑ i, siteDist (b.val (ports i)) (join (U i) (V i))) +
      (∑ i, siteDist (h.val (ports i)) (join (V i) (U i))) ≤
      2 * ((∑ i, siteDist (f.val (ports i)) (U i)) + (∑ i, siteDist (g.val (ports i)) (V i))) :=
    sum_uncross _ _ _ _ _ (fun i => edge_inequality (f.val (ports i)) (U i) (g.val (ports i)) (V i))
  have am := price_le c v w ports W (fun i => meet (U i) (V i)) a
  have bm := price_le c v w ports W (fun i => join (U i) (V i)) b
  have hm := price_le c v w ports W (fun i => join (V i) (U i)) h
  change _ ≤ 2 * (((rowCost c v w ports U f : ℕ) : ℤ)-W + (((rowCost c v w ports V g : ℕ) : ℤ)-W))
  simp only [rowCost,Nat.cast_add] at am bm hm ⊢
  have base' := Int.ofNat_le.mpr base
  have leaves' := Int.ofNat_le.mpr leaves
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at base' leaves'
  linarith

end Multiflow.DoubleClique.DoubleStarExterior
