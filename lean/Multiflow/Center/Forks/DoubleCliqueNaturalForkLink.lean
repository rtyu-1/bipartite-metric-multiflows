import Multiflow.Center.Forks.DoubleCliqueNaturalForkSplitCost
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorUncrossing
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeInitialGeometry

/-! Project the two split vertices into the link of the original natural
label. This works at every nonnegative capacity on their joining edge. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open SitePrice (meet join meet_self join_self edge_inequality)
open private combine exterior_inequality from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorUncrossing
open private projected_diameter from Multiflow.Center.SplitPrices.DoubleCliquePriceThreeInitialGeometry
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- Price of the two separated stars with a joining edge of capacity w. -/
noncomputable def linkedCost (D : FourFork G c v) (w : ℝ) (h : Pinned G) (q : Fin 2 → Site n m) :=
  splitCost D h q + w * (siteDist (q 0) (q 1) : ℝ) / 2

/-- The vertices of the local complete bipartite graph at a natural root. -/
def InLink (s : Terminal n m) (x : Site n m) : Prop :=
  x = natural s ∨ x = .center ∨ siteDist (natural s) x = 1

private theorem meet_in_link (s : Terminal n m) (x : Site n m) : InLink s (meet (natural s) x) := by
  cases s <;> cases x <;> simp [InLink,meet,natural,siteDist,leftPrice,rightPrice] <;>
    split_ifs <;> simp_all [siteDist,leftPrice,rightPrice]

private theorem linked_diag (D : FourFork G c v) (w : ℝ) (h : Pinned G) (z : Site n m) :
    linkedCost D w h (fun _ => z) = pinnedCost c (D.atSite h z) := by
  simp only [linkedCost,splitCost_diag,(siteDist_eq_zero z z).mpr rfl,Nat.cast_zero,mul_zero,zero_div,add_zero]

/-- Restoring two units of capacity identifies the two split vertices
at no additional price. -/
theorem restore_two (D : FourFork G c v) (f : Pinned G) (minim : f∈minimizers G c)
    (h : Pinned G) (q : Fin 2 → Site n m) : pinnedCost c f ≤ linkedCost D 2 h q := by
  have low := (mem_minimizers _ _).mp minim (D.atSite h (q 0))
  rw [← splitCost_diag] at low
  have leg (b : Bool) : (siteDist (q 0) (h.val (D.neighbor (1,b))) : ℝ) ≤
      siteDist (q 0) (q 1) + (siteDist (q 1) (h.val (D.neighbor (1,b))) : ℝ) := by
    exact_mod_cast siteDist_triangle (q 0) (q 1) (h.val (D.neighbor (1,b)))
  simp only [linkedCost,splitCost,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] at low ⊢
  linarith only [low,leg false,leg true]

private theorem linked_uncross (D : FourFork G c v) (w : ℝ) (nn : 0≤w)
    (f g : Pinned G) (x y : Fin 2 → Site n m) :
    2 * linkedCost D w (combine meet meet_self f g) (fun i => meet (x i) (y i)) +
      linkedCost D w (combine join join_self f g) (fun i => join (x i) (y i)) +
      linkedCost D w (combine join join_self g f) (fun i => join (y i) (x i)) ≤
      2*(linkedCost D w f x + linkedCost D w g y) := by
  let fee (p t : Site n m) : ℝ := (siteDist p t : ℝ) / 2
  have edge (p t a b : Site n m) :
      2*fee (meet p a) (meet t b) + fee (join p a) (join t b) + fee (join a p) (join b t) ≤
      2*(fee p t + fee a b) := by
    have e := (Nat.cast_le (α:=ℝ)).mpr (edge_inequality p t a b)
    push_cast at e
    unfold fee
    linarith
  have arms := Finset.sum_le_sum (s:=Finset.univ) fun (i : FourPorts) _ =>
    edge (x i.1) (f.val (D.neighbor i)) (y i.1) (g.val (D.neighbor i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at arms
  have link := mul_le_mul_of_nonneg_left (edge (x 0) (x 1) (y 0) (y 1)) nn
  simp only [mul_add] at link
  have ext := exterior_inequality D f g
  unfold linkedCost splitCost
  dsimp only [combine] at arms ext ⊢
  simp only [fee] at arms link
  linarith only [arms,link,ext]

/-- A test beating the original minimum at any joining capacity has a
test beating it at the same capacity with two distinct labels in the
link of the original root. -/
theorem localize (D : FourFork G c v) (f : Pinned G) (minim : f∈minimizers G c)
    (s : Terminal n m) (here : f.val v=natural s) (w : ℝ) (nn : 0≤w)
    (bad : ∃ h q, linkedCost D w h q < pinnedCost c f) :
    ∃ h q, (∀ k, InLink s (q k)) ∧ 0 < siteDist (q 0) (q 1) ∧ siteDist (q 0) (q 1) ≤ 2 ∧
      linkedCost D w h q < pinnedCost c f := by
  classical
  let I := Pinned G × (Fin 2 → Site n m)
  letI : Fintype I := Fintype.ofFinite I
  let val (i : I) := linkedCost D w i.1 i.2
  obtain ⟨h₀,q₀,cheap⟩ := bad
  obtain ⟨⟨g,y⟩,_,best⟩ := Finset.univ.exists_min_image val ⟨(h₀,q₀),Finset.mem_univ _⟩
  have least (a : Pinned G) (b : Fin 2 → Site n m) : linkedCost D w g y ≤ linkedCost D w a b :=
    best (a,b) (Finset.mem_univ _)
  have fixed : D.atSite f (natural s)=f := by
    apply Subtype.ext
    funext u
    by_cases eq : u=v <;> simp [FourFork.atSite,eq,here]
  let x (_ : Fin 2) := natural s
  let h := combine meet meet_self f g
  let q (k : Fin 2) := meet (natural s) (y k)
  have idj : (fun k : Fin 2 => join (x k) (y k)) = x := by funext k; cases s <;> rfl
  have diag : linkedCost D w f x = pinnedCost c f := (linked_diag D w f (natural s)).trans (congrArg _ fixed)
  have improve := linked_uncross D w nn f g x y
  rw [idj,diag,linked_diag D w _ (natural s)] at improve
  have keep := (mem_minimizers _ _).mp minim (D.atSite (combine join join_self f g) (natural s))
  have low := least (combine join join_self g f) (fun i => join (y i) (x i))
  have cheaper : linkedCost D w h q < pinnedCost c f := by
    change 2*linkedCost D w h q + _ + _ ≤ _ at improve
    linarith only [improve,keep,low,least h₀ q₀,cheap]
  refine ⟨h,q,fun i => meet_in_link s (y i),?_,projected_diameter s (y 0) (y 1),cheaper⟩
  apply Nat.pos_of_ne_zero
  intro zero
  have eq := (siteDist_eq_zero _ _).mp zero
  have same : q = (fun _ => q 0) := by funext k; fin_cases k <;> first | rfl | exact eq.symm
  have pay : linkedCost D w h q = pinnedCost c (D.atSite h (q 0)) :=
    (congrArg (linkedCost D w h) same).trans (linked_diag D w h _)
  exact (not_lt_of_ge ((mem_minimizers _ _).mp minim _)) (pay ▸ cheaper)

end Multiflow.DoubleClique.Island.NaturalFork
