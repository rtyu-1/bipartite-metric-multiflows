import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeLabels
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourRemote

/-! A three-price edge has a natural end and a midpoint end. A geodesic
crossing it spends zero on the natural-root tail and exactly one on the
midpoint tail. The edge labels fix both true roots. -/
namespace Multiflow.DoubleClique.Island.PriceThree
open PriceFour (price)
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
variable {n m : ℕ} {G : Network n m}

inductive RootPair : Site n m → Site n m → Terminal n m → Terminal n m → Prop
  | red {i j : Fin n} {b : Fin m} (ne : i ≠ j) :
    RootPair (.left i) (.midpoint j b) (.inl i) (.inl j)
  | blue {i j : Fin m} {a : Fin n} (ne : i ≠ j) :
    RootPair (.right i) (.midpoint a j) (.inr i) (.inr j)

theorem orient_three (x y : Site n m) (three : siteDist x y=3) :
    ∃ s t, RootPair x y s t ∨ RootPair y x s t := by
  cases x <;> cases y <;> simp [siteDist,leftPrice,rightPrice] at three
  all_goals first | (split_ifs at three <;> contradiction) |
    exact ⟨_,_,Or.inl (.red (by assumption))⟩ | exact ⟨_,_,Or.inl (.blue (by assumption))⟩ |
    exact ⟨_,_,Or.inr (.red (by assumption))⟩ | exact ⟨_,_,Or.inr (.blue (by assumption))⟩

namespace RootPair
variable {x y : Site n m} {s t : Terminal n m} (pair : RootPair x y s t)
include pair

theorem natural_end : x=natural s := by cases pair <;> rfl

theorem root_dist : dist s t=2 := by cases pair <;> simp_all [dist]

theorem midpoint_dist : siteDist y (natural t)=1 := by cases pair <;> simp [natural,siteDist,leftPrice,rightPrice]

theorem price_three : siteDist x y=3 := by cases pair <;> simp_all [siteDist,leftPrice,rightPrice]

theorem midpoint_positive (a : Terminal n m) : 0 < siteDist y (natural a) := by
  by_contra! hz
  have eq := (siteDist_eq_zero _ _).mp (Nat.le_zero.mp hz)
  cases pair <;> cases a <;> contradiction

private theorem resolve {a b : Terminal n m} (strong : dist a b=2) {A C : ℕ}
    (total : A+C=1) (start : siteDist (natural a) x ≤ A) (finish : siteDist y (natural b) ≤ C) :
    a=s ∧ b=t ∧ A=0 ∧ C=1 := by
  have positive := pair.midpoint_positive b
  have zero : A=0 := by omega
  have eq := (siteDist_eq_zero _ _).mp (show siteDist (natural a) x=0 by omega)
  have as' : a=s := PriceFour.roots_equal (eq.trans pair.natural_end)
  subst a
  refine ⟨rfl,?_,zero,by omega⟩
  cases pair with
  | red ne =>
    cases b with
    | inr => simp [dist] at strong
    | inl b =>
      simp only [natural,siteDist,leftPrice,Sum.inl.injEq] at finish ⊢
      split_ifs at finish <;> simp_all
  | blue ne =>
    cases b with
    | inl => simp [dist] at strong
    | inr b =>
      simp only [natural,siteDist,rightPrice,Sum.inr.injEq] at finish ⊢
      split_ifs at finish <;> simp_all
end RootPair

/-- A physical factorization retaining the edge identifiers and all
walk steps. The two costs use the doubled site distance. -/
def Traversal (f : Pinned G) (k : Fin G.nE) (x y : Fin G.nV) (s t : Terminal n m)
    (p : Route G) (a b : ℕ) : Prop :=
  ∃ head tail : PhysicalSteps G, p.steps=head++(k,y)::tail ∧ G.WalksTo (G.terminal p.src) head x ∧
    G.WalksTo y tail (G.terminal p.dst) ∧ p.src=s ∧ p.dst=t ∧
    siteCost f.val head=a ∧ siteCost f.val tail=b

theorem rooted_traversal (f : Pinned G) {k : Fin G.nE} {x y : Fin G.nV} {s t : Terminal n m}
    (edge : G.Joins k x y) (pair : RootPair (f.val x) (f.val y) s t)
    (p : Route G) (hit : p.uses k=true) (strong : dist p.src p.dst=2)
    (geo : pathLength (lengthOf f.val) p=dist p.src p.dst) :
    Traversal f k x y s t p 0 1 ∨ Traversal f k y x t s p 1 0 := by
  obtain ⟨head,tail,u,v,shape,h,link,q⟩ := factor_used_edge p.steps p.walksTo (List.contains_iff_mem.mp hit)
  have full := twice_prices f.val p.steps
  rw [pathLength_eq_steps] at geo
  rw [geo,strong] at full
  norm_num at full
  have cost : siteCost f.val p.steps=4 := by exact_mod_cast full
  rw [shape,siteCost_append] at cost
  have fee : price f k=3 := by rcases edge with eq|eq <;> simpa only [price,eq,siteDist_symm] using pair.price_three
  change _ + (price f k + siteCost f.val tail)=4 at cost
  have outside : siteCost f.val head + siteCost f.val tail=1 := by omega
  have first := distance_le_siteCost f.val head h
  have last := distance_le_siteCost f.val tail q
  rw [f.property] at first last
  have order : (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
    rcases edge with a|a <;> rcases link with b|b <;> rw [a] at b <;> simp_all
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨a,b,c,d⟩ := pair.resolve strong outside first last
    exact .inl ⟨head,tail,shape,h,q,a,b,c,d⟩
  · have rev : dist p.dst p.src=2 := by
      have sym (a b : Terminal n m) : dist b a=dist a b := by
        cases a <;> cases b <;> simp [dist,eq_comm]
      rwa [sym]
    obtain ⟨a,b,c,d⟩ := pair.resolve rev (Nat.add_comm .. ▸ outside)
      (by rwa [siteDist_symm]) (by rwa [siteDist_symm])
    exact .inr ⟨head,tail,shape,h,q,b,a,d,c⟩

end Multiflow.DoubleClique.Island.PriceThree
