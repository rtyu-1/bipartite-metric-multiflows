import Multiflow.Center.Forks.DoubleCliqueNaturalForkLink
import Multiflow.Center.Forks.DoubleCliqueNaturalForkSubdivision

/-! The restoring capacity at any unsplittable natural fork is one or two.
A two-site potential in the local link attains the exact threshold. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

structure CriticalLink (D : FourFork G c v) (f : Pinned G) (s : Terminal n m) where
  capacity : ℕ
  cases : capacity = 1 ∨ capacity = 2
  exterior : Pinned G
  sites : Fin 2 → Site n m
  link : ∀ k, InLink s (sites k)
  positive : 0 < siteDist (sites 0) (sites 1)
  short : siteDist (sites 0) (sites 1) ≤ 2
  unit_span : capacity = 1 → siteDist (sites 0) (sites 1) = 2
  lower : ∀ h q, pinnedCost c f ≤ linkedCost D capacity h q
  sharp : linkedCost D capacity exterior sites = pinnedCost c f

/-- The sharp link witnesses the exact restoring capacity, including
against all real capacities strictly below it. -/
theorem CriticalLink.restores_iff {D : FourFork G c v} {f : Pinned G} {s : Terminal n m}
    (E : CriticalLink D f s) (w : ℝ) :
    (∀ h q, pinnedCost c f ≤ linkedCost D w h q) ↔ (E.capacity : ℝ) ≤ w := by
  constructor
  · intro h
    have bound := h E.exterior E.sites
    rw [← E.sharp] at bound
    have pos : (0:ℝ) < siteDist (E.sites 0) (E.sites 1) := by exact_mod_cast E.positive
    unfold linkedCost at bound
    by_contra! lt
    linarith only [bound,mul_lt_mul_of_pos_right lt pos]
  · intro h a q
    have low := E.lower a q
    unfold linkedCost at low ⊢
    linarith only [low,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (siteDist (q 0) (q 1)))]

private theorem critical_at (D : FourFork G c v) (eu : InnerEuler G c)
    (f : Pinned G) (minim : f∈minimizers G c) (s : Terminal n m) (here : f.val v=natural s)
    (k : ℕ) (hk : k=1 ∨ k=2)
    (restored : ∀ h q, pinnedCost c f ≤ linkedCost D k h q)
    (fails : ∃ h q, linkedCost D ((k-1 : ℕ) : ℝ) h q < pinnedCost c f) :
    Nonempty (CriticalLink D f s) := by
  obtain ⟨h,q,near,pos,diam,cheap⟩ := localize D f minim s here _ (Nat.cast_nonneg _) fails
  obtain ⟨p,hp⟩ := pinnedCost_integer_of_euler c eu f
  obtain ⟨a,ha⟩ := splitCost_integer D eu h q
  let d := siteDist (q 0) (q 1)
  have lower := restored h q
  simp only [linkedCost,hp,ha] at cheap lower
  have lowNat : 2*a + (k-1)*d < 2*p := by
    exact_mod_cast (by linarith only [cheap] : 2*(a:ℝ) + ((k-1:ℕ):ℝ)*(d:ℝ) < 2*(p:ℝ))
  have upNat : 2*p ≤ 2*a+k*d := by
    exact_mod_cast (by linarith only [lower] : 2*(p:ℝ) ≤ 2*(a:ℝ) + (k:ℝ)*(d:ℝ))
  change 0<d at pos
  change d≤2 at diam
  have eq : 2*p = 2*a+k*d := by rcases hk with rfl|rfl <;> omega
  have span : k=1 → d=2 := by rintro rfl; omega
  refine ⟨⟨k,hk,h,q,near,pos,diam,span,restored,?_⟩⟩
  have cast : 2*(p:ℝ) = 2*(a:ℝ)+(k:ℝ)*(d:ℝ) := by exact_mod_cast eq
  simp only [linkedCost,hp,ha]
  linarith only [cast]

/-- At a natural minimizer, every complete pairing that fails to split
supplies a sharp local-link price at one of the two critical capacities. -/
theorem criticalLink_of_no_split (D : FourFork G c v) (eu : InnerEuler G c)
    (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned G) (minim : f∈minimizers G c)
    (s : Terminal n m) (here : f.val v=natural s) (noSplit : ¬ SingleSplittableFork G c v) :
    Nonempty (CriticalLink D f s) := by
  classical
  by_cases one : ∀ h q, pinnedCost c f ≤ linkedCost D 1 h q
  · apply critical_at D eu f minim s here 1 (Or.inl rfl) (by simpa using one)
    by_contra! lower
    apply noSplit (single_of_child_prices D dual f (fun p => ?_))
    obtain ⟨h,q,cost⟩ := splitCost_realizes D p
    simpa only [Nat.sub_self,Nat.cast_zero,linkedCost,zero_mul,zero_div,add_zero,cost] using lower h q
  · push_neg at one
    apply critical_at D eu f minim s here 2 (Or.inr rfl) (by simpa using restore_two D f minim)
    simpa using one

end Multiflow.DoubleClique.Island.NaturalFork
