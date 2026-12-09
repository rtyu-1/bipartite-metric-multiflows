import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeRemote
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourOpposite

/-! A heavily loaded three-edge has a unique opposite-class terminal
arm at its natural end. The two remaining ordinary legs at that end
both carry positive turns at zero price in the same physical stock. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open CenterSplit PriceFour
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {x : Fin G.nV}

private theorem zero_at_slot (D : FourFork G c x) (one : ∀ e, c e=1) (f : Pinned G)
    (a b : Fin 4) (ne : a ≠ b) {s t : Terminal n m}
    (pair : RootPair (f.val x) (f.val ((ports D).neighbor a)) s t)
    (p : Route G) (hit : p.uses ((ports D).edge a)=true) (also : p.uses ((ports D).edge b)=true)
    (strong : dist p.src p.dst=2) (geo : pathLength (lengthOf f.val) p=dist p.src p.dst) :
    price f ((ports D).edge b)=0 := by
  let P := ports D
  have high : price f (P.edge a)=3 := by
    change price f (D.arm (slot a))=3
    exact (price_arm _ _ _).trans pair.price_three
  have inj := D.arm.injective.comp slot_bijective.1
  rcases decompose P (covers_ports D one) p.steps p.walksTo p.simple (D.ordinary _).symm (D.ordinary _).symm with no|⟨i,j,_,⟨T⟩⟩
  · exact (no _ (List.contains_iff_mem.mp hit) ⟨a,rfl⟩).elim
  have u := (use_iff inj p T a).mp hit
  have w := (use_iff inj p T b).mp also
  have order : (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
    rcases u with u|u <;> rcases w with w|w
    · exact (ne (u.trans w.symm)).elim
    · exact Or.inl ⟨u.symm,w.symm⟩
    · exact Or.inr ⟨w.symm,u.symm⟩
    · exact (ne (u.trans w.symm)).elim
  have tot := twice_prices f.val p.steps
  rw [pathLength_eq_steps] at geo
  rw [geo,strong] at tot
  norm_num at tot
  have eq : siteCost f.val p.steps=4 := by exact_mod_cast tot
  have sum (xs : PhysicalSteps G) : siteCost f.val xs = ((xs.map Prod.fst).map (price f)).sum := by
    simp [siteCost,price,List.map_map,Function.comp_def]
  rw [sum,T.list_eq] at eq
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,←sum] at eq
  have l := distance_le_siteCost f.val T.head T.left
  have r := distance_le_siteCost f.val T.tail T.right
  rw [f.property] at l r
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have pos := pair.midpoint_positive p.src
    rw [siteDist_symm] at pos
    change 0<siteDist (natural p.src) (f.val (P.neighbor i)) at pos
    change price f (P.edge j)=0
    omega
  · have pos := pair.midpoint_positive p.dst
    change 0<siteDist (f.val (P.neighbor j)) (natural p.dst) at pos
    change price f (P.edge i)=0
    omega

theorem natural_turn_zero (D : FourFork G c x) (one : ∀ e, c e=1) (f : Pinned G)
    (i j : FourPorts) (ne : j ≠ i) {s t : Terminal n m}
    (pair : RootPair (f.val x) (f.val (D.neighbor i)) s t)
    (p : Route G) (hit : p.uses (D.arm i)=true) (also : p.uses (D.arm j)=true)
    (strong : dist p.src p.dst=2) (geo : pathLength (lengthOf f.val) p=dist p.src p.dst) :
    price f (D.arm j)=0 := by
  obtain ⟨a,rfl⟩ := slot_bijective.2 i
  obtain ⟨b,rfl⟩ := slot_bijective.2 j
  exact zero_at_slot D one f a b (fun eq => ne (congrArg slot eq.symm)) pair p hit also strong geo

/-- At the natural end of a heavy three-edge the one true arm has
opposite color, and the two other physical legs are ordinary zero-price
partners with actual positive paths. -/
theorem natural_gate (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (i : FourPorts) (f : Pinned B.G) {s t : Terminal n m}
    (pair : RootPair (f.val v) (f.val (D.neighbor i)) s t) (other : CutParity.Ordinary B.G (D.neighbor i))
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    (heavy : 1/2 < load F (D.arm i)) :
    ∃ (h : FourPorts) (r : Terminal n m), D.neighbor h=B.G.terminal r ∧ dist s r=1 ∧ h≠i ∧
      (∀ j, j≠h → CutParity.Ordinary B.G (D.neighbor j)) ∧
      ∀ j, j≠h → j≠i → price f (D.arm j)=0 ∧
        ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i)=true ∧ z.1.uses (D.arm j)=true := by
  have h3 := pair.price_three
  have noOwn := B.no_own_arm_at_heavy_long dual D.ordinary other (D.arm i) (D.joined i) f s pair.natural_end
    (by omega) F valid sat geo heavy
  obtain ⟨a,b,ai,bi,ba,turn⟩ := active_partners_above_half B dual D F valid sat i heavy
  have fine (j) (m : j ∈ [a,b]) : price f (D.arm j)=0 ∧
      ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i)=true ∧ z.1.uses (D.arm j)=true := by
    obtain ⟨z,hz,pos,atI,atJ⟩ := turn j m
    have ji : j≠i := by rcases (by simpa using m : j=a ∨ j=b) with rfl|rfl <;> assumption
    exact ⟨natural_turn_zero D B.one f i j ji pair z.1 atI atJ (sat.2 z hz pos) (geo z hz pos),z,hz,pos,atI,atJ⟩
  have ord (j) (m : j ∈ [a,b]) : CutParity.Ordinary B.G (D.neighbor j) := by
    intro r eq
    have zero := (fine j m).1
    rw [price_arm,pair.natural_end,eq,f.property] at zero
    have rt := PriceFour.roots_equal ((siteDist_eq_zero _ _).mp zero)
    exact noOwn ⟨D.arm j,by rw [rt,←eq]; exact D.joined j⟩
  obtain ⟨h,r,arm⟩ := B.terminal_neighbor D dual
  have hi : h≠i := by rintro rfl; exact other r arm
  have ha : h≠a := by rintro rfl; exact ord _ (by simp) r arm
  have hb : h≠b := by rintro rfl; exact ord _ (by simp) r arm
  have apart : s≠r := by rintro rfl; exact noOwn ⟨D.arm h,arm ▸ D.joined h⟩
  have notSame : dist s r ≠ 2 := by
    intro same
    have bad : 3 ≤ price f (D.arm h) := by rw [price_arm,pair.natural_end,arm,f.property,natural_distance,same]; decide
    have used : load F (D.arm h)=1 := by
      have link : B.G.Joins (D.arm h) v (B.G.terminal r) := arm ▸ D.joined h
      simpa [B.one] using incident_full_of_terminalLoad valid r (sat.1 r) (D.arm h)
        (by rcases link with l|l <;> simp [l])
    have bound := natural_long_load_le B dual D f F valid sat geo s pair.natural_end hi
      (by rw [price_arm,h3]) bad
    linarith
  have mixed : dist s r=1 := by cases s <;> cases r <;> simp_all [dist]
  have enum : ∀ (i a b h : FourPorts), a≠i → b≠i → b≠a → h≠i → h≠a → h≠b →
      ∀ k, k=i ∨ k=a ∨ k=b ∨ k=h := by decide +kernel
  have cover := enum i a b h ai bi ba hi ha hb
  refine ⟨h,r,arm,mixed,hi,?_,?_⟩
  · intro j jh
    rcases cover j with rfl|rfl|rfl|rfl
    · exact other
    · exact ord _ (by simp)
    · exact ord _ (by simp)
    · exact (jh rfl).elim
  · intro j jh ji
    rcases cover j with rfl|rfl|rfl|rfl
    · exact (ji rfl).elim
    · exact fine _ (by simp)
    · exact fine _ (by simp)
    · exact (jh rfl).elim

open private ordinary_ends from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel

/-- Physical incidence at the natural end of a second three-edge of the
same pin. In particular the shaved three-edge cannot be one of its
ordinary neighbors at this end. -/
theorem Witness.natural_incidence {B : CenterCase n m centerOrigin} {f : Pinned B.G} {e : Fin B.G.nE}
    (W : Witness B f e) (dual : ∀ H : Network n m, PinnedDuality H)
    {g k : Fin B.G.nE} (remote : g≠e) (ne : k≠g) (og : IsOrdinaryEdge B.G g)
    {x y z : Fin B.G.nV} (edge : B.G.Joins g x y) (side : B.G.Joins k x z)
    {s t : Terminal n m} (pair : RootPair (f.val x) (f.val y) s t) :
    (∃ r, z=B.G.terminal r ∧ dist s r=1) ∨
      (CutParity.Ordinary B.G z ∧ price f k=0 ∧
        ∃ a ∈ W.stock, 0<a.2 ∧ a.1.uses g=true ∧ a.1.uses k=true) := by
  obtain ⟨ox,oy⟩ := ordinary_ends og edge
  have loops := B.loopScan (by decide) dual s x ox
  obtain ⟨D,first,second⟩ := fourFork_starting_at B.normal ox loops g k ne.symm (by rw [B.one]; decide)
    (by rw [B.one]; decide) (incident edge) (incident side)
  have left := neighbor_unique (D.joined (0,false)) (first ▸ edge)
  have right := neighbor_unique (D.joined (0,true)) (second ▸ side)
  have long : price f g=3 := by rw [←first,price_arm,left]; exact pair.price_three
  have full : load W.stock (D.arm (0,false))=1 := first ▸ W.full g remote (by omega)
  obtain ⟨h,r,arm,opp,_,ord,rest⟩ := natural_gate B dual D (0,false) f (left ▸ pair) (left ▸ oy)
    W.stock W.feasible W.saturated W.geodesic (by rw [full]; norm_num)
  by_cases term : (0,true)=h
  · exact .inl ⟨r,right.symm.trans (term ▸ arm),opp⟩
  · obtain ⟨zero,path⟩ := rest (0,true) term (by decide)
    rw [second] at zero
    rw [first,second] at path
    exact .inr ⟨right ▸ ord _ term,zero,path⟩

end
end Multiflow.DoubleClique.Island.PriceThree
