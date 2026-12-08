import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeUnownedSides

/-! The initial corner with remaining capacities one third, five sixths,
five sixths. A critical row with a three-price side cannot have both
other ordinary ports priced at least two: the heavy side needs two
distinct positive turns. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open CenterSplit Finset ShavingRegion PriceFour
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private ordinary_arm from Multiflow.Center.SplitPrices.DoubleCliquePriceFourOriginalGate
open private shave combine_pay from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {x : Fin B.G.nV}

private theorem no_232 (dual : ∀ H : Network n m, PinnedDuality H) (D : FourFork B.G B.c x)
    (i a b : FourPorts) (ai : a≠i) (bi : b≠i) (ba : b≠a)
    (oi : IsOrdinaryEdge B.G (D.arm i)) (oa : IsOrdinaryEdge B.G (D.arm a))
    (sep : ∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 →
      ¬(price g (D.arm i)=3 ∧ price g (D.arm a)=3))
    (g : Pinned B.G) (gs : pinnedCost B.c g=terminalCeiling B.G B.c+1)
    (p2 : price g (D.arm i)=2) (p3 : price g (D.arm a)=3) : price g (D.arm b) ≤ 1 := by
  let e := D.arm i
  let j := D.arm a
  have ne : e≠j := D.arm.injective.ne ai.symm
  obtain ⟨F,valid,sat,ce,cj⟩ := (B.two_fifths_iff dual e j ne oi oa).mpr sep
  let δ (k : Fin B.G.nE) := shave (G:=B.G) e (2/5) k + shave (G:=B.G) j (2/5) k
  have cost : charge B δ g=1 := by
    rw [show charge B δ g=(price g e:ℝ)/2*(2/5)+(price g j:ℝ)/2*(2/5) from
      combine_pay e j _ _ g]
    change (price g (D.arm i):ℝ)/2 * (2/5) + (price g (D.arm a):ℝ)/2 * (2/5) = _
    rw [p2,p3]; norm_num
  have caps (k) : load F k ≤ (B.c k:ℝ) - δ k := by
    by_cases l : k=e
    · subst k; norm_num [δ,shave,ne,B.one]; linarith only [ce]
    by_cases r : k=j
    · subst k; norm_num [δ,shave,ne.symm,B.one]; linarith only [cj]
    · simpa [δ,shave,l,r] using valid.2 k
  obtain ⟨geo,full⟩ := tight_routes B δ g F gs cost valid sat caps
  have number := full j (by change 0 < (price g (D.arm a):ℝ)/2; rw [p3]; norm_num)
  have main : 1/2 < load F (D.arm a) := by change 1/2 < load F j; norm_num [δ,shave,ne.symm,B.one] at number; linarith
  obtain ⟨l,r,la,ra,lr,partners⟩ := active_partners_above_half B dual D F valid sat a main
  have cheap k (mem : k ∈ [l,r]) : price g (D.arm k)≤1 := by
    obtain ⟨z,hz,pos,mainHit,sideHit⟩ := partners k mem
    have ka : k≠a := by rcases (by simpa using mem : k=l ∨ k=r) with rfl|rfl <;> assumption
    have le := turn_price_bound g z.1 (D.arm.injective.ne ka.symm) mainHit sideHit (geo z hz pos)
    omega
  have li : l≠i := by intro eq; have h := cheap l (by simp); rw [eq,p2] at h; omega
  have ri : r≠i := by intro eq; have h := cheap r (by simp); rw [eq,p2] at h; omega
  have all : ∀ i a b l r : FourPorts, a≠i → b≠i → b≠a → l≠a → r≠a → r≠l →
      l≠i → r≠i → b=l ∨ b=r := by decide +kernel
  rcases all i a b l r ai bi ba la ra lr li ri with eq|eq <;> exact cheap _ (by simp [eq])

/-- Without a simultaneous pair of three-price edges, a critical row at
this initial corner either charges the main edge alone or has main price
two and total side price four. -/
theorem initial_rows (dual : ∀ H : Network n m, PinnedDuality H) (D : FourFork B.G B.c x)
    (i a b : FourPorts) (ai : a≠i) (bi : b≠i) (ba : b≠a)
    (oi : IsOrdinaryEdge B.G (D.arm i)) (oa : IsOrdinaryEdge B.G (D.arm a)) (ob : IsOrdinaryEdge B.G (D.arm b))
    (zero : ∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 → price g (D.arm i)=3 →
      price g (D.arm a)=0 ∧ price g (D.arm b)=0)
    (g : Pinned B.G) (gs : pinnedCost B.c g=terminalCeiling B.G B.c+1) :
    4*price g (D.arm i)+price g (D.arm a)+price g (D.arm b)≤12 ∧
      (4*price g (D.arm i)+price g (D.arm a)+price g (D.arm b)=12 →
        (price g (D.arm i)=3 ∧ price g (D.arm a)=0 ∧ price g (D.arm b)=0) ∨
        (price g (D.arm i)=2 ∧ price g (D.arm a)+price g (D.arm b)=4)) := by
  have sep h hs p := And.intro (show price h (D.arm a)≠3 by rw [(zero h hs p).1]; decide)
    (show price h (D.arm b)≠3 by rw [(zero h hs p).2]; decide)
  have main := B.price_at_most_three dual g gs _ oi
  have left := B.price_at_most_three dual g gs _ oa
  have right := B.price_at_most_three dual g gs _ ob
  by_cases three : price g (D.arm i)=3
  · obtain ⟨l,r⟩ := zero g gs three
    simp [three,l,r]
  by_cases two : price g (D.arm i)=2
  · have ab : price g (D.arm a)=3 → price g (D.arm b)≤1 :=
      no_232 dual D i a b ai bi ba oi oa (fun h hs p => (sep h hs p.1).1 p.2) g gs two
    have rev : price g (D.arm b)=3 → price g (D.arm a)≤1 :=
      no_232 dual D i b a bi ai ba.symm oi ob (fun h hs p => (sep h hs p.1).2 p.2) g gs two
    omega
  · omega

def initialReduction (D : FourFork B.G B.c x) (i a b : FourPorts) (k : Fin B.G.nE) : ℝ :=
  shave (G:=B.G) (D.arm i) (2/3) k + shave (G:=B.G) (D.arm a) (1/6) k + shave (G:=B.G) (D.arm b) (1/6) k

theorem initial_charge (D : FourFork B.G B.c x) (i a b : FourPorts) (g : Pinned B.G) :
    12*charge B (initialReduction D i a b) g =
      (4*price g (D.arm i)+price g (D.arm a)+price g (D.arm b) : ℕ) := by
  simp [initialReduction,charge,shave,mul_add,sum_add_distrib,mul_ite,lengthOf,price]
  ring

/-- The initial physical stock on fixed port indices, together with the
possible price triples of every critical row that becomes tight there. -/
theorem initial_shave_at (dual : ∀ H : Network n m, PinnedDuality H) (D : FourFork B.G B.c x)
    (i a b : FourPorts) (ai : a≠i) (bi : b≠i) (ba : b≠a)
    (oi : CutParity.Ordinary B.G (D.neighbor i)) (oa : CutParity.Ordinary B.G (D.neighbor a))
    (ob : CutParity.Ordinary B.G (D.neighbor b)) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (main : price f (D.arm i)=3)
    (zero : ∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 → price g (D.arm i)=3 →
      price g (D.arm a)=0 ∧ price g (D.arm b)=0) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
        (∀k, load F k ≤ (B.c k:ℝ)-initialReduction D i a b k) ∧
        load F (D.arm i)=1/3 ∧ load F (D.arm a)≤5/6 ∧ load F (D.arm b)≤5/6 ∧
        (∀ z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst) ∧
        ∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 →
          charge B (initialReduction D i a b) g=1 →
          (price g (D.arm i)=3 ∧ price g (D.arm a)=0 ∧ price g (D.arm b)=0) ∨
          (price g (D.arm i)=2 ∧ price g (D.arm a)+price g (D.arm b)=4) := by
  have rows := initial_rows dual D i a b ai bi ba (ordinary_arm B D i oi) (ordinary_arm B D a oa) (ordinary_arm B D b ob) zero
  let δ := initialReduction D i a b
  have nn k : 0 ≤ δ k := by dsimp [δ,initialReduction,shave]; split_ifs <;> norm_num
  have ord k (p : 0 < δ k) : IsOrdinaryEdge B.G k := by
    by_cases l : k=D.arm i
    · exact l ▸ ordinary_arm B D i oi
    by_cases r : k=D.arm a
    · exact r ▸ ordinary_arm B D a oa
    by_cases h : k=D.arm b
    · exact h ▸ ordinary_arm B D b ob
    simp [δ,initialReduction,shave,l,r,h] at p
  have total : ∑ k, δ k ≤ 1 := by norm_num [δ,initialReduction,shave,sum_add_distrib]
  have charge (g) (gs : pinnedCost B.c g=terminalCeiling B.G B.c+1) : ShavingRegion.charge B δ g ≤ 1 := by
    have bound : ((4*price g (D.arm i)+price g (D.arm a)+price g (D.arm b):ℕ):ℝ)≤12 := by exact_mod_cast (rows g gs).1
    linarith only [bound,initial_charge D i a b g]
  obtain ⟨F,valid,sat,caps⟩ := (ShavingRegion.exact B (dual _) δ nn ord total).mpr charge
  have ff := initial_charge D i a b f
  have paid : ShavingRegion.charge B δ f=1 := by
    rw [main,(zero f slack main).1,(zero f slack main).2] at ff
    norm_num at ff
    linarith only [ff]
  obtain ⟨geo,full⟩ := tight_routes B δ f F slack paid valid sat caps
  have ie := D.arm.injective.ne ai
  have ib := D.arm.injective.ne bi
  have bx := D.arm.injective.ne ba
  have use := full (D.arm i) (by change 0 < (price f (D.arm i):ℝ)/2; rw [main]; norm_num)
  refine ⟨F,valid,sat,caps,?_,?_,?_,geo,?_⟩
  · norm_num [δ,initialReduction,shave,B.one,ie.symm,ib.symm] at use; exact use
  · have l := caps (D.arm a); norm_num [δ,initialReduction,shave,B.one,ie,bx.symm] at l; exact l
  · have l := caps (D.arm b); norm_num [δ,initialReduction,shave,B.one,ib,bx] at l; exact l
  · intro g gs p
    apply (rows g gs).2
    have eq := initial_charge D i a b g
    rw [p] at eq
    exact_mod_cast (show ((4*price g (D.arm i)+price g (D.arm a)+price g (D.arm b):ℕ):ℝ)=12 by linarith only [eq])

/-- A saturated original stock for the equal one-sixth side reductions.
The classification is for the very same two ordinary ports and every
critical pin on this reduced graph. -/
theorem unowned_initial (dual : ∀ H : Network n m, PinnedDuality H) (D : FourFork B.G B.c x)
    (i : FourPorts) (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {s t : Terminal n m} (pair : RootPair (f.val x) (f.val (D.neighbor i)) s t)
    (oi : CutParity.Ordinary B.G (D.neighbor i)) (absent : ¬∃ e, B.G.Joins e x (B.G.terminal s)) :
    ∃ a b : FourPorts, a≠i ∧ b≠i ∧ b≠a ∧
      CutParity.Ordinary B.G (D.neighbor a) ∧ CutParity.Ordinary B.G (D.neighbor b) ∧
      (∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 → price g (D.arm i)=3 →
        price g (D.arm a)=0 ∧ price g (D.arm b)=0) ∧
      ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
        (∀k, load F k ≤ (B.c k:ℝ)-initialReduction D i a b k) ∧
        load F (D.arm i)=1/3 ∧ load F (D.arm a)≤5/6 ∧ load F (D.arm b)≤5/6 ∧
        (∀ z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst) ∧
        ∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 →
          charge B (initialReduction D i a b) g=1 →
          (price g (D.arm i)=3 ∧ price g (D.arm a)=0 ∧ price g (D.arm b)=0) ∨
          (price g (D.arm i)=2 ∧ price g (D.arm a)+price g (D.arm b)=4) := by
  obtain ⟨a,b,ai,bi,ba,ok⟩ := unowned_sides dual D i f slack pair oi absent
  obtain ⟨oa,za⟩ := ok a (by simp)
  obtain ⟨ob,zb⟩ := ok b (by simp)
  have zero g gs p := And.intro (za g gs p) (zb g gs p)
  exact ⟨a,b,ai,bi,ba,oa,ob,zero, initial_shave_at dual D i a b ai bi ba oi oa ob f slack
    ((price_arm D f i).trans pair.price_three) zero⟩

end
end Multiflow.DoubleClique.Island.PriceThree
