import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeNaturalGate
import Multiflow.Center.SplitPrices.DoubleCliqueThreePriceBudget
import Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners

/-! Even at load one third a three-edge at a natural vertex without its
owner arm has two ordinary zero-price partners in the original pin.
A sole partner would have price zero for all critical pins and could
itself be shaved beyond a sixth, forcing a bypass. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open CenterSplit Finset PriceFour ShavingRegion
open private ordinary_arm from Multiflow.Center.SplitPrices.DoubleCliquePriceFourOriginalGate
open private shave combine_pay from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
open private positive_use from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm
open private other_used from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPorts
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {x : Fin B.G.nV}

private theorem partner (D : FourFork B.G B.c x) (p : Route B.G) (i : FourPorts)
    (used : p.uses (D.arm i)=true) : ∃ j, j≠i ∧ p.uses (D.arm j)=true := by
  obtain ⟨a,rfl⟩ := slot_bijective.2 i
  obtain ⟨b,bn,hit⟩ := other_used D B.one p a used
  exact ⟨slot b,slot_bijective.1.ne bn,hit⟩

/-- One positive route at the unperturbed one-third stock transports the
zero price of either of its natural-end partners to all three-price rows. -/
private theorem common_zero (dual : ∀ H : Network n m, PinnedDuality H) (D : FourFork B.G B.c x)
    (i j : FourPorts) (ne : j≠i) (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {s t : Terminal n m} (pair : RootPair (f.val x) (f.val (D.neighbor i)) s t)
    (oe : IsOrdinaryEdge B.G (D.arm i)) (F : Stock B.G) (valid : Feasible B.G B.c F)
    (sat : SaturatedPairing B.G B.c F) (cap : ∀ k, load F k ≤ capacity B.c (D.arm i) k)
    {z : Route B.G × ℝ} (mem : z∈F) (pos : 0<z.2) (hit : z.1.uses (D.arm i)=true)
    (also : z.1.uses (D.arm j)=true) (g : Pinned B.G)
    (gs : pinnedCost B.c g=terminalCeiling B.G B.c+1) (pg : price g (D.arm i)=3) : price g (D.arm j)=0 := by
  have four := (price_arm D f i).trans pair.price_three
  have labels := B.price_three_labels dual (D.arm i) oe f g slack gs four pg
  have atPort : (f.val x,f.val (D.neighbor i))=(g.val x,g.val (D.neighbor i)) := by
    rcases D.joined i with eq|eq
    · simpa [eq] using labels
    · rw [eq] at labels
      exact congrArg Prod.swap labels
  have gp : RootPair (g.val x) (g.val (D.neighbor i)) s t := by
    obtain ⟨l,r⟩ := Prod.mk.inj atPort; rwa [←l,←r]
  exact natural_turn_zero D B.one g i j ne gp z.1 hit also (sat.2 z mem pos)
    ((tight_stock B (D.arm i) F valid sat cap g gs pg).2 _ mem pos)

private theorem shave_partner (dual : ∀ H : Network n m, PinnedDuality H)
    (e j : Fin B.G.nE) (ne : j≠e) (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j)
    (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1) (three : price f e=3)
    (zero : ∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 → price g e=3 → price g j=0) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ load F e=1/3 ∧ load F j≤4/5 ∧
      ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst := by
  let δ (k : Fin B.G.nE) := shave (G:=B.G) e (2/3) k + shave (G:=B.G) j (1/5) k
  have nn k : 0 ≤ δ k := by dsimp [δ,shave]; split_ifs <;> norm_num
  have ord k (h : 0<δ k) : IsOrdinaryEdge B.G k := by
    by_cases a : k=e
    · exact a ▸ oe
    by_cases b : k=j
    · exact b ▸ oj
    simp [δ,shave,a,b] at h
  have fee (g : Pinned B.G) : charge B δ g=(price g e:ℝ)/2*(2/3)+(price g j:ℝ)/2*(1/5) :=
    combine_pay e j _ _ g
  have allowed (g : Pinned B.G) (gs : pinnedCost B.c g=terminalCeiling B.G B.c+1) : charge B δ g≤1 := by
    rw [fee]
    by_cases hi : price g e=3
    · rw [hi,zero g gs hi]; norm_num
    · have a := B.price_at_most_three dual g gs e oe
      have ra : (price g e : ℝ) ≤ 2 := by exact_mod_cast (show price g e≤2 by omega)
      have rb : (price g j : ℝ) ≤ 3 := by exact_mod_cast B.price_at_most_three dual g gs j oj
      linarith
  obtain ⟨F,valid,sat,caps⟩ := (ShavingRegion.exact B (dual _) δ nn ord
    (by norm_num [δ,shave,sum_add_distrib])).mpr allowed
  have tight : charge B δ f=1 := by rw [fee,three,zero f slack three]; norm_num
  obtain ⟨geo,full⟩ := tight_routes B δ f F slack tight valid sat caps
  have he := full e (by change 0 < (price f e:ℝ)/2; rw [three]; norm_num)
  have hj := caps j
  exact ⟨F,valid,sat,by norm_num [δ,shave,ne.symm,B.one] at he; exact he,
    by norm_num [δ,shave,ne,B.one] at hj; exact hj,geo⟩

theorem unowned_sides (dual : ∀ H : Network n m, PinnedDuality H) (D : FourFork B.G B.c x)
    (i : FourPorts) (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c+1)
    {s t : Terminal n m} (pair : RootPair (f.val x) (f.val (D.neighbor i)) s t)
    (oi : CutParity.Ordinary B.G (D.neighbor i)) (absent : ¬∃ e, B.G.Joins e x (B.G.terminal s)) :
    ∃ a b : FourPorts, a≠i ∧ b≠i ∧ b≠a ∧ ∀ j ∈ [a,b], CutParity.Ordinary B.G (D.neighbor j) ∧
      ∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 → price g (D.arm i)=3 → price g (D.arm j)=0 := by
  have oe := ordinary_arm B D i oi
  have hi := (price_arm D f i).trans pair.price_three
  have oz (j : FourPorts) (zero : price f (D.arm j)=0) : CutParity.Ordinary B.G (D.neighbor j) := by
    intro r term
    rw [price_arm,pair.natural_end,term,f.property] at zero
    have sr := roots_equal ((siteDist_eq_zero _ _).mp zero)
    exact absent ⟨D.arm j,by rw [sr,←term]; exact D.joined j⟩
  obtain ⟨V,vf,vs,vc⟩ := saturated_stock B (dual _) _ oe (fun g gs => B.no_price_four dual g gs _ oe)
  have third := (tight_stock B _ V vf vs vc f slack hi).1
  obtain ⟨p,w,mw,wp,atI⟩ := positive_use V (D.arm i) (by rw [third]; norm_num)
  obtain ⟨a,ai,atA⟩ := partner D p i atI
  have zeroA := common_zero dual D i a ai f slack pair oe V vf vs vc mw wp atI atA
  have oa := oz a (zeroA f slack hi)
  obtain ⟨U,uf,us,ui,ua,geo⟩ := shave_partner dual _ _ (D.arm.injective.ne ai) oe (ordinary_arm B D a oa) f slack hi zeroA
  obtain ⟨z,mem,pos,ii,skip⟩ := bypass_partner_of_gap B dual D U uf us i a ai (by linarith only [ui,ua])
  obtain ⟨b,bi,bb⟩ := partner D z.1 i ii
  have ba : b≠a := by rintro rfl; exact Bool.noConfusion (bb.symm.trans skip)
  have caps (k) : load U k ≤ capacity B.c (D.arm i) k := by
    by_cases eq : k=D.arm i
    · subst k; rw [ui]; norm_num [capacity,B.one]
    · simpa [capacity,eq] using uf.2 k
  have zeroB := common_zero dual D i b bi f slack pair oe U uf us caps mem pos ii bb
  refine ⟨a,b,ai,bi,ba,?_⟩
  intro j memJ
  rcases (by simpa using memJ : j=a ∨ j=b) with rfl|rfl
  · exact ⟨oa,zeroA⟩
  · exact ⟨oz _ (zeroB f slack hi),zeroB⟩

end
end Multiflow.DoubleClique.Island.PriceThree
