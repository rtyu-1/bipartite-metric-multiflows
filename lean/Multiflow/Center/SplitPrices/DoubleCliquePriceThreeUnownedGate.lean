import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeUnownedArm

/-! An arbitrary physical unowned natural end admits a standard fork:
the main three-edge is port 0, the actual opposite terminal arm is
port 2, and the remaining ports are common zero-price ordinary legs. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open CenterSplit PriceFour
open private align from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPartners
open private ordinary_ends price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} {B : CenterCase n m centerOrigin}

theorem standard_unowned (dual : ∀ H : Network n m, PinnedDuality H) (e : Fin B.G.nE)
    (oe : IsOrdinaryEdge B.G e) (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {u w : Fin B.G.nV} {s t : Terminal n m} (edge : B.G.Joins e u w) (pair : RootPair (f.val u) (f.val w) s t)
    (absent : ¬∃ k, B.G.Joins k u (B.G.terminal s)) :
    ∃ (D : FourFork B.G B.c u) (b : Terminal n m),
      (ports D).edge 0=e ∧ (ports D).neighbor 0=w ∧ (ports D).neighbor 2=B.G.terminal b ∧ dist s b=1 ∧
      CutParity.Ordinary B.G ((ports D).neighbor 1) ∧ CutParity.Ordinary B.G ((ports D).neighbor 3) ∧
      f.val ((ports D).neighbor 1)=natural s ∧ f.val ((ports D).neighbor 3)=natural s ∧
      ∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 → price g e=3 →
        price g ((ports D).edge 1)=0 ∧ price g ((ports D).edge 3)=0 := by
  obtain ⟨ou,ow⟩ := ordinary_ends oe edge
  obtain ⟨D⟩ := B.at_vertex dual s u ou
  obtain ⟨i,main⟩ := D.cover e (by rw [B.one]; decide) (incident edge)
  obtain ⟨h,b,arm⟩ := B.terminal_neighbor D dual
  have far := neighbor_unique (D.joined i) (main ▸ edge)
  have oi : CutParity.Ordinary B.G (D.neighbor i) := far ▸ ow
  have spine : RootPair (f.val u) (f.val (D.neighbor i)) s t := far ▸ pair
  have hi : h≠i := by rintro rfl; exact oi b arm
  have mix := unowned_arm_opposite dual D i f slack spine oi absent h b arm
  obtain ⟨p,pi,ph⟩ := align i h hi
  let σ := (Equiv.swap ((1:Fin 2),false) (0,true)).trans p
  let E := D.permuted σ
  have fixI : σ (0,false)=i := by simpa [σ,Equiv.swap_apply_def] using pi
  have fixH : σ (1,false)=h := by simpa [σ,Equiv.swap_apply_def] using ph
  have first : E.arm (0,false)=e := by change D.arm (σ (0,false))=e; rw [fixI,main]
  have end0 : E.neighbor (0,false)=w := by change D.neighbor (σ (0,false))=w; rw [fixI,far]
  have tag : E.neighbor (1,false)=B.G.terminal b := by change D.neighbor (σ (1,false))=B.G.terminal b; rw [fixH,arm]
  obtain ⟨a,c,ai,ci,ca,props⟩ := unowned_sides dual E (0,false) f slack (end0 ▸ pair) (end0 ▸ ow) absent
  have al : a≠(1,false) := by intro eq; exact (props a (by simp)).1 b (eq ▸ tag)
  have cl : c≠(1,false) := by intro eq; exact (props c (by simp)).1 b (eq ▸ tag)
  have choices : ∀ a c : FourPorts, a≠(0,false) → c≠(0,false) → c≠a → a≠(1,false) → c≠(1,false) →
      ((0,true)=a ∨ (0,true)=c) ∧ ((1,true)=a ∨ (1,true)=c) := by
    rintro ⟨k,l⟩ ⟨j,r⟩
    fin_cases k <;> fin_cases j <;> cases l <;> cases r <;> decide
  obtain ⟨l,r⟩ := choices a c ai ci ca al cl
  have lc := props (0,true) (by simpa using l)
  have rc := props (1,true) (by simpa using r)
  have mainThree := (price_arm E f (0,false)).trans (show siteDist (f.val u) (f.val (E.neighbor (0,false)))=3 from
    end0 ▸ pair.price_three)
  have label (k) (zero : price f (E.arm k)=0) : f.val (E.neighbor k)=natural s := by
    rw [price_arm] at zero
    exact ((siteDist_eq_zero ..).mp zero).symm.trans pair.natural_end
  exact ⟨E,b,first,end0,tag,mix,lc.1,rc.1,label _ (lc.2 f slack mainThree),label _ (rc.2 f slack mainThree),
    fun g gs eq => ⟨lc.2 g gs (first ▸ eq),rc.2 g gs (first ▸ eq)⟩⟩

end
end Multiflow.DoubleClique.Island.PriceThree
