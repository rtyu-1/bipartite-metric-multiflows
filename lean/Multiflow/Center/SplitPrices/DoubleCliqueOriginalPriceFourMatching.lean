import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPartners

/-! Non-shaved price-four edges end at one-arm sites. The remaining
ordinary edges are two genuinely used zero-price ports. Distinct ordinary
price-four edges of one original slack-one pin consequently form a matching. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open CenterSplit
open private incident from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem price_arm (D : FourFork G c v) (f : Pinned G) (i : FourPorts) :
    price f (D.arm i) = siteDist (f.val v) (f.val (D.neighbor i)) := by
  rcases D.joined i with h|h <;> simp [price,h,siteDist_symm]

private theorem ordinary_ends {e : Fin G.nE} {x y} (ord : IsOrdinaryEdge G e) (join : G.Joins e x y) :
    CutParity.Ordinary G x ∧ CutParity.Ordinary G y := by
  rcases join with h|h <;> simpa [IsOrdinaryEdge,CutParity.Ordinary,h,and_comm] using ord

theorem heavy_gate (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (i : FourPorts) (four : price f (D.arm i) = 4) (heavy : 1/2 < load F (D.arm i))
    (ordinary : CutParity.Ordinary B.G (D.neighbor i)) :
    ∃ (own : FourPorts) (t : Terminal n m), D.neighbor own = B.G.terminal t ∧ own ≠ i ∧
      (∀ j, j ≠ own → CutParity.Ordinary B.G (D.neighbor j)) ∧
      ∀ j, j ≠ own → j ≠ i → price f (D.arm j) = 0 ∧
        ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i) = true ∧ z.1.uses (D.arm j) = true := by
  obtain ⟨a,b,ai,bi,ba,support⟩ := active_zero_partners_above_half B dual D f F feas sat geo i four heavy
  have actual : siteDist (f.val x) (f.val (D.neighbor i)) = 4 := by rwa [price_arm] at four
  obtain ⟨s,u,root,other,_⟩ := natural_pair actual
  have noArm := B.no_own_arm_at_heavy_long dual D.ordinary ordinary _ (D.joined i) f s root
    (by omega) F feas sat geo heavy
  have oz (j) (hj : j ∈ [a,b]) : CutParity.Ordinary B.G (D.neighbor j) := by
    intro t eq
    have p := (support j hj).1
    rw [price_arm,root,eq,f.property] at p
    have same : s = t := roots_equal ((siteDist_eq_zero _ _).mp p)
    exact noArm ⟨D.arm j,by rw [same,← eq]; exact D.joined j⟩
  obtain ⟨h,t,ht⟩ := B.terminal_neighbor D dual
  have hi : h ≠ i := by rintro rfl; exact ordinary t ht
  have ha : h ≠ a := by rintro rfl; exact oz _ (by simp) t ht
  have hb : h ≠ b := by rintro rfl; exact oz _ (by simp) t ht
  have enumerate : ∀ (i a b h : FourPorts), a≠i → b≠i → b≠a → h≠i → h≠a → h≠b →
      ∀ k, k=i ∨ k=a ∨ k=b ∨ k=h := by decide +kernel
  have cover := enumerate i a b h ai bi ba hi ha hb
  refine ⟨h,t,ht,hi,?_,?_⟩
  · intro k kh
    rcases cover k with rfl|rfl|rfl|rfl
    · exact ordinary
    · exact oz _ (by simp)
    · exact oz _ (by simp)
    · exact (kh rfl).elim
  · intro k kh ki
    rcases cover k with rfl|rfl|rfl|rfl
    · exact (ki rfl).elim
    · exact support _ (by simp)
    · exact support _ (by simp)
    · exact (kh rfl).elim

theorem full_gate (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z ∈ F, 0<z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst)
    (i : FourPorts) (four : price f (D.arm i) = 4) (full : load F (D.arm i) = 1)
    (ordinary : CutParity.Ordinary B.G (D.neighbor i)) :
    ∃ (own : FourPorts) (t : Terminal n m), D.neighbor own = B.G.terminal t ∧ own ≠ i ∧
      (∀ j, j ≠ own → CutParity.Ordinary B.G (D.neighbor j)) ∧
      ∀ j, j ≠ own → j ≠ i → price f (D.arm j) = 0 ∧
        ∃ z ∈ F, 0<z.2 ∧ z.1.uses (D.arm i) = true ∧ z.1.uses (D.arm j) = true :=
  heavy_gate B dual D f F feas sat geo i four (by rw [full]; norm_num) ordinary

/-- Two distinct ordinary four-edges cannot share an endpoint. The
stock used in the comparison shaves e and fills j. -/
theorem matching (B : CenterCase n m centerOrigin) (dual : ∀ H : Network n m, PinnedDuality H)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    {e j : Fin B.G.nE} (ne : j ≠ e) (oe : IsOrdinaryEdge B.G e) (oj : IsOrdinaryEdge B.G j)
    (e4 : price f e = 4) (j4 : price f j = 4)
    {x y z : Fin B.G.nV} (atE : B.G.Joins e x y) (atJ : B.G.Joins j x z) : False := by
  obtain ⟨W⟩ := B.shave_price_four f slack e oe e4 (dual _)
  obtain ⟨s,_,_,_,_⟩ := natural_pair j4
  obtain ⟨ox,oy⟩ := ordinary_ends oe atE
  obtain ⟨_,oz⟩ := ordinary_ends oj atJ
  have loops := B.loopScan (by decide) dual s x ox
  obtain ⟨D,first,second⟩ := fourFork_starting_at B.normal ox loops j e ne (by rw [B.one]; decide)
    (by rw [B.one]; decide) (incident atJ) (incident atE)
  have ord (i : FourPorts) (o : IsOrdinaryEdge B.G (D.arm i)) :=
    (ordinary_ends o (D.joined i)).2
  obtain ⟨h,t,tarm,_,_,rest⟩ := full_gate B dual D f W.stock W.feasible W.saturated W.geodesic (0,false)
    (by rwa [first]) (by rw [first]; exact W.full j ne (by omega)) (ord _ (by rwa [first]))
  have diff : (0,true) ≠ h := by
    rintro rfl
    exact ord _ (show IsOrdinaryEdge B.G (D.arm (0,true)) by rwa [second]) t tarm
  have zero := (rest (0,true) diff (by decide)).1
  rw [second,e4] at zero
  contradiction

end
end Multiflow.DoubleClique.Island.PriceFour
