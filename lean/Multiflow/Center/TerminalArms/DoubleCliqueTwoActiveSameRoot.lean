import Multiflow.Algorithm.FlowAssembly.DoubleCliqueSameRootTurnBounds
import Multiflow.Center.NeighborLabels.DoubleCliqueVariablePartner
import Multiflow.Center.NeighborLabels.DoubleCliqueNeighborTurnRoles
import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveReceiver
import Multiflow.Center.TerminalArms.DoubleCliqueOppositeNeighborTurns

/-! A second true arm at the source root makes the two receiving deficits
too small. Each nonshared sharp witness needs two units, while together
they can obtain at most two on the physical half-flow. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit PriceFour.Mixed NeighborBounds
open private cut_oriented from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourDestinations
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {w : Fin B.G.nV}
  {E : FourFork B.G B.c w} {s : Terminal n m}

/-- The two nonshared deficits total at most two if the terminal arms at both
ends are rooted at s. This estimate uses one set of physical turn masses. -/
theorem SingleArm.rooted_same_root_deficit_sum (T : SingleArm E s) (W : NaturalArmWitnesses T)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (partner : ∃ c, dist s c=2)
    (half : load F ((ports E).edge (ordinaryPort i))=1/2) (ordered : ∀ a∈F, 0<a.2 → ∀ l r : Fin 4,
      Through (P:=ports E) (s:=B.G.terminal a.1.src) (t:=B.G.terminal a.1.dst) a.1.steps l r →
      (l=ordinaryPort i → a.1.src=s) ∧ (r=ordinaryPort i → a.1.dst=s) ∧
      (l=0 → a.1.src=s) ∧ (r=0 → a.1.dst=s)) :
    T.deficit F (barrierRow s (W.root j) j) + T.deficit F (barrierRow s (W.root k) k) ≤ 2 := by
  let M := mass F (ports E)
  let x := W.root j
  let y := W.root k
  let p := rd s x
  let q := rd s y
  have paid := pair_invoice T F (barrierRow s x j) (barrierRow s y k) valid.1 i j k ij ik jk
    8 (2*q) (2*p) (-2*p) (-2*q) (8-2*p-2*q) (by
      intro a ha pos l r lr path
      obtain ⟨si,so,ai,ao⟩ := ordered a ha pos l r path
      obtain ⟨c,same,cin,cout⟩ := shared_partner_on_turn partner (sat.2 a ha pos) lr si so
      have L := physicalRoles i j l r ij
      have R := physicalRoles i j r l ij
      have strong : rd a.1.src a.1.dst=2 := by exact_mod_cast sat.2 a ha pos
      have bound := weighted_same_root s c x y a.1.src a.1.dst (physicalRole i j l) (physicalRole i j r)
        (fun eq => lr (L.1 eq)) strong same (fun h => ai (L.2.1 h)) (fun h => ao (R.2.1 h))
        (fun h => cin (L.2.2 h)) (fun h => cout (R.2.2 h))
      obtain ⟨xl,yl⟩ := physicalPins s x y i j k ij ik jk l
      obtain ⟨xr,yr⟩ := physicalPins s x y i j k ij ik jk r
      rw [xl,yl,xr,yr]
      simp only [natural_distance,Nat.cast_mul,Nat.cast_ofNat]
      change _ ≤ sameRootWeight (rd s x) (rd s y) _ _
      unfold reward rd at bound
      linarith only [bound])
  have disjoint (a) (ha : a∈F) (pos : 0<a.2) (used : a.1.uses ((ports E).edge (ordinaryPort i))=true) :
      a.1.uses ((ports E).edge 0)≠true := by
    intro arm
    have ne : ordinaryPort i ≠ 0 := by fin_cases i <;> decide
    have unequal : a.1.src≠a.1.dst := by
      intro eq
      have two := sat.2 a ha pos
      have z : dist a.1.dst a.1.dst = 0 := by exact_mod_cast NeighborBounds.zero a.1.dst
      rw [eq,z] at two
      contradiction
    rcases cut_oriented E B.one a.1 _ _ ne used arm with ⟨⟨path⟩⟩|⟨⟨path⟩⟩
    · have d := ordered a ha pos _ _ path
      exact unequal ((d.1 rfl).trans (d.2.2.2 rfl).symm)
    · have d := ordered a ha pos _ _ path
      exact unequal ((d.2.2.1 rfl).trans (d.2.1 rfl).symm)
  obtain ⟨zero,a₂,h₂,_,_,_,_,_,top,low,high⟩ :=
    T.neighbor_turns_of_disjoint F valid sat i j k ij ik jk half disjoint
  change M 0 (ordinaryPort i)=0 at zero
  change M 0 (ordinaryPort k)=1-M 0 (ordinaryPort j) at a₂
  change M (ordinaryPort i) (ordinaryPort k)=1/2-M (ordinaryPort i) (ordinaryPort j) at h₂
  change _ ≤ M 0 (ordinaryPort i)*8 + M 0 (ordinaryPort j)*(2*q) + M 0 (ordinaryPort k)*(2*p) +
    M (ordinaryPort i) (ordinaryPort j)*(-2*p) + M (ordinaryPort i) (ordinaryPort k)*(-2*q) +
      M (ordinaryPort j) (ordinaryPort k)*(8-2*p-2*q) at paid
  rw [zero,a₂,h₂,zero_mul,zero_add] at paid
  have classes (l : Fin 3) : rd s (W.root l)=1 ∨ rd s (W.root l)=2 := by
    have d := W.table.barrier_distance l (natural (W.root l)) rfl
    rw [siteDist_symm,natural_distance] at d
    have max (u v : Terminal n m) : dist u v≤2 := by cases u <;> cases v <;> simp [dist] <;> split <;> decide
    have either : dist s (W.root l)=1 ∨ dist s (W.root l)=2 := by have := max s (W.root l); omega
    rcases either with eq|eq
    · exact Or.inl (by exact_mod_cast eq)
    · exact Or.inr (by exact_mod_cast eq)
  exact paid.trans (same_root_invoice p q _ _ _ (classes j) (classes k) top low high)

/-- The fixed-partner version for a two-active source. -/
theorem SingleArm.same_root_receiver_deficit_sum (T : SingleArm E s) (W : NaturalArmWitnesses T)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (c : Terminal n m) (same : dist s c=2)
    (half : load F ((ports E).edge (ordinaryPort i))=1/2) (ends : ReceivingTurnEnds E F s c s i) :
    T.deficit F (barrierRow s (W.root j) j) + T.deficit F (barrierRow s (W.root k) k) ≤ 2 := by
  apply T.rooted_same_root_deficit_sum W F valid sat i j k ij ik jk ⟨c,same⟩ half
  intro a ha pos l r path
  have e := ends a ha pos l r path
  exact ⟨fun h => (e.sharedIn h).1,fun h => (e.sharedOut h).2,e.armIn,e.armOut⟩

end
end Karzanov.DoubleClique.Island.ExteriorPrice

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m}
  {S : SingleArm D s} {T : SingleArm E t}

/-- Along an active port of a source with two active nominations, a
single-arm receiver has a different actual terminal root. -/
theorem NaturalArmWitnesses.two_active_receiver_root_ne (W : NaturalArmWitnesses S)
    (V : NaturalArmWitnesses T) (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G)
    (i j h : Fin 3) (ij : i≠j) (ai : dist s (W.root i)=2) (aj : dist s (W.root j)=2)
    (across : D.neighbor (port i)=w) (back : E.neighbor (port h)=v) : t≠s := by
  intro equality
  subst t
  obtain ⟨k,ik,jk⟩ := (by decide +kernel : ∀ i j : Fin 3, i≠j → ∃ k, i≠k ∧ j≠k) i j ij
  have eq := S.same_side_nominees_eq (by omega) (by omega) dual j i ij.symm _ _ aj ai (W.price _) (W.price _)
  have sharp : S.price (barrierRow s (W.root i) j) = -2 := by simpa only [eq] using W.price j
  obtain ⟨F,valid,sat,_,half,ends⟩ := S.two_active_receiver T hn hm dual i j k h ij ik jk across back
    _ ai (W.price _) sharp
  obtain ⟨h₁,h₂,h₃⟩ := (by decide +kernel : ∀ h : Fin 3, h≠h+1 ∧ h≠h+2 ∧ h+1≠h+2) h
  have upper := T.same_root_receiver_deficit_sum V F valid sat h (h+1) (h+2) h₁ h₂ h₃ _ ai half ends
  have lower (l) : 2 ≤ T.deficit F (barrierRow s (V.root l) l) := by
    have d := (T.deficit_bound F (barrierRow s (V.root l) l) valid sat).1
    simpa only [V.price l,Int.cast_neg,Int.cast_ofNat,neg_neg] using d
  linarith only [lower (h+1),lower (h+2),upper]

end Karzanov.DoubleClique
