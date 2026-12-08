import Multiflow.Center.TerminalArms.DoubleCliqueArmCornerTraffic
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTaggedPartners

/-! The local turn polytope on the far side of a pure shared half unit.
Every coordinate measures paths of the very same saturated physical stock. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice
noncomputable section
open SingleArm CenterSplit PriceFour.Mixed
open private measure_port real_shape from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {t : Terminal n m}

private theorem turn_sums (x : Mask) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (form : shape x) (off : x (ordinaryPort i)=true → x 0≠true) :
    let I := ordinaryPort i
    let J := ordinaryPort j
    let K := ordinaryPort k
    single x 0 = double x 0 J + double x 0 K ∧ single x I = double x I J + double x I K ∧
    single x J = double x 0 J + double x I J + double x J K ∧
    single x K = double x 0 K + double x I K + double x J K := by
  let one (y : Mask) (l : Fin 4) : ℕ := if y l then 1 else 0
  let both (y : Mask) (l r : Fin 4) : ℕ := if y l && y r then 1 else 0
  have test : ∀ a b c : Fin 3, a≠b → a≠c → b≠c → ∀ y : Mask, shape y →
      (y (ordinaryPort a)=true → y 0≠true) →
      one y 0 = both y 0 (ordinaryPort b) + both y 0 (ordinaryPort c) ∧
      one y (ordinaryPort a) = both y (ordinaryPort a) (ordinaryPort b) + both y (ordinaryPort a) (ordinaryPort c) ∧
      one y (ordinaryPort b) = both y 0 (ordinaryPort b) + both y (ordinaryPort a) (ordinaryPort b) +
        both y (ordinaryPort b) (ordinaryPort c) ∧
      one y (ordinaryPort c) = both y 0 (ordinaryPort c) + both y (ordinaryPort a) (ordinaryPort c) +
        both y (ordinaryPort b) (ordinaryPort c) := by
    intro a b c ab ac bc
    dsimp only [one,both]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> first | contradiction | (unfold shape; decide +kernel)
  obtain ⟨p,q,r,s⟩ := test i j k ij ik jk x form off
  have hs (l) : single x l = (one x l : ℝ) := by cases h : x l <;> simp [single,one,h]
  have hd (l r) : double x l r = (both x l r : ℝ) := by
    cases h : x l <;> cases g : x r <;> simp [double,both,h,g]
  dsimp only
  simp only [hs,hd]
  exact ⟨by exact_mod_cast p,by exact_mod_cast q,by exact_mod_cast r,by exact_mod_cast s⟩

/-- A shared path rooted at s cannot also use the receiving terminal
arm at t: saturation requires distance two between its true endpoints. -/
theorem SingleArm.opposite_neighbor_avoids_arm (S : SingleArm D t) (F : Stock B.G)
    (sat : SaturatedPairing B.G B.c F) (i : Fin 3) (s : Terminal n m) (opposite : dist s t=1)
    (rooted : ∀ w∈F, 0<w.2 → w.1.uses ((ports D).edge (ordinaryPort i))=true →
      w.1.src=s ∨ w.1.dst=s) :
    ∀ w∈F, 0<w.2 → w.1.uses ((ports D).edge (ordinaryPort i))=true →
      w.1.uses ((ports D).edge 0)≠true := by
  have arm := D.joined (0,false)
  rw [S.root] at arm
  have ts : t≠s := by intro eq; subst t; cases s <;> simp [dist] at opposite
  have symm : dist t s = dist s t := by cases s <;> cases t <;> simp [dist,eq_comm]
  intro w mem pos shared used
  have two := sat.2 w mem pos
  have dest := end_of_used_arm w.1 arm used
  rcases rooted w mem pos shared with l|r
  · rw [l] at dest two
    rcases dest with wrong|right
    · exact ts wrong
    · rw [← right,opposite] at two; contradiction
  · rw [r] at dest two
    rcases dest with left|wrong
    · rw [← left,symm,opposite] at two; contradiction
    · exact ts wrong

/-- When the shared half unit is disjoint from the true terminal arm on
every positive path, the remaining five turn masses lie in the same
polytope, regardless of the root at the other end of the edge. -/
theorem SingleArm.neighbor_turns_of_disjoint (S : SingleArm D t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (half : load F ((ports D).edge (ordinaryPort i)) = 1/2)
    (off : ∀ w∈F, 0<w.2 → w.1.uses ((ports D).edge (ordinaryPort i))=true →
      w.1.uses ((ports D).edge 0)≠true) :
    let P := ports D
    let I := ordinaryPort i
    let J := ordinaryPort j
    let K := ordinaryPort k
    let a := mass F P 0 J
    let h := mass F P I J
    let z := mass F P J K
    mass F P 0 I = 0 ∧ mass F P 0 K = 1-a ∧ mass F P I K = 1/2-h ∧
    0≤a ∧ a≤1 ∧ 0≤h ∧ h≤1/2 ∧ 0≤z ∧ z≤1/4 ∧ 1/2+z≤a+h ∧ a+h≤1-z := by
  let P := ports D
  let I := ordinaryPort i
  let J := ordinaryPort j
  let K := ordinaryPort k
  have arm := D.joined (0,false)
  rw [S.root] at arm
  have nonneg (l r : Fin 4) : 0≤mass F P l r := by
    have h := bill_mono_on F valid.1 (fun _ => 0) (fun p => double (mark P p) l r)
      (fun w _ _ => by dsimp only [double]; split <;> norm_num)
    simpa [bill,mass] using h
  have zero : mass F P 0 I=0 := by
    refine le_antisymm (le_of_not_gt ?_) (nonneg _ _)
    intro h
    obtain ⟨w,mem,pos,ha,hs⟩ := positive_turn F P 0 I valid.1 h
    exact off w mem pos hs ha
  have full : load F (P.edge 0)=1 := by
    have inc : (B.G.edge (P.edge 0)).1 = B.G.terminal t ∨ (B.G.edge (P.edge 0)).2 = B.G.terminal t := by
      rcases arm with e|e <;> simp [P,ports,slot,e]
    exact (incident_full_of_terminalLoad valid t (sat.1 t) _ inc).trans (by rw [B.one]; norm_num)
  have cap (l : Fin 4) : load F (P.edge l) ≤ 1 := by simpa [B.one] using valid.2 (P.edge l)
  let one (l) (p : Route B.G) := single (mark P p) l
  let both (l r) (p : Route B.G) := double (mark P p) l r
  have eqBill (f g : Route B.G → ℝ) (eq : ∀ w∈F, 0<w.2 → f w.1=g w.1) :
      bill F f=bill F g :=
    (bill_mono_on F valid.1 f g fun w mem pos => (eq w mem pos).le).antisymm
      (bill_mono_on F valid.1 g f fun w mem pos => (eq w mem pos).ge)
  have rows (w) (mem : w∈F) (pos : 0<w.2) := turn_sums (mark P w.1) i j k ij ik jk
    (real_shape D B.one w.1) (off w mem pos)
  have aa := eqBill (one 0) (fun p => both 0 J p+both 0 K p) fun w mem pos => (rows w mem pos).1
  have hh := eqBill (one I) (fun p => both I J p+both I K p) fun w mem pos => (rows w mem pos).2.1
  have jj := eqBill (one J) (fun p => both 0 J p+both I J p+both J K p) fun w mem pos => (rows w mem pos).2.2.1
  have kk := eqBill (one K) (fun p => both 0 K p+both I K p+both J K p) fun w mem pos => (rows w mem pos).2.2.2
  have collect (l) : bill F (one l) = load F (P.edge l) := measure_port ..
  have turn (l r) : bill F (both l r) = mass F P l r := rfl
  change load F (P.edge I) = _ at half
  simp only [bill_add,collect,turn,full,half] at aa hh jj kk
  refine ⟨zero,?_,?_,nonneg _ _,?_,nonneg _ _,?_,nonneg _ _,?_,?_,?_⟩
  · linarith only [aa]
  · linarith only [hh]
  · linarith only [aa,nonneg 0 K]
  · linarith only [hh,nonneg I K]
  · linarith only [aa,hh,jj,kk,cap J,cap K]
  · linarith only [aa,hh,kk,cap K]
  · linarith only [jj,cap J]

/-- At a single-arm receiver of opposite color the shared half unit cannot
turn to its terminal arm. With the shared port numbered i and the free
ports j,k, the five remaining masses have the form (a,1-a,h,1/2-h,z). -/
theorem SingleArm.opposite_neighbor_turns (S : SingleArm D t) (F : Stock B.G)
    (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (s : Terminal n m) (opposite : dist s t=1)
    (half : load F ((ports D).edge (ordinaryPort i)) = 1/2)
    (rooted : ∀ w∈F, 0<w.2 → w.1.uses ((ports D).edge (ordinaryPort i))=true →
      w.1.src=s ∨ w.1.dst=s) :
    let P := ports D
    let I := ordinaryPort i
    let J := ordinaryPort j
    let K := ordinaryPort k
    let a := mass F P 0 J
    let h := mass F P I J
    let z := mass F P J K
    (∀ w∈F, 0<w.2 → w.1.uses (P.edge I)=true → w.1.uses (P.edge 0)≠true) ∧
    mass F P 0 I = 0 ∧ mass F P 0 K = 1-a ∧ mass F P I K = 1/2-h ∧
    0≤a ∧ a≤1 ∧ 0≤h ∧ h≤1/2 ∧ 0≤z ∧ z≤1/4 ∧ 1/2+z≤a+h ∧ a+h≤1-z := by
  have off := S.opposite_neighbor_avoids_arm F sat i s opposite rooted
  exact ⟨off,S.neighbor_turns_of_disjoint F valid sat i j k ij ik jk half off⟩

end
end Karzanov.DoubleClique.Island.ExteriorPrice
