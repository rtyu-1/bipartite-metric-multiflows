import Multiflow.Center.NeighborLabels.DoubleCliqueGoodStarAtlas
import Multiflow.Center.TerminalArms.DoubleCliqueDoubleArmNeighbors

/-! If no true terminal arm has exactly two active nominations, every
ordinary vertex has a single terminal arm of profile AAA or ABB. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ}

/-- Exclude the AAB profile on every physical single-arm star of the given graph. -/
def NoAAB (B : CenterCase n m centerOrigin) : Prop :=
  ∀ (v : Fin B.G.nV) (D : FourFork B.G B.c v) (s : Terminal n m) (S : SingleArm D s)
    (W : NaturalArmWitnesses S), (Finset.univ.filter (fun i => dist s (W.root i)=2)).card ≠ 2

variable {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v}
  {s : Terminal n m} {S : SingleArm D s}

theorem NaturalArmWitnesses.active_count_two_iff (W : NaturalArmWitnesses S) :
    (Finset.univ.filter (fun i => dist s (W.root i)=2)).card = 2 ↔
    ∃ h : Fin 3, dist s (W.root h)=1 ∧ ∀ i, i≠h → dist s (W.root i)=2 := by
  let b (i : Fin 3) := decide (dist s (W.root i)=2)
  have tab : ∀ b : Fin 3 → Bool, (Finset.univ.filter (fun i => b i=true)).card=2 ↔
      ∃ h : Fin 3, b h=false ∧ ∀ i, i≠h → b i=true := by decide +kernel
  have off (h : Fin 3) : b h=false ↔ dist s (W.root h)=1 := by
    rcases W.root_distance_cases h with l|r <;> simp_all [b]
  simpa only [off,b,decide_eq_true_eq] using tab b

private theorem count_good (W : NaturalArmWitnesses S) (no : NoAAB B) :
    (Finset.univ.filter (fun i => dist s (W.root i)=2)).card ∈ ({1,3}:Finset ℕ) := by
  let ports := Finset.univ.filter (fun i => dist s (W.root i)=2)
  have two : ports.card ≠ 2 := no v D s S W
  have on : ∃ i, dist s (W.root i)=2 := by
    cases W.pattern with
    | aaa c hc names => exact ⟨0,(congrArg (dist s) (names 0)).trans hc⟩
    | aab c b k hc _ _ names =>
      have ne : k+1≠k := (by decide +kernel : ∀ k : Fin 3, k+1≠k) k
      exact ⟨k+1,(congrArg (dist s) (names (k+1) ne)).trans hc⟩
    | abb c b d i hc _ _ _ name _ _ => exact ⟨i,(congrArg (dist s) name).trans hc⟩
  obtain ⟨i,hi⟩ := on
  have pos : 0<ports.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have lim : ports.card≤3 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by decide)
  change ports.card ∈ ({1,3}:Finset ℕ)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem good_at_neighbor (D : FourFork B.G B.c v) (t : Terminal n m)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G) (no : NoAAB B)
    (i : FourPorts) (ord : CutParity.Ordinary B.G (D.neighbor i)) :
    Nonempty (GoodStar B (D.neighbor i)) := by
  obtain ⟨E,back,_,single|⟨x,y,hx,hy,_,last⟩⟩ := D.receiver_cases_at t (by omega) (by omega) dual i ord
  · obtain ⟨s,S⟩ := single
    obtain ⟨W⟩ := naturalArmWitnesses_nonempty S hn hm dual
    exact ⟨⟨E,s,S,W,count_good W no⟩⟩
  · have sides (b : Bool) : CutParity.Ordinary B.G (E.neighbor (1,b)) := by
      cases b
      · rw [back]; exact D.ordinary
      · exact last
    obtain ⟨H,s,S,_,_,profile⟩ := B.double_arm_neighbor_aab E hn hm dual x y hx hy sides false
    obtain ⟨W⟩ := naturalArmWitnesses_nonempty S hn hm dual
    obtain ⟨inactive,c,active,names⟩ := profile W
    exact (no _ H s S W (W.active_count_two_iff.mpr
      ⟨1,inactive,fun j hj => (congrArg (dist s) (names j hj)).trans active⟩)).elim

/-- A double-arm star would have a neighboring single-arm AAB witness.
Ruling it out leaves a good star at every ordinary vertex of this graph. -/
theorem Island.CenterCase.goodStarAtlas_of_noAAB (B : CenterCase n m centerOrigin)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ G : Network n m, PinnedDuality G) (no : NoAAB B) :
    Nonempty (GoodStarAtlas B) := by
  classical
  have each (u : OrdinaryVertex B) : Nonempty (GoodStar B u.val) := by
    let t : Terminal n m := .inl ⟨0,by omega⟩
    obtain ⟨D⟩ := B.at_vertex dual t u.val u.property
    obtain ⟨i,ord⟩ := B.ordinary_neighbor D dual
    obtain ⟨E,back,_,_⟩ := D.receiver_cases_at t (by omega) (by omega) dual i ord
    have hit := good_at_neighbor E t hn hm dual no (1,false) (by rw [back]; exact u.property)
    simpa only [back] using hit
  exact ⟨fun u => Classical.choice (each u)⟩

end Karzanov.DoubleClique
