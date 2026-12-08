import Multiflow.Existence.Bridges.DoubleCliqueBridgeTagGrid
import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreData

/-! A route cannot change bridge shores through a terminal in its
interior. The physical shore is consequently constant on all its
old and tagged records. -/
namespace Multiflow.DoubleClique.Island.BridgeSew
noncomputable section
open scoped Classical
variable {n m : ℕ} {G H : Network n m}

private theorem uniform (bank : Fin H.nE → Bool) (side : Fin H.nV → Bool)
    (xs : List (Fin H.nE × Fin H.nV)) {u v} (walk : H.WalksTo u xs v)
    (inside : ∀ x ∈ (xs.map Prod.snd).dropLast, CutParity.Ordinary H x)
    (atEdge : ∀ j ∈ xs.map Prod.fst, ∀ x, CutParity.Ordinary H x →
       ((H.edge j).1=x ∨ (H.edge j).2=x) → bank j = side x) :
    ∀ j ∈ xs.map Prod.fst, bank j = (xs.map (fun z => bank z.1)).headD false := by
  induction xs generalizing u with
  | nil => simp
  | cons z rest ih =>
    cases rest with
    | nil => simp
    | cons y tail =>
      have ord : CutParity.Ordinary H z.2 := inside _ (by simp)
      have first := atEdge z.1 List.mem_cons_self z.2 ord
      have second := atEdge y.1 (List.mem_cons_of_mem _ List.mem_cons_self) z.2 ord
      have l : bank z.1 = side z.2 := first (by rcases walk.1 with h|h <;> simp [h])
      have r : bank y.1 = side z.2 := second (by rcases walk.2.1 with h|h <;> simp [h])
      have sub := ih walk.2 (fun x hx => inside x (by simp only [List.map_cons,List.dropLast_cons₂,List.mem_cons]; exact Or.inr hx))
        (fun j hj => atEdge j (List.mem_cons_of_mem _ hj))
      intro j hj
      rcases List.mem_cons.mp hj with hit|hit
      · exact hit ▸ rfl
      · exact (sub j hit).trans (r.trans l.symm)

def edgeBank (G : Network n m) (e : Fin G.nE) (side : Fin G.nV → Bool) :
    Fin (G.nE+4) → Bool := Fin.addCases
      (fun j => if CutParity.Ordinary G (G.edge j).1 then side (G.edge j).1 else side (G.edge j).2)
      (fun j => side (gateVertex e (decide (2 ≤ j.val))))

def routeBank (e : Fin G.nE) (side : Fin G.nV → Bool) {red : Bool → Fin n} {blue : Bool → Fin m}
    (p : Route (tagNetwork e red blue)) : Bool := (p.steps.map fun z => edgeBank G e side z.1).headD false

private theorem oldBank_at (e j : Fin G.nE) (side : Fin G.nV → Bool)
    (closed : ∀ f, f≠e → IsOrdinaryEdge G f → side (G.edge f).1=side (G.edge f).2)
    (other : j≠e) (x : Fin G.nV) (ord : CutParity.Ordinary G x)
    (inc : (G.edge j).1=x ∨ (G.edge j).2=x) : edgeBank G e side (j.castAdd 4) = side x := by
  simp only [edgeBank,Fin.addCases_left]
  rcases inc with h|h <;> subst x
  · simp [ord]
  · by_cases l : CutParity.Ordinary G (G.edge j).1
    · simpa [l] using closed j other ⟨l,ord⟩
    · simp [l]

theorem routeBank_all (e : Fin G.nE) (side : Fin G.nV → Bool) {red : Bool → Fin n} {blue : Bool → Fin m}
    (closed : ∀ f, f≠e → IsOrdinaryEdge G f → side (G.edge f).1=side (G.edge f).2)
    (p : Route (tagNetwork e red blue)) (avoids : p.uses (e.castAdd 4) ≠ true)
    {j : Fin (G.nE+4)} (uses : p.uses j = true) : edgeBank G e side j = routeBank e side p := by
  apply uniform (H := tagNetwork e red blue) (edgeBank G e side) side p.steps p.walksTo p.interior _ j
    (List.contains_iff_mem.mp uses)
  intro f hf x ox inc
  revert hf inc
  refine Fin.addCases (fun j => ?_) (fun i => ?_) f
  · intro hj inc
    have ne : j≠e := fun h => avoids (List.contains_iff_mem.mpr (h ▸ hj))
    exact oldBank_at e j side closed ne x ox (by simpa only [tagNetwork,Fin.addCases_left] using inc)
  · intro _ inc
    simp only [tagNetwork,Fin.addCases_right] at inc
    fin_cases i <;> simp only [tagPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
      Matrix.head_cons,Prod.fst,Prod.snd] at inc
    all_goals rcases inc with h | h
    all_goals first | exact (ox _ h.symm).elim | subst x; simp only [edgeBank,Fin.addCases_right]; rfl

theorem shore_capacity_of_use (B : UniqueCenterFailure n m) (e : Fin B.G.nE) (side : Fin B.G.nV → Bool)
    {red : Bool → Fin n} {blue : Bool → Fin m}
    (closed : ∀ f, f≠e → IsOrdinaryEdge B.G f → side (B.G.edge f).1=side (B.G.edge f).2)
    (p : Route (tagNetwork e red blue)) (avoids : p.uses (e.castAdd 4) ≠ true)
    (j : Fin B.G.nE) (uses : p.uses (j.castAdd 4) = true) :
    shoreCapacity B.G B.c e side (routeBank e side p) j = B.c j := by
  have ne : j ≠ e := fun h => avoids (h ▸ uses)
  have existsOrd : ∃ x, CutParity.Ordinary B.G x ∧ ((B.G.edge j).1=x ∨ (B.G.edge j).2=x) := by
    by_cases l : CutParity.Ordinary B.G (B.G.edge j).1
    · exact ⟨_,l,Or.inl rfl⟩
    by_cases r : CutParity.Ordinary B.G (B.G.edge j).2
    · exact ⟨_,r,Or.inr rfl⟩
    change ¬∀ t, (B.G.edge j).1 ≠ B.G.terminal t at l
    change ¬∀ t, (B.G.edge j).2 ≠ B.G.terminal t at r
    push_neg at l r
    obtain ⟨s,hs⟩ := l
    obtain ⟨t,ht⟩ := r
    have zero := B.noDirect j s t (Or.inl (Prod.ext hs ht))
    rw [B.one] at zero
    contradiction
  obtain ⟨x,ox,inc⟩ := existsOrd
  have same := (oldBank_at e j side closed ne x ox inc).symm.trans (routeBank_all e side closed p avoids uses)
  exact if_pos ⟨ne,x,ox,same,inc⟩

theorem routeBank_tag (e : Fin G.nE) (side : Fin G.nV → Bool) {red : Bool → Fin n} {blue : Bool → Fin m}
    (closed : ∀ f, f≠e → IsOrdinaryEdge G f → side (G.edge f).1=side (G.edge f).2)
    (p : Route (tagNetwork e red blue)) (avoids : p.uses (e.castAdd 4) ≠ true)
    (a c : Bool) (uses : p.uses ((tagIndex a c).natAdd G.nE) = true) :
    routeBank e side p = side (gateVertex e a) := by
  have h := (routeBank_all e side closed p avoids uses).symm
  cases a <;> cases c <;> simpa [edgeBank,tagIndex,gateVertex] using h

end
end Multiflow.DoubleClique.Island.BridgeSew
