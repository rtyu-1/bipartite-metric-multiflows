import Multiflow.Model.Networks.Enlarged
import Multiflow.Existence.Splitting.UnitSplit
import Mathlib.Data.Prod.Lex

/-! The common well-founded order for the enlarged, saturated, bounded-degree
class. The no-admissible-split lemma applies to the original integer split
and lifts actual path stocks. -/
namespace Multiflow.Minimum
open UnitSplit

def ordinary (G : Instance) (v : Fin G.nV) : Bool :=
  !(List.finRange 3).any fun i => G.terminal false i == v || G.terminal true i == v

def Normalized (G : Instance) : Prop :=
  (∀ b i, G.supplyDegree (G.terminal b i) = G.demandDegree (G.terminal b i) / 2) ∧
  ∀ v, ordinary G v = true → G.supplyDegree v ≤ 4

def Bad (G : Instance) : Prop :=
  Normalized G ∧ Enlarged.IntegralDegrees G ∧ Enlarged.JointEuler G ∧
    Enlarged.FractionallyFeasible G ∧ ¬Enlarged.HalfIntegrallyFeasible G

/-- Ordinary-to-ordinary capacity, then total capacity, then ordinary vertices. -/
abbrev Key := ℕ ×ₗ (ℕ ×ₗ ℕ)

def key (G : Instance) : Key :=
  toLex (ordinaryCapacity G (ordinary G), toLex (physicalCapacity G,
    ((List.finRange G.nV).filter (ordinary G)).length))

def Minimal (G : Instance) : Prop := Bad G ∧ ∀ H : Instance, key H < key G → ¬Bad H

theorem exists_minimal (h : ∃ G : Instance, Bad G) : ∃ G : Instance, Minimal G := by
  let S : Set Key := { k | ∃ G : Instance, Bad G ∧ key G = k }
  have nonempty : S.Nonempty := by
    obtain ⟨G,hG⟩ := h
    exact ⟨key G,G,hG,rfl⟩
  obtain ⟨k, ⟨G,hG,hk⟩, hmin⟩ := wellFounded_lt.has_min S nonempty
  exact ⟨G,hG,fun H lt hH => hmin (key H) ⟨H,hH,rfl⟩ (hk ▸ lt)⟩

private theorem not_terminal (G : Instance) {v : Fin G.nV} (hv : ordinary G v = true)
    (b : Bool) (i : Fin 3) : v ≠ G.terminal b i := by
  intro h
  have h' : (List.finRange 3).any (fun j => G.terminal false j == v || G.terminal true j == v) :=
    List.any_eq_true.mpr ⟨i, List.mem_finRange _, by cases b <;> simp [h]⟩
  simp [ordinary, h'] at hv

/-- A fractional complete unit split at an ordinary center contradicts
minimality in the very same enlarged class, even for half-odd quotas. -/
theorem no_feasible_split (G : Instance) (v : Fin G.nV) (port : Fin 4 → Fin G.nV)
    (hv : ordinary G v = true) (min : Minimal (original G v port)) :
    ¬Enlarged.FractionallyFeasible (splitGraph G port) := by
  intro feasible
  let O := original G v port
  let H := splitGraph G port
  obtain ⟨⟨⟨sat,deg⟩, di, euler, _, no⟩, smaller⟩ := min
  have originalDeg (x : Fin G.nV) : O.supplyDegree x = H.supplyDegree x +
      (if v = x then 4 else 0) := original_degree G v port x
  have nd : Normalized H := by
    constructor
    · intro b i
      have hd := originalDeg (G.terminal b i)
      rw [if_neg (not_terminal G hv b i), Nat.add_zero] at hd
      exact hd.symm.trans (sat b i)
    · intro x ho
      have hd := originalDeg x
      exact (Nat.le.intro rfl : H.supplyDegree x ≤ H.supplyDegree x + _).trans
        (hd ▸ deg x ho)
  have je : Enlarged.JointEuler H := by
    intro x
    have he := euler x
    change (O.supplyDegree x + G.demandDegree x / 2) % 2 = 0 at he
    change (H.supplyDegree x + G.demandDegree x / 2) % 2 = 0
    rw [originalDeg] at he
    split at he <;> omega
  have nh : ¬Enlarged.HalfIntegrallyFeasible H := by
    rintro ⟨F,hq,hc⟩
    let X := fourPortExpansion G v port
    obtain ⟨L, hl, hb⟩ := X.lift_stock F
    exact no ⟨L, fun k => (hl k).trans (hq k), fun e =>
      (hb e).trans ((hc _).trans (Nat.mul_le_mul_left 2 (X.capacity e)))⟩
  have lower : key H < key O := by
    rcases decreases_induction_key G v port (ordinary G) hv with fst | ⟨eq,snd⟩
    · exact Prod.Lex.left _ _ fst
    · change toLex (ordinaryCapacity H (ordinary G), _) < toLex (ordinaryCapacity O (ordinary G), _)
      rw [show ordinaryCapacity H (ordinary G) = ordinaryCapacity O (ordinary G) from eq]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ snd)
  exact smaller H lower ⟨nd, di, je, feasible, nh⟩
end Multiflow.Minimum
