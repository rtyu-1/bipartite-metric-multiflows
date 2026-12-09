import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryGeometry
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryAccounting

/-! Interior vertices of sewn journeys are ordinary. Count both ends of
every traversal incident to a true terminal, including terminal loops. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Sewing
variable {n m : ℕ} {G : Network n m}

noncomputable def terminalMark (G : Network n m) (u : Fin G.nV) : ℕ := by
  classical exact if Ordinary G u then 0 else 1

@[simp] theorem mark_terminal (s : Terminal n m) : terminalMark G (G.terminal s) = 1 := by
  classical exact if_neg (fun h : Ordinary G (G.terminal s) => h s rfl)

theorem mark_ordinary {u : Fin G.nV} (h : Ordinary G u) : terminalMark G u = 0 := by
  classical simp [terminalMark,h]

noncomputable def terminalFee (G : Network n m) (e : Fin G.nE) : ℕ :=
  terminalMark G (G.edge e).1 + terminalMark G (G.edge e).2

theorem fee_join {e u v} (h : G.Joins e u v) :
    terminalFee G e = terminalMark G u + terminalMark G v := by
  rcases h with h|h <;> simp [terminalFee,h,Nat.add_comm]

theorem walk_terminal_fee {u v : Fin G.nV} (w : Walk G u v) (nz : w.steps ≠ []) :
    w.price (terminalFee G) = terminalMark G u + terminalMark G v +
      2 * (((w.steps.map Prod.snd).dropLast.map (terminalMark G)).sum) := by
  induction w with
  | nil => exact (nz rfl).elim
  | @cons u v t e adj tail ih =>
    cases tail with
    | nil => simp [Walk.price,Walk.steps,fee_join adj]
    | cons f h w =>
      have rest := ih (by simp [Walk.steps])
      have drop (x y : Fin G.nV) (xs : List (Fin G.nV)) :
          (x :: y :: xs).dropLast = x :: (y :: xs).dropLast := rfl
      simp only [Walk.steps,List.map_cons,drop,List.sum_cons] at rest ⊢
      change terminalFee G e + (Walk.cons f h w).price (terminalFee G) = _
      rw [fee_join adj,rest]
      omega

theorem proper_of_two_terminal_ends (z : RealSewing.Journey G) (diff : z.src ≠ z.dst)
    (bill : z.walk.price (terminalFee G) = 2) : z.Proper := by
  have nz : z.walk.steps ≠ [] := by
    intro zero
    have valid := z.walk.validSteps
    rw [zero] at valid
    exact diff (G.terminal_injective valid)
  have eq := walk_terminal_fee z.walk nz
  rw [bill,mark_terminal,mark_terminal] at eq
  have inner : (((z.walk.steps.map Prod.snd).dropLast.map (terminalMark G)).sum) = 0 := by omega
  refine ⟨diff,fun v hv t ht => ?_⟩
  have free := List.sum_eq_zero_iff.mp inner _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
  simp [ht] at free

variable {c : Fin G.nE → ℕ}
theorem CoreWalk.fee_zero {base : Fin G.nV} {u v : ↥(zeroComponent G c base)}
    (w : CoreWalk G _ u v) : w.original.price (terminalFee G) = 0 := by
  induction w with
  | nil => rfl
  | @step u v t e b h tail ih =>
    simp [original,Walk.price,fee_join h,mark_ordinary (zeroComponent_ordinary G c u.property),
      mark_ordinary (zeroComponent_ordinary G c v.property),ih]

@[simp] theorem Segment.fee_toOutside {base : Fin G.nV} (P : Segment G (zeroComponent G c base)) :
    P.toOutside.price (terminalFee G) = terminalMark G P.last.outside := by
  simp [toOutside,Walk.price,P.core.fee_zero,fee_join P.last.joins,
    mark_ordinary (zeroComponent_ordinary G c P.last.gate.property)]

end Multiflow.DoubleClique.CutParity.Recovery

namespace Multiflow.DoubleClique.RealSewing
open Sewing CutParity CutParity.Recovery
open private root_equation branch leaf extend joinWalk from Multiflow.Existence.Reassembly.DoubleCliqueRealSewing
open private bank journey from Multiflow.Model.Duality.DoubleCliqueRealOptimum
variable {n m : ℕ} {G : Network n m} {I J : Type} {A : I → Type} [∀ i, Fintype (A i)]
  (S : System G I A)

/-- Every reconstructed root-facing branch has exactly one terminal
incidence if its last fragment has one and its sleeve fragments have none. -/
def OneTerminalPerBranch : Prop := ∀ i a, match S.step i a with
  | .terminal w _ => w.price (terminalFee G) = 1
  | .sleeve _ w _ _ _ => w.price (terminalFee G) = 0

theorem toRoot_one_terminal (h : OneTerminalPerBranch S) (i : I)
    (z : ℝ × Itinerary S i) (hz : z ∈ toRoot S i) : z.2.walk.price (terminalFee G) = 1 := by
  rw [root_equation] at hz
  obtain ⟨a,_,hz⟩ := List.mem_flatMap.mp hz
  unfold branch at hz
  have count := h i a
  cases hs : S.step i a with
  | terminal p len =>
    simp [hs] at hz
    subst z
    simpa [hs,leaf] using count
  | sleeve j p same pos len =>
    have lower : S.distance j < S.distance i := by omega
    simp only [hs] at count hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    simp [extend,count,toRoot_one_terminal h j q hq]
termination_by S.distance i

variable [Fintype I] [DecidableEq I] [Fintype J] {N : ℕ} {S : System G I A} (P : Assembly S J N)

/-- The physical center has no terminal incidence. Its two matched bank
walks therefore account for both terminal visits of every assembled walk. -/
theorem Assembly.proper_of_banks (h : OneTerminalPerBranch S)
    (center : ∀ j, (P.middle j).price (terminalFee G) = 0)
    (diff : ∀ j, S.root (P.left j) ≠ S.root (P.right j)) :
    ∀ z ∈ P.journeys, z.2.Proper := by
  intro z hz
  obtain ⟨j,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  apply proper_of_two_terminal_ends _ (diff j)
  unfold bank sew at hq
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  simp [journey,joinWalk,center,toRoot_one_terminal S h _ _ hx,toRoot_one_terminal S h _ _ hy]

end Multiflow.DoubleClique.RealSewing

namespace Multiflow.DoubleClique.CutParity.Recovery
open Sewing
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {I : Type} {A : I → Type}
  [∀ i, Fintype (A i)] (base : I → Fin G.nV) (seg : (i : I) → Segment G (zeroComponent G c (base i)))
  (root : I → Terminal n m) (d : I → ℕ)

theorem physical_banks_one_terminal (link : ∀ i, A i → PortMatch base seg root d i)
    (mass : I → ℝ) (pos : ∀ i, 0 < mass i) (share : (i : I) → A i → ℝ)
    (nonneg : ∀ i a, 0 ≤ share i a) (row : ∀ i, ∑ a, share i a = mass i) :
    RealSewing.OneTerminalPerBranch (realSystemOfMatches base seg root d link mass pos share nonneg row) := by
  intro i a
  simp only [realSystemOfMatches]
  cases h : link i a with
  | terminal atRoot price =>
    simp [PortMatch.toStep,atRoot]
  | sleeve j disjoint same sameRoot height =>
    have endeq := ((seg i).last.opposite (seg j).first disjoint same).1
    simp [PortMatch.toStep,endeq,mark_ordinary (zeroComponent_ordinary G c (seg j).first.gate.property)]

end Multiflow.DoubleClique.CutParity.Recovery
