import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenEdgeArchive
import Multiflow.Algorithm.FlowAssembly.DoubleCliquePairColorPersistence
import Multiflow.Center.TerminalArms.DoubleCliqueTwoArmSmooth

/-! Pair suppression and loop stripping retain all old archive IDs. New
chords remain unclassified and a removed old edge no longer needs a traffic
certificate. -/
namespace Multiflow.DoubleClique.Island.FrozenEdgeArchive.Archive
open FrozenColorCache PairRowsRead EdgePriceQuery
variable {n m r : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

def pair (a : Archive G c) {v} (P : ForkRows r G c v)
    (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H,ExactValue H (W H))
    (dual : ∀ H : Network n m,PinnedDuality H) (same : W (graph P) (cap P)=W G c)
    (unit : ∀e,c e≤1) : Archive (graph P) (cap P) where
  ids := a.ids
  inside i h := Nat.lt_of_lt_of_le (a.inside i h) (Nat.le_add_right G.nE r)
  sound j mem live := by
    let old : Fin G.nE := ⟨j.val,a.inside j.val mem⟩
    have eq : j=old.castAdd r := Fin.ext rfl
    rw [eq] at live ⊢
    simp only [cap,Fin.addCases_left] at live
    split at live
    · next keep => exact after_pair P W exactW dual same old keep (unit old) (a.sound old mem live)
    · omega

@[simp] theorem pair_ids (a : Archive G c) {v} (P : ForkRows r G c v)
    (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (exactW : ∀ H,ExactValue H (W H))
    (dual : ∀ H : Network n m,PinnedDuality H) (same : W (graph P) (cap P)=W G c)
    (unit : ∀e,c e≤1) : (a.pair P W exactW dual same unit).ids=a.ids := rfl

def strip (a : Archive G c) (hn : 0<n) (hm : 0<m) : Archive G (TwoArmSmooth.strip G c) where
  ids := a.ids
  inside := a.inside
  sound j mem live k hk F best grid b := a.sound j mem (live.trans_le (TwoArmSmooth.strip_le j)) k hk F
    (TwoArmSmooth.strip_optimal hn hm best) grid b

@[simp] theorem strip_ids (a : Archive G c) (hn : 0<n) (hm : 0<m) : (a.strip hn hm).ids=a.ids := rfl

end Multiflow.DoubleClique.Island.FrozenEdgeArchive.Archive
