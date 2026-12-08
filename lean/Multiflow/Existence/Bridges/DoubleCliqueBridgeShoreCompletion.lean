import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreExtract
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRouteBanks
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBankCounts

/-! Extract the two terminal-to-gate half-copies on a prescribed shore
from the actual optimal tagged stock of a smaller Eulerian instance. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open BridgeSew
variable {n m : ℕ}

theorem UniqueCenterFailure.bridge_shore_data (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (e : Fin B.G.nE)
    (oe : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1=side (B.G.edge j).2) (red : Bool → Fin n) (blue : Bool → Fin m)
    (r : Bool) (free : ∀ b, ¬ GateTight B e (gateVertex e b) (natural (tagRoot red blue b (!r))))
    (g : Bool) : Nonempty (ShoreData B.G (shoreCapacity B.G B.c e side (side (gateVertex e g)))
      (gateVertex e g) (tagRoot red blue g (!r))) := by
  classical
  obtain ⟨P,far,cap,full,size⟩ := B.bridge_tag_copies dual e oe side across closed red blue r free
  let H := tagNetwork e red blue
  let bank : Route H → Bool := routeBank e side
  let s := side (gateVertex e g)
  let Q := P.filter fun p => bank p == s
  have pos (p : Route H) (hp : p∈P) (j : Fin H.nE) (use : p.uses j=true) : 0 < cornerCapacity B.c e r j := by
    have ne : 0 < (P.filter (fun q => q.uses j)).length := List.length_pos_iff_exists_mem.mpr ⟨p,List.mem_filter.mpr ⟨hp,use⟩⟩
    have bound := cap j
    omega
  have avoids (p : Route H) (hp : p∈P) : p.uses (e.castAdd 4) ≠ true := by
    intro used
    have h := pos p hp _ used
    simp [cornerCapacity] at h
  have old (p : Route H) (hp : p∈P) (j) (use : p.uses (j.castAdd 4)=true) :
      0 < shoreCapacity B.G B.c e side (bank p) j := by
    rw [shore_capacity_of_use B e side closed p (avoids p hp) j use,B.one]
    decide
  have tag (p : Route H) (hp : p∈P) (a) (use : p.uses ((tagIndex a (!r)).natAdd B.G.nE)=true) :
      bank p = side (gateVertex e a) := routeBank_tag e side closed p (avoids p hp) a (!r) use
  have cnt := B.bridge_tag_bank_count e oe side across closed red blue r P bank far cap size old tag s
  apply of_bank_copies e red blue g (!r) _ Q (fun p hp => far _ (List.mem_filter.mp hp).1) _ _ _ cnt
  · intro p hp i used
    have pp := List.mem_filter.mp hp
    have which : bank p=s := by simpa using pp.2
    have lim := pos _ pp.1 _ used
    have active : ∃ a, i = tagIndex a (!r) := by
      cases r <;> fin_cases i <;>
        first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | simp [cornerCapacity] at lim
    obtain ⟨a,rfl⟩ := active
    have eq := (tag _ pp.1 a used).symm.trans which
    have ag : a=g := by
      cases a <;> cases g
      · rfl
      · exact (across eq).elim
      · exact (across eq.symm).elim
      · rfl
    rw [ag]
  · let j := (tagIndex g (!r)).natAdd B.G.nE
    have inc : (H.edge j).2 = H.terminal (tagRoot red blue g (!r)) := by
      simp only [H,tagNetwork,j,Fin.addCases_right,cornerTag_pair]
    have all := full j _ (Or.inr inc)
    have fee : cornerCapacity B.c e r j=1 := by cases r <;> cases g <;> simp [j,tagIndex,cornerCapacity]
    rw [fee] at all
    change (Q.filter fun p => p.uses j).length=2
    have eq : (Q.filter fun p => p.uses j) = P.filter fun p => p.uses j := by
      simp only [Q,List.filter_filter]
      apply List.filter_congr
      intro p hp
      cases h : p.uses j
      · rfl
      · simp [tag p hp g h,s]
    simpa [eq] using all
  · intro j
    by_cases holds : ∃ p∈Q, p.uses (j.castAdd 4)=true
    · obtain ⟨p,hp,use⟩ := holds
      have pp := List.mem_filter.mp hp
      have which : bank p=s := by simpa using pp.2
      have eq := shore_capacity_of_use B e side closed p (avoids p pp.1) j use
      change shoreCapacity B.G B.c e side (bank p) j = _ at eq
      rw [which] at eq
      have sub := (List.filter_sublist (p := fun p => bank p == s) (l := P)).filter (fun p => p.uses (j.castAdd 4))
      have h := sub.length_le.trans (cap (j.castAdd 4))
      change (Q.filter (fun p => p.uses (j.castAdd 4))).length ≤ 2*cornerCapacity B.c e r (j.castAdd 4) at h
      simp only [cornerCapacity,Fin.addCases_left] at h
      rw [eq]
      exact h.trans (Nat.mul_le_mul_left 2 (by split <;> simp))
    · have zero : (Q.filter fun p => p.uses (j.castAdd 4))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp use
        exact holds ⟨p,hp,use⟩
      rw [zero]
      exact Nat.zero_le _

end
end Multiflow.DoubleClique.Island
