import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagForkCache

/-! Recover a remote fork from the tagged graph in the original arm order.
The four fresh edge IDs meet only the gates or physical terminals. -/
namespace Multiflow.DoubleClique.Island.PureTagForkCache

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV}
variable (e : Fin G.nE) (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool)
    (far : v≠(G.edge e).1 ∧ v≠(G.edge e).2)
    (Q' : FourFork (tagNetwork e red blue) (cornerCapacity c e r) v)

include far Q' in
private theorem old_index (j : Fin (G.nE+4))
    (inc : ((tagNetwork e red blue).edge j).1 = v ∨ ((tagNetwork e red blue).edge j).2 = v) : j.val < G.nE := by
  revert inc
  refine Fin.addCases (fun a => ?_) (fun t => ?_) j
  · intro _; exact a.isLt
  · have roots (s) : G.terminal s≠v := (Q'.ordinary s).symm
    fin_cases t <;> simp [tagNetwork,tagPair,far.1.symm,far.2.symm,roots]

private def oldArm (i : Fin 2 × Bool) : Fin G.nE :=
  ⟨(Q'.arm i).val,old_index e red blue r far Q' _ (by
    rcases Q'.joined i with h|h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.snd h))⟩

private theorem oldArm_id (i : Fin 2 × Bool) : (oldArm e red blue r far Q' i).castAdd 4 = Q'.arm i := Fin.ext rfl

/-- All retained edge indices are recovered by the same physical ID. -/
def pullFork : FourFork G c v where
  ordinary := Q'.ordinary
  arm := ⟨oldArm e red blue r far Q',fun i j h => Q'.arm.injective (by
    rw [←oldArm_id e red blue r far Q' i,←oldArm_id e red blue r far Q' j,h])⟩
  neighbor := Q'.neighbor
  live i := by
    have h := Q'.live i
    rw [←oldArm_id e red blue r far Q' i] at h
    simp only [cornerCapacity,Fin.addCases_left] at h
    split at h
    · contradiction
    · exact h
  away := Q'.away
  joined i := by
    have h := Q'.joined i
    rw [←oldArm_id e red blue r far Q' i] at h
    simpa only [Network.Joins,tagNetwork,Fin.addCases_left] using h
  cover j pos inc := by
    have ne : j≠e := by rintro rfl; exact inc.elim far.1.symm far.2.symm
    have live : 0<cornerCapacity c e r (j.castAdd 4) := by simp [cornerCapacity,ne,pos]
    obtain ⟨i,hi⟩ := Q'.cover (j.castAdd 4) live (by simpa [tagNetwork] using inc)
    exact ⟨i,Fin.castAdd_inj.mp ((oldArm_id e red blue r far Q' i).trans hi)⟩

private theorem same_fork {H : Network n m} {d : Fin H.nE→ℕ} {u : Fin H.nV}
    (P R : FourFork H d u) (arms : ∀i,P.arm i=R.arm i) (neighbors : P.neighbor=R.neighbor) : P=R := by
  have eq : P.arm=R.arm := Function.Embedding.ext arms
  cases P; cases R; simp_all

theorem carry_pullFork : carry (pullFork e red blue r far Q') e red blue r far=Q' :=
  same_fork _ _ (oldArm_id e red blue r far Q') rfl

theorem remote_pull : ∃ Q : FourFork G c v, carry Q e red blue r far=Q' :=
  ⟨pullFork e red blue r far Q',carry_pullFork e red blue r far Q'⟩

end Multiflow.DoubleClique.Island.PureTagForkCache
