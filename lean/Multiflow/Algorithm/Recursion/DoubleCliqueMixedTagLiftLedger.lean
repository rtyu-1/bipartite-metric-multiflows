import Multiflow.Algorithm.Recursion.DoubleCliqueMixedTagLedger
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedTagLiftCharges

/-! Combine all rejoined packets into a physical flow, accounting for the
objective, capacities and both colors of the restored edge simultaneously. -/
namespace Multiflow.DoubleClique.Island.MixedTagLedger

open CornerPackets WeightedPackets
variable {n m : ℕ} {G H : Network n m}

private noncomputable def before (e : Fin G.nE) (old : Fin G.nE → Fin H.nE) : Test G → Route H → ℝ
  | .edge j, p => hit p (old j)
  | .color _, p => hit p (old e)
  | .reward, p => -(score p : ℝ)

private noncomputable def allowance (e : Fin G.nE) (col : Bool) : Test G → ℝ
  | .edge j => if j=e then 1 else 0
  | .color b => if col=b then 1 else 0
  | .reward => 2

/-- One weighted reconciliation controls the old-edge capacities, the two color
loads of the restored edge and the total reward. -/
theorem recover (c : Fin G.nE → ℕ) (e : Fin G.nE) (unit : c e=1)
    (old : Fin G.nE → Fin H.nE) (tag : Bool → Bool → Fin H.nE) (share : Bool → ℝ)
    (total : share false + share true = 1) (S : Stock H) (k : ℕ)
    (nn : ∀ z∈S, 0≤z.2) (grid : OnGrid k S) (sat : ∀ g b, load S (tag g b)=share b)
    (oldcap : ∀ j, load S (old j) ≤ if j=e then 0 else (c j : ℝ))
    (exclusive : ∀ p, supported S p → ∀ g a h b,
      p.uses (tag g a)=true → p.uses (tag h b)=true → (g,a)=(h,b))
    (plain : ∀ p, supported S p → (∀ g b, p.uses (tag g b)=false) →
      ∃ q : Route G, q.src=p.src ∧ q.dst=p.dst ∧ ∀ j,q.uses j=p.uses (old j))
    (pair : ∀ col (p : Bool → Route H), (∀ g, supported S (p g)) →
      (∀ g, (p g).uses (tag g col)=true) →
      ∃ R : List (Route G), (∀ j, bill R j ≤ hit (p false) (old j) + hit (p true) (old j) +
        (if j=e then 1 else 0)) ∧ score (p false) + score (p true) ≤ (R.map score).sum + 2 ∧
        ∀ q ∈ R, terminalBlue q.src=col) :
    ∃ F : Stock G, Feasible G c F ∧ OnGrid k F ∧ value S ≤ value F+2 ∧
      ∀ b, tagColorLoad F e (fun p => terminalBlue p.src) b ≤ share b := by
  have singles (p : Route H) (sp : supported S p) (no : ∀ g b, p.uses (tag g b)=false) :
      ∃ R : List (Route G), ∀ t, (R.map (cost e t)).sum ≤ before e old t p := by
    obtain ⟨q,src,dst,uses⟩ := plain p sp no
    refine ⟨[q],?_⟩
    intro t
    cases t with
    | edge j => simp [cost,before,hit,uses]
    | color b =>
      by_cases same : terminalBlue q.src=b <;> cases h : p.uses (old e) <;> simp [cost,before,same,hit,uses,h]
    | reward => simp [cost,before,score,src,dst]
  have pairs (col : Bool) (p : Bool → Route H) (sp : ∀ g, supported S (p g))
      (used : ∀ g, (p g).uses (tag g col)=true) :
      ∃ R : List (Route G), ∀ t, (R.map (cost e t)).sum ≤
        before e old t (p false)+before e old t (p true)+allowance e col t := by
    obtain ⟨R,edges,reward,colors⟩ := pair col p sp used
    refine ⟨R,?_⟩
    intro t
    cases t with
    | edge j =>
      rw [packet_edge]
      dsimp only [before,allowance]
      by_cases eq : j=e <;> simpa [eq] using (show (bill R j : ℝ) ≤
        (hit (p false) (old j) : ℝ) + hit (p true) (old j) + ((if j=e then 1 else 0 : ℕ) : ℝ) by
        exact_mod_cast edges j)
    | color b =>
      rw [packet_color _ _ _ _ colors]
      dsimp only [before,allowance]
      by_cases same : col=b
      · simp only [same,if_true]
        exact_mod_cast (by simpa using edges e)
      · simp only [if_neg same, add_zero]
        positivity
    | reward =>
      rw [packet_reward]
      dsimp only [before,allowance]
      have h : (score (p false):ℝ)+score (p true) ≤ ((R.map score).sum:ℝ)+2 := by exact_mod_cast reward
      linarith
  obtain ⟨F,nonneg,outGrid,budget⟩ := reconcile S k nn grid tag share sat exclusive
    (cost e) (before e old) (allowance e) singles pairs
  have retained (j : Fin G.nE) : eval S (before e old (.edge j)) = load S (old j) :=
    eval_edge (old e) S (old j)
  have removed : load S (old e) ≤ 0 := by simpa using oldcap e
  refine ⟨F,⟨nonneg,?_⟩,outGrid,?_,?_⟩
  · intro j
    have h := budget (.edge j)
    rw [eval_edge,retained] at h
    by_cases eq : j=e
    · subst j
      simp only [allowance,if_true,mul_one] at h
      rw [unit,Nat.cast_one]
      linarith
    · simp [allowance,eq] at h
      exact h.trans (by simpa [eq] using oldcap j)
  · have h := budget .reward
    change eval F (cost e .reward) ≤ eval S (cost (old e) .reward) + share false*2 + share true*2 at h
    rw [eval_reward,eval_reward] at h
    linarith
  · intro b
    have h := budget (.color b)
    change eval F (cost e (.color b)) ≤ eval S (cost (old e) (.edge (old e))) +
      share false * (if false=b then 1 else 0) + share true * (if true=b then 1 else 0) at h
    rw [eval_color,eval_edge] at h
    cases b <;> simp at h <;> linarith

end Multiflow.DoubleClique.Island.MixedTagLedger
