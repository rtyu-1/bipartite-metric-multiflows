import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget

/-! A saturated graph with one tight terminal on either bank admits an
integral optimal stock. Test both facts using the cached scalar and physical
degrees, solve the selected pooled unit network, and emit half-grid counts. -/
namespace Multiflow.DoubleClique.Island.TightCenterLeaf
open GeneratorAssembly OptimizedPricing Frozen.LocalReports ForkGridPhase AlgorithmArithmeticSparse
open private unitRed unitBlue from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitReports
open private red_bound from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget
open private swap_ceiling from Multiflow.Existence.InternalEdges.DoubleCliqueNeutralSides
variable {n m : ℕ} {G : Network n m}

def twiceCeiling (G : Network n m) (c : Fin G.nE→ℕ) := 2*∑ t,degree G c (G.terminal t)

private theorem saturated (c : Fin G.nE→ℕ) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) (pass : base=twiceCeiling G c) : Saturates G c := by
  obtain ⟨J,best⟩ := existsOpt
  refine ⟨J,best.1,(ceiling_iff_saturated best.1).mp ?_⟩
  have h := cost J best
  rw [pass] at h
  simp only [twiceCeiling,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at h
  unfold terminalCeiling
  linarith

private abbrev Owner (c : Fin G.nE→ℕ) :=
  {a : Fin n // Tight (redMass G c) a} ⊕ {b : Fin m // Tight (blueMass G c) b}

private def owner (c : Fin G.nE→ℕ) : Option (Owner c) :=
  match h : findOwner (redMass G c) with
  | some a => some (.inl ⟨a,findOwner_sound h⟩)
  | none =>
    match h : findOwner (blueMass G c) with
    | some b => some (.inr ⟨b,findOwner_sound h⟩)
    | none => none

private theorem owner_found (c : Fin G.nE→ℕ) (existsOwner : HasOwner G c) : (owner c).isSome := by
  unfold owner
  split
  · rfl
  · next noRed =>
    have blue := existsOwner.resolve_left (fun r => by simpa [noRed] using findOwner_complete r)
    have found := findOwner_complete blue
    split
    · rfl
    · next noBlue => simp [noBlue] at found

private def integral (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (sat : Saturates G c) (o : Owner c) : Work (SmallPartCapacity.Output G c 1) :=
  match o with
  | .inl a => unitRed hm c unit eu sat a.val a.property
  | .inr b => unitBlue hn c unit eu sat b.val b.property

private theorem integral_bound (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀ e,c e≤1)
    (eu : InnerEuler G c) (sat : Saturates G c) (o : Owner c) (eight : DegreeEight G c) :
    (integral hn hm c unit eu sat o).ops≤
      (1+3*slots G)*(PersistentCost.query (slots G)*ForkPhaseSchedule.multiplier (slots G)) := by
  cases o with
  | inl a => exact red_bound hm c unit eu eight sat a.val a.property
  | inr b =>
    let D := swapParts G
    have other : DegreeEight D.network c := fun v h => eight v (fun t eq => h t.swap (by cases t <;> simpa using eq))
    have same : slots D.network=slots G := by simp [slots,D,swapParts,Padding.network,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have swapped : Saturates D.network c := by
      obtain ⟨F,valid,paired⟩ := sat
      have vf := (D.feasible c F).mpr valid
      refine ⟨D.stock F,vf,(ceiling_iff_saturated vf).mp ?_⟩
      rw [D.values,swap_ceiling,(ceiling_iff_saturated valid).mpr paired]
    rw [←same]
    exact red_bound (G:=D.network) hn c unit (D.innerEuler c eu) other swapped b.val b.property

private def toHalf {c : Fin G.nE→ℕ} (p : SmallPartCapacity.Output G c 1) : Answer G c 2 := by
  refine ⟨multiply 2 p.val,?_⟩
  have same : interpret 2 (multiply 2 p.val)=interpret 1 p.val := by
    simp [interpret,multiply,List.map_map,Function.comp_def]
  exact same ▸ p.property.1

/-- Degree and owner scans are bounded by the same quadratic charge even
when the cached ceiling test fails. -/
def degreeCharge (G : Network n m) := (n+m)*(48*G.nE+24)+3

structure Result (G : Network n m) (c : Fin G.nE→ℕ) where
  answer : Option (Answer G c 2)
  scalarOps : ℕ
  degreeOps : ℕ

def attempt (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) : Result G c :=
  if pass : base=twiceCeiling G c then
    match owner c with
    | some o =>
      let solved := integral hn hm c unit eu (saturated c base existsOpt cost pass) o
      ⟨some (toHalf solved.value),solved.ops,degreeCharge G⟩
    | none => ⟨none,0,degreeCharge G⟩
  else ⟨none,0,degreeCharge G⟩

theorem accepted_iff (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :
    (attempt hn hm c unit eu base existsOpt cost).answer.isSome ↔
      base=twiceCeiling G c ∧ HasOwner G c := by
  unfold attempt
  split
  · next hit =>
    cases h : owner c with
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,false_iff,not_and]
      exact fun _ es => by simpa [h] using owner_found c es
    | some o =>
      simp only [Option.isSome_some,true_iff]
      exact ⟨hit,match o with
        | .inl a => .inl ⟨a.val,a.property⟩
        | .inr b => .inr ⟨b.val,b.property⟩⟩
  · next no => simp [no]

theorem scalar_bound (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) (eight : DegreeEight G c) :
    (attempt hn hm c unit eu base existsOpt cost).scalarOps ≤
      (1+3*slots G)*(PersistentCost.query (slots G)*ForkPhaseSchedule.multiplier (slots G)) := by
  unfold attempt
  split
  · split
    · exact integral_bound hn hm c unit eu _ _ eight
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem degree_bound (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :
    (attempt hn hm c unit eu base existsOpt cost).degreeOps ≤ 48*(G.nV+G.nE+1)^2 := by
  have t : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have le := Nat.mul_le_mul_right (48*G.nE+24) t
  have budget : degreeCharge G ≤ 48*(G.nV+G.nE+1)^2 := by unfold degreeCharge; nlinarith
  unfold attempt
  split
  · split <;> exact budget
  · exact budget

def orElse (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (fallback : Unit → Answer G c 2) : Answer G c 2 :=
  (attempt hn hm c unit eu base existsOpt cost).answer.elim (fun _ => fallback ()) (fun hit _ => hit) ()

end Multiflow.DoubleClique.Island.TightCenterLeaf
