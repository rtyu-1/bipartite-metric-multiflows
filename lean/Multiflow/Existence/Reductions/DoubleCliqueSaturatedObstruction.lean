import Multiflow.Existence.InternalEdges.DoubleCliqueHalfObstruction
import Multiflow.Center.Matchings.DoubleCliqueSaturatedFourValent

/-! A minimum saturated Model S obstruction has an actual feasible real
stock, excludes every half-integral saturated stock, and can be chosen
with exactly the original terminal supplies. All comparisons below use
saturated pairings, including when a competitor is presented as a real stock. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
variable {n m : ℕ}

/-- The comparison class may fix terminal supplies or allow arbitrary ones. -/
private theorem least_saturated
    (accept : ∀ G : Network n m, (Fin G.nE → ℕ) → Prop)
    (existsBad : ∃ (G : Network n m) (c : Fin G.nE → ℕ), UnitFour G c ∧ accept G c ∧
      (∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F) ∧
      ¬ ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid 2 F) :
    ∃ (G : Network n m) (c : Fin G.nE → ℕ), UnitFour G c ∧ accept G c ∧
      (∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F) ∧
      (¬ ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid 2 F) ∧
      ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d → accept H d →
        (ordinaryMass H d < ordinaryMass G c ∨ (ordinaryMass H d = ordinaryMass G c ∧ H.nV < G.nV)) →
        ∀ F : Stock H, Feasible H d F → SaturatedPairing H d F →
        ∃ J : Stock H, Feasible H d J ∧ SaturatedPairing H d J ∧ OnGrid 2 J := by
  classical
  let bad (G : Network n m) (c : Fin G.nE → ℕ) := UnitFour G c ∧ accept G c ∧
    (∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F) ∧
      ¬ ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid 2 F
  let P (s : ℕ) := ∃ (G : Network n m) (c : Fin G.nE → ℕ), bad G c ∧ ordinaryMass G c = s
  have mass : ∃ s, P s := by
    obtain ⟨G,c,h⟩ := existsBad
    exact ⟨_,G,c,h,rfl⟩
  let Q (s : ℕ) := ∃ (G : Network n m) (c : Fin G.nE → ℕ),
    bad G c ∧ ordinaryMass G c = Nat.find mass ∧ G.nV = s
  have size : ∃ s, Q s := by
    obtain ⟨G,c,h,hm⟩ := Nat.find_spec mass
    exact ⟨_,G,c,h,hm,rfl⟩
  obtain ⟨G,c,ok,hMass,hSize⟩ := Nat.find_spec size
  obtain ⟨normal,allowed,realStock,noHalf⟩ := ok
  refine ⟨G,c,normal,allowed,realStock,noHalf,?_⟩
  intro H d hn ha lt F hf hs
  by_contra excluded
  have other : bad H d := ⟨hn,ha,⟨F,hf,hs⟩,excluded⟩
  have leastMass := Nat.find_min' mass (show P (ordinaryMass H d) from ⟨H,d,other,rfl⟩)
  rcases lt with lt|⟨eq,lt⟩
  · omega
  · have leastSize := Nat.find_min' size (show Q H.nV from ⟨H,d,other,eq.trans hMass,rfl⟩)
    omega

/-- Both minimization coordinates range over actual unit/four graphs with
the prescribed supply at each individual terminal. -/
structure MinimalCenterFailure (n m : ℕ) (supply : Terminal n m → ℕ) extends CenterFailure n m where
  normal : UnitFour G c
  profile : ∀ t, degree G c (G.terminal t) = supply t
  smaller : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
    (∀ t, degree H d (H.terminal t) = supply t) →
    (ordinaryMass H d < ordinaryMass G c ∨ (ordinaryMass H d = ordinaryMass G c ∧ H.nV < G.nV)) →
    ∀ F : Stock H, Feasible H d F → SaturatedPairing H d F →
    ∃ J : Stock H, Feasible H d J ∧ SaturatedPairing H d J ∧ OnGrid 2 J

private theorem CenterFailure.unit_witness (C : CenterFailure n m) :
    ∃ (G : Network n m) (c : Fin G.nE → ℕ), UnitFour G c ∧
      (∀ t, degree G c (G.terminal t) = degree C.G C.c (C.G.terminal t)) ∧
      (∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F) ∧
      ¬ ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid 2 F := by
  obtain ⟨G,c,normal,term,lift,project⟩ := FourValent.normalize_saturated C.G C.c C.euler
  obtain ⟨F,hf,sat⟩ := C.realSaturation
  refine ⟨G,c,normal,term,lift F hf sat,?_⟩
  rintro ⟨J,hj,js,jg⟩
  exact C.noHalfSaturation (project 2 J hj js jg)

/-- Minimize a real-saturated obstruction while preserving every supply,
in particular strict balance and the two sets of positive-degree terminals. -/
theorem CenterFailure.minimum_with_profile (C : CenterFailure n m) :
    Nonempty (MinimalCenterFailure n m (fun t => degree C.G C.c (C.G.terminal t))) := by
  let accept (G : Network n m) (c : Fin G.nE → ℕ) :=
    ∀ t, degree G c (G.terminal t) = degree C.G C.c (C.G.terminal t)
  obtain ⟨G,c,normal,profile,realStock,noHalf,small⟩ := least_saturated accept C.unit_witness
  have deg (t : Terminal n m) := profile t
  refine ⟨{ G := G, c := c, euler := ?_, realSaturation := realStock, noHalfSaturation := noHalf,
            redStrict := ?_, blueStrict := ?_, redCount := ?_, blueCount := ?_,
            normal := normal, profile := deg, smaller := small }⟩
  · intro v hv
    rw [normal.2 v hv]
    exact ⟨2,rfl⟩
  · simpa only [deg] using C.redStrict
  · simpa only [deg] using C.blueStrict
  · simpa only [deg] using C.redCount
  · simpa only [deg] using C.blueCount

theorem MinimalCenterFailure.prune {supply : Terminal n m → ℕ} (B : MinimalCenterFailure n m supply) :
    ∃ C : MinimalCenterFailure n m supply, ∀ e, C.c e = 1 := by
  let G := PrunedEdges.net B.G B.c
  let c := PrunedEdges.cap B.G B.c
  have one (e : Fin G.nE) : c e = 1 :=
    Nat.le_antisymm (B.normal.1 _) (PrunedEdges.original_pos B.G B.c e)
  have term (t : Terminal n m) : degree G c (G.terminal t) = degree B.G B.c (B.G.terminal t) :=
    PrunedEdges.degree_eq B.G B.c _
  have top : terminalCeiling G c = terminalCeiling B.G B.c := by simp only [terminalCeiling,term]
  have realStock : ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F := by
    obtain ⟨F,valid,sat⟩ := B.realSaturation
    obtain ⟨J,hj,score⟩ := PrunedEdges.lift_feasible B.G B.c F valid
    exact ⟨J,hj,(ceiling_iff_saturated hj).mp (score.trans (((ceiling_iff_saturated valid).mpr sat).trans top.symm))⟩
  have noHalf : ¬ ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid 2 F := by
    rintro ⟨J,valid,sat,grid⟩
    have hf := PrunedEdges.project_feasible B.G B.c J valid
    apply B.noHalfSaturation
    refine ⟨_,hf,(ceiling_iff_saturated hf).mp ?_,?_⟩
    · exact (PrunedEdges.project_value B.G B.c J).trans (((ceiling_iff_saturated valid).mpr sat).trans top)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact grid w hw
  have mass : ordinaryMass G c = ordinaryMass B.G B.c := pruned_ordinaryMass B.G B.c
  have normal : UnitFour G c := ⟨fun e => (one e).le,fun v h =>
    (PrunedEdges.degree_eq B.G B.c v).trans (B.normal.2 v h)⟩
  refine ⟨{ G := G, c := c, euler := ?_, realSaturation := realStock, noHalfSaturation := noHalf,
            redStrict := ?_, blueStrict := ?_, redCount := ?_, blueCount := ?_, normal := normal,
            profile := fun t => (term t).trans (B.profile t), smaller := ?_ },one⟩
  · intro v hv
    rw [normal.2 v hv]
    exact ⟨2,rfl⟩
  · simpa only [term] using B.redStrict
  · simpa only [term] using B.blueStrict
  · simpa only [term] using B.redCount
  · simpa only [term] using B.blueCount
  · intro H d hn profile lt
    apply B.smaller H d hn profile
    rwa [mass] at lt

theorem CenterFailure.minimum_positive_with_profile (C : CenterFailure n m) :
    ∃ B : MinimalCenterFailure n m (fun t => degree C.G C.c (C.G.terminal t)), ∀ e, B.c e = 1 :=
  C.minimum_with_profile.elim MinimalCenterFailure.prune

/-- When the comparison may change the terminal supplies, minimization
still provides the complete saturation induction hypothesis on that class. -/
theorem CenterFailure.minimum_over_supplies (C : CenterFailure n m) :
    ∃ (G : Network n m) (c : Fin G.nE → ℕ), UnitFour G c ∧
      (∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F) ∧
      (¬ ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ OnGrid 2 F) ∧
      ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
        (ordinaryMass H d < ordinaryMass G c ∨ (ordinaryMass H d = ordinaryMass G c ∧ H.nV < G.nV)) →
        ∀ F : Stock H, Feasible H d F → SaturatedPairing H d F →
        ∃ J : Stock H, Feasible H d J ∧ SaturatedPairing H d J ∧ OnGrid 2 J := by
  obtain ⟨G,c,normal,_,realStock,noHalf⟩ := C.unit_witness
  obtain ⟨H,d,hn,_,hr,hf,small⟩ := least_saturated (fun _ _ => True)
    ⟨G,c,normal,trivial,realStock,noHalf⟩
  exact ⟨H,d,hn,hr,hf,fun J w hw => small J w hw trivial⟩

/-- The center alternative in the main obstruction dichotomy can be taken
in its positive, four-valent, supply-preserving minimum form. -/
theorem half_failure_iff_minimal_center (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (single : DistinctNaturalForkInput n m)
    (twoRed : EulerBound 2 m 1) (twoBlue : EulerBound 2 n 1) :
    (¬ EulerBound n m 2) ↔
      (∃ (supply : Terminal n m → ℕ) (B : MinimalCenterFailure n m supply), ∀ e, B.c e = 1) ∨
      Nonempty (PricedFailure n m) := by
  constructor
  · intro fail
    rcases (half_failure_iff hn hm dual single twoRed twoBlue).mp fail with center | priced
    · obtain ⟨C⟩ := center
      obtain ⟨B,one⟩ := C.minimum_positive_with_profile
      exact Or.inl ⟨_,B,one⟩
    · exact Or.inr priced
  · intro failure
    apply (half_failure_iff hn hm dual single twoRed twoBlue).mpr
    rcases failure with center | priced
    · obtain ⟨_,B,_⟩ := center
      exact Or.inl ⟨B.toCenterFailure⟩
    · exact Or.inr priced

end
end Multiflow.DoubleClique.Island

