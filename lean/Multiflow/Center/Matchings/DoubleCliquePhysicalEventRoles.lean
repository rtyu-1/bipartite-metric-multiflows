import Multiflow.Algorithm.PathRecovery.DoubleCliquePhysicalBankRecords

/-! A positive matched exit of a bank enters another bank of the same root.
The index of that receiving bank is recovered from its actual local route. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
open Island Island.PortGeometry
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)

noncomputable def liftedPort (a : D.End) : Arm G (zeroComponent G c (baseVertex a.1)) :=
  (D.islandSegment (D.recordOf a)).arm a.2.2

theorem port_map {X : Type*} (a : D.End) (f : (U : Finset (Fin G.nV)) → Arm G U → X) :
    f _ (D.liftedPort a) = f _ (D.port a) := by
  have castPort {U V : Finset (Fin G.nV)} (P : Segment G U) (eq : U = V) (side : Bool) :
      f V ((eq ▸ P : Segment G V).arm side) = f U (P.arm side) := by subst V; rfl
  exact castPort (D.nativeSegment (D.recordOf a)) (baseVertex_eq a.1) a.2.2

private theorem oriented_entry {U : Finset (Fin G.nV)} (P : Segment G U) (flip : Bool) :
    (P.orient flip).first = P.arm flip := by cases flip <;> rfl

private theorem oriented_exit {U : Finset (Fin G.nV)} (P : Segment G U) (flip : Bool) :
    (P.orient flip).last = P.arm (!flip) := by cases flip <;> rfl

private theorem away_kind {base v s} (P : Segment G (zeroComponent G c base)) {k : SegmentKind n m}
    (valid : k.Valid P) (ordinary : Ordinary G (P.arm v).outside)
    (away : (P.arm v).role c (P.arm v).blue = some (.away s)) :
    ∃ b, k = .bank v b s ∧ (P.arm v).blue = b := by
  cases k with
  | bank flip b t =>
    obtain ⟨ci,co,_,enter,leave⟩ := valid
    rw [oriented_entry] at ci enter
    rw [oriented_exit] at co leave
    by_cases eq : v = flip
    · subst v
      rw [ci,enter] at away
      cases away
      exact ⟨b,rfl,ci⟩
    · have other : v = !flip := by cases v <;> cases flip <;> simp_all
      rw [other,co,leave] at away
      cases Option.some.inj away
  | neutral b s t =>
    obtain ⟨c₁,c₂,_,_,_,r₁,r₂⟩ := valid
    cases v <;> simp_all [Segment.arm]
  | cross a d =>
    obtain ⟨_,_,left,right⟩ := valid
    cases v
    · exact (ordinary _ left).elim
    · exact (ordinary _ right).elim

private theorem across_inward {T : Type} {s : T} {r : Option (PortRole T)}
    {L N : ℕ} {du dv : T → ℕ} (h : SleeveEnds L N du dv (some (.toward s)) r) :
    r = some (.away s) ∧ du s = dv s + L := by cases h with | inward _ eq => exact ⟨rfl,eq⟩

variable {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}
  {good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e}
  (M : D.SleeveMatching sleeve x good)

abbrev HasCrossings (D : LocalStocks G c) (sleeve : Fin G.nE → Bool) : Prop :=
  ∀ a : D.MarkedEnd sleeve, let u := D.port a.val; ∃ s t, Crossing c u.blue u.edge u.gate.val u.outside s t

private theorem ordinary_outside {U : Finset (Fin G.nV)} (a : Arm G U)
    (ord : IsOrdinaryEdge G a.edge) : Ordinary G a.outside := by
  rcases a.joins with eq|eq
  · simpa [eq,Ordinary] using ord.2
  · simpa [eq,Ordinary] using ord.1

variable (classify : ∀ r : D.Record, 0 < D.recordMass r → SegmentClass c (D.islandSegment r))

/-- A matched root-facing marked arm cannot feed a central record. Its
other end is the chosen entry of a bank at the same root and correct
height. The only geometric input is a crossing witness for that sleeve. -/
theorem enter_after_exit (crossings : D.HasCrossings sleeve)
    (a b : D.MarkedEnd sleeve) (flow : 0 < M.traffic a b)
    (i : D.Record) {flip blue : Bool} {s : Terminal n m}
    (bank : D.chosenKind classify i = some (.bank flip blue s))
    (out : D.bankOwner (D.chosenKind classify) true a = some i) :
    ∃ f, D.chosenKind classify (D.recordOf b.val) = some (.bank f blue s) ∧
      D.bankOwner (D.chosenKind classify) false b = some (D.recordOf b.val) ∧
      rootHeight c s (baseVertex i.1) =
        rootHeight c s (baseVertex b.val.1) + cutLength c (D.port a.val).edge := by
  have aeq := (D.owner_at _ true a i (!flip) (by simp [bank,selectedSide])).mp out
  have positiveB := lt_of_lt_of_le flow (M.traffic_le_mass a b)
  have positiveA := lt_of_lt_of_le flow ((M.traffic_symmetric a b).trans_le (M.traffic_le_mass b a))
  rw [aeq] at positiveA
  obtain ⟨ka,hka,vka⟩ := D.chosenKind_valid classify i positiveA
  have tag := Option.some.inj (hka.symm.trans bank)
  subst ka
  obtain ⟨_,endColor,_,_,leaves⟩ := vka
  rw [oriented_exit] at leaves endColor
  have Acolor : (D.port a.val).blue = blue := by
    rw [aeq,← D.port_map (D.endAt i (!flip)) (fun _ p => p.blue)]
    exact endColor
  have Arole : (D.port a.val).role c blue = some (.toward s) := by
    rw [aeq,← D.port_map (D.endAt i (!flip)) (fun _ p => p.role c blue)]
    exact leaves
  obtain ⟨keys,h₁,h₂⟩ := M.traffic_physical a b flow
  have bbit : (D.port a.val).bit = (D.port b.val).bit := congrArg Prod.snd keys
  have Bcolor : (D.port b.val).blue = blue := by
    rw [← Acolor,(D.port a.val).blue_on_sleeve (good _ a.property).1,
      (D.port b.val).blue_on_sleeve (good _ b.property).1,bbit]
  obtain ⟨s₁,t₁,cross⟩ := crossings a
  have geo := cross.sleeveEnds
  unfold Arm.role at Arole
  rw [Acolor,Arole] at geo
  obtain ⟨back,slope⟩ := across_inward geo
  have Bb : (D.port b.val).role c (D.port b.val).blue = some (.away s) := by
    unfold Arm.role
    rw [Bcolor,← h₁,h₂]
    exact back
  obtain ⟨kb,hkb,vkb⟩ := D.chosenKind_valid classify (D.recordOf b.val) positiveB
  have bord : Ordinary G (D.liftedPort b.val).outside := by
    rw [D.port_map b.val (fun _ p => p.outside)]
    exact ordinary_outside _ (good _ b.property).1
  have liftedRole : (D.liftedPort b.val).role c (D.liftedPort b.val).blue = some (.away s) :=
    (D.port_map b.val (fun _ p => p.role c p.blue)).trans Bb
  obtain ⟨blue',tag',color'⟩ := away_kind (D.islandSegment (D.recordOf b.val)) vkb bord liftedRole
  have ceq : blue' = blue :=
    color'.symm.trans ((D.port_map b.val (fun _ p => p.blue)).trans Bcolor)
  rw [tag',ceq] at hkb
  refine ⟨b.val.2.2,hkb,?_,?_⟩
  · simp [bankOwner,hkb,selectedSide]
  · have ha := (baseVertex_eq a.val.1).le (D.port a.val).gate.property
    have hb := (baseVertex_eq b.val.1).le (D.port b.val).gate.property
    change rootHeight c s (D.port a.val).gate.val = rootHeight c s (D.port a.val).outside + _ at slope
    rw [h₁,height_on_island c ha,height_on_island c hb] at slope
    have idx : a.val.1 = i.1 := congrArg Sigma.fst aeq
    exact (congrArg (fun R => rootHeight c s (baseVertex R)) idx.symm).trans slope

/-- In the normalized obstruction each marked fiber has an independent
original crossing witness, including at perturbed test shares. -/
theorem obstruction_crossings {k : ℕ} (B : NormalizedObstruction n m k) (hk : 0 < k)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (positive : ∀ e, 0 < B.c e)
    (core : ∀ u, Ordinary B.G u → ∀ f ∈ minimizers B.G B.c, CoreSite (f.val u))
    (stocks : LocalStocks B.G B.c) (marked : Fin B.G.nE → Bool)
    (ordinary : ∀ e, marked e = true → IsOrdinaryEdge B.G e) :
    stocks.HasCrossings marked := by
  intro a
  let Q (U : Finset (Fin B.G.nV)) (p : Arm B.G U) :=
    ∃ s t, Crossing B.c p.blue p.edge p.gate.val p.outside s t
  change Q _ (stocks.port a.val)
  rw [← stocks.port_map a.val Q]
  have original := obstruction_arm_witness B hk hn hm dual positive core (stocks.liftedPort a.val)
  refine original.resolve_right ?_
  rintro ⟨u,v,_,terminal⟩
  have ho : Ordinary B.G (stocks.liftedPort a.val).outside := by
    rw [stocks.port_map a.val (fun _ p => p.outside)]
    exact ordinary_outside _ (ordinary _ a.property)
  exact ho _ terminal

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks
