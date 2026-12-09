import Multiflow.Center.Forks.DoubleCliqueNaturalForkCredit
import Multiflow.Center.Forks.DoubleCliqueNaturalForkEnvelopeSound
import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitCertificates
import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitTransport

/-! Rooted unit-link tolls exclude every physical three-link obstruction
and give the distinct-neighbor natural-fork splitting theorem. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
variable {n m : ℕ}

private theorem unit_shapes (q : Fin 3 → Fin 2 → Site 3 8)
    (unit : ∀ k, InLink (.inl 0) (q k 0) ∧ InLink (.inl 0) (q k 1) ∧ siteDist (q k 0) (q k 1)=2) :
    ∃ w : Fin 3 → UnitPattern, (∀ k, (w k).valid) ∧ q=fun k => (w k).site := by
  have form (k : Fin 3) : ∃ w : UnitPattern, w.valid ∧ q k 0=w.site 0 ∧ q k 1=w.site 1 := by
    rcases unit_interval_cases (.inl 0) _ _ (unit k).1 (unit k).2.1 (unit k).2.2 with
      ⟨x,y,_⟩|⟨x,y,_⟩|⟨a,b,ab,ha,hb,x,y,_⟩
    · exact ⟨.rootFirst,trivial,x,y⟩
    · exact ⟨.centerFirst,trivial,x,y⟩
    · have right (t : Terminal 3 8) (h : dist (.inl 0) t=1) : ∃ p : Fin 8, t=.inr p := by
        cases t with
        | inl c => simp only [dist] at h; split_ifs at h; contradiction
        | inr p => exact ⟨p,rfl⟩
      obtain ⟨i,rfl⟩ := right a ha
      obtain ⟨j,rfl⟩ := right b hb
      exact ⟨.midpoints i j,fun e => ab (congrArg Sum.inr e),x,y⟩
  choose w valid atZero atOne using form
  refine ⟨w,valid,?_⟩
  funext k h
  fin_cases h <;> first | exact atZero k | exact atOne k

/-- All three critical link pairs satisfy the hypotheses of the finite
two-port certificate at the same natural root. -/
theorem LinkObstruction.false_of_unit_certificates (B : LinkObstruction n m)
    (cover : ∀ (s : Terminal n m) (q : Fin 3 → Fin 2 → Site n m),
      (∀ k, InLink s (q k 0) ∧ InLink s (q k 1) ∧ siteDist (q k 0) (q k 1)=2) →
        UnitLinkCertificate s q) : False := by
  have valid (k : Fin 3) := (B.critical k).unit_span (B.all_unit k)
  obtain ⟨P,Q,rows⟩ := cover B.root (fun k => (B.critical k).sites)
    (fun k => ⟨(B.critical k).link 0,(B.critical k).link 1,valid k⟩)
  exact B.false_of_two_port_bound P Q rows

/-- Three rooted unit links on the physical pairings always have a common
two-port certificate, for arbitrary sizes of the two terminal banks. -/
theorem unit_link_certificate (s : Terminal n m) (q : Fin 3 → Fin 2 → Site n m)
    (unit : ∀ k, InLink s (q k 0) ∧ InLink s (q k 1) ∧ siteDist (q k 0) (q k 1)=2) :
    UnitLinkCertificate s q := by
  apply transfer_normalized_unit_certificates _ s q unit
  intro labels norm links
  obtain ⟨w,valid,rfl⟩ := unit_shapes labels links
  obtain ⟨P,Q,envelope⟩ := unitPattern_cover w valid norm.bounded norm
  exact envelope.certificate

/-- The unit witnesses of the three physical pairings cannot coexist at a
naturally labeled four-fork. -/
theorem no_natural_link_obstruction (n m : ℕ) : ¬ Nonempty (LinkObstruction n m) := by
  rintro ⟨B⟩
  exact B.false_of_unit_certificates unit_link_certificate

/-- Distinct-neighbor natural-fork splitting requires only pinned duality. -/
theorem distinctNaturalForkInput_of_duality (dual : ∀ G : Network n m, PinnedDuality G) :
    DistinctNaturalForkInput n m :=
  distinctNaturalForkInput_of_no_link_obstruction dual (no_natural_link_obstruction n m)

end Multiflow.DoubleClique.Island.NaturalFork
