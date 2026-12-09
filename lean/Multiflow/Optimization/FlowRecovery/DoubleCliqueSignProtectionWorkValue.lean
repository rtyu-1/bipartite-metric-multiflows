import Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtectionWork

/-! Charging a protected sign-repair round records the work of the
basis read and the repair it actually takes. The chosen coordinate,
the returned point and the number of rounds agree with the unmetered
solver for those same readers and repairs. -/
namespace Multiflow.DoubleClique.SignProtection.Work
open Matrix Finset
open AlgorithmArithmeticCG (BoundedWork)
open private Progress Progress.done Progress.more advance advanceWork selectPeak from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection
open private prepare prepare_eq from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtectionWork
variable {m d : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
private theorem advance_value (C : Matrix (Fin m) (Fin d) ℚ) (I : Finset (Fin d)) (x : Vec d)
    (K H : ℚ) (h0 : 0≤H) (scale : 1+(d:ℚ)*H≤K) (R : Unit → SignProtection.Reader C I H)
    (RC PC : ℕ) (prep : Unit → BoundedWork (Vector ℚ d) RC)
    (prepared : (prep ()).value = rebaseTable (R ()) x)
    (repair : ∀ a, C.mulVec a=C.mulVec x → 0<error I a → BoundedWork (Repair C I a K (margin d K)) PC)
    (positive : 0<error I x) (hold : Protected I x (margin d K)) :
    (advanceWork C I x K H h0 scale R RC PC prep prepared repair positive hold).value =
      advance C I x K H h0 scale R (fun a h p => (repair a h p).value) positive hold := by
  have prep_eq : prep = fun _ : Unit => ⟨rebaseTable (R ()) x,(prep ()).ops,(prep ()).ops_le⟩ := by
    funext u
    cases u
    cases h : prep () with
    | mk table ops bound =>
      have ep : table = rebaseTable (R ()) x := by simpa only [h] using prepared
      subst table
      rfl
  revert prepared
  rw [prep_eq]
  intro prepared
  have emitted {a a' : Vec d} (equal : a=a') {ha ha' ep ep'} {p p' mem mem' aff aff' half half' inv inv'} :
      let z := (repair a ha ep).value.point
      let z' := (repair a' ha' ep').value.point
      Progress.more (C:=C) (I:=I) (x:=x) (L:=margin d K) z (selectPeak I (fun i => |z i|) p).val mem aff half inv =
        Progress.more z' (selectPeak I (fun i => |z' i|) p').val mem' aff' half' inv' := by
    subst a'
    rfl
  unfold advance advanceWork
  dsimp only [id]
  split <;> rename_i branch <;> dsimp only [id] <;> split <;> first | rfl | (apply emitted; funext i; simp only [branch,if_true,if_false])

open private Multiflow.DoubleClique.SignProtection.drive from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection
open private Multiflow.DoubleClique.SignProtection.Work.drive from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtectionWork

set_option maxRecDepth 4096 in
private theorem drive_value (C : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (K : ℚ)
    (H : Unit → ℚ) (height : 0≤H ()) (scale : 1+(d:ℚ)*H ()≤K)
    (RC PC : Unit → ℕ) (reader : ∀I,Reader C I (H ()) (RC ()))
    (repair : ∀ I a,C.mulVec a=b → 0<error I a → BoundedWork (Repair C I a K (margin d K)) (PC ()))
    (fuel : ℕ) (I : Finset (Fin d)) (room : I.card ≤ fuel)
    (x : Vec d) (eq : C.mulVec x=b) (hold : Protected I x (margin d K)) :
    (Multiflow.DoubleClique.SignProtection.Work.drive C b K H height scale RC PC reader repair fuel I room x eq hold).value =
      Multiflow.DoubleClique.SignProtection.drive C b K (H ()) height scale (fun I => (reader I).plain)
        (fun I a ha p => (repair I a ha p).value) fuel I room x eq hold := by
  induction fuel generalizing I x with
  | zero =>
    have zero : error I x=0 := by
      apply le_antisymm _ (peak_nn ..)
      apply peak_le le_rfl
      intro i hi
      have := Finset.card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)
      omega
    rw [Multiflow.DoubleClique.SignProtection.Work.drive,Multiflow.DoubleClique.SignProtection.drive]
    simp only [dif_pos zero]
  | succ fuel ih =>
    by_cases zero : error I x=0
    · rw [Multiflow.DoubleClique.SignProtection.Work.drive,Multiflow.DoubleClique.SignProtection.drive]
      simp only [dif_pos zero]
    · let pos : 0<error I x := lt_of_le_of_ne (peak_nn ..) (Ne.symm zero)
      let R := fun _ : Unit => (reader I).plain
      let atPoint := fun a (h : C.mulVec a=C.mulVec x) p => repair I a (h.trans eq) p
      let step := advance C I x K (H ()) height scale R (fun a h p => (atPoint a h p).value) pos hold
      have same := advance_value C I x K (H ()) height scale R _ _ (fun _ => prepare (reader I) x)
        (prepare_eq _ _) atPoint pos hold
      rw [Multiflow.DoubleClique.SignProtection.Work.drive,Multiflow.DoubleClique.SignProtection.drive]
      simp only [dif_neg zero]
      rw [same]
      cases h : step with
      | done z aff nn =>
        dsimp only [step,R,atPoint] at h
        rw [h]
      | more z j mem aff half kept =>
        dsimp only [step,R,atPoint] at h
        rw [h]
        have dec := Finset.card_erase_lt_of_mem mem
        have next := ih (I.erase j) (by omega) z (aff.trans eq) kept
        simp only [next]

/-- Metering preserves the full answer, including the exact feasible point
and number of protected-coordinate rounds. -/
theorem solveWithLimits_value (C : Matrix (Fin m) (Fin d) ℚ) (K : ℚ) (H : Unit → ℚ)
    (height : 0≤H ()) (scale : 1+(d:ℚ)*H ()≤K) (RC PC : Unit → ℕ)
    (reader : ∀I,Reader C I (H ()) (RC ())) (x : Vec d)
    (repair : ∀ I a,C.mulVec a=C.mulVec x → 0<error I a →
      BoundedWork (Repair C I a K (margin d K)) (PC ())) :
    (solveWithLimits C K H height scale RC PC reader x repair).value =
      SignProtection.solve C K (H ()) height scale (fun I => (reader I).plain) x
        (fun I a aff hp => (repair I a aff hp).value) :=
  drive_value C (C.mulVec x) K H height scale RC PC reader repair d univ (by simp) x rfl _

end Multiflow.DoubleClique.SignProtection.Work
