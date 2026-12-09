import Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtectionWork

/-! Erasure of the measured sign-protection driver at every selected coordinate. -/
namespace Multiflow.DoubleClique.SignProtection.Work
open Matrix Finset
open AlgorithmArithmeticCG (BoundedWork)
open private Progress Multiflow.DoubleClique.SignProtection.Progress.done Multiflow.DoubleClique.SignProtection.Progress.more selectPeak advanceWork advance from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection
open private prepare prepare_eq from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtectionWork
variable {m d : ℕ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem advance_value (C : Matrix (Fin m) (Fin d) ℚ) (I : Finset (Fin d)) (x : Vec d)
    (K H : ℚ) (h0 : 0≤H) (k : 1+(d:ℚ)*H≤K) (R : Unit → SignProtection.Reader C I H)
    (RC PC : ℕ) (prep : Unit → BoundedWork (Vector ℚ d) RC)
    (same : (prep ()).value = rebaseTable (R ()) x)
    (repair : (a : Vec d) → C.mulVec a=C.mulVec x → 0<error I a →
      BoundedWork (Repair C I a K (margin d K)) PC)
    (pos : 0<error I x) (hold : Protected I x (margin d K)) :
    (advanceWork C I x K H h0 k R RC PC prep same repair pos hold).value =
      advance C I x K H h0 k R (fun a ha h => (repair a ha h).value) pos hold := by
  let wide := 4*K*error I x < magnitude I x
  let metered : BoundedWork (Vector ℚ d) RC :=
    if wide then ⟨Vector.ofFn x,0,Nat.zero_le _⟩ else prep ()
  let plain : BoundedWork (Vector ℚ d) 0 :=
    if wide then ⟨Vector.ofFn x,0,le_rfl⟩ else ⟨rebaseTable (R ()) x,0,le_rfl⟩
  have point : metered.value = plain.value := by
    by_cases h : wide
    · simp only [metered,plain,if_pos h]
    · simp only [metered,plain,if_neg h,same]
  let w (i : Fin d) := metered.value[i]
  let v (i : Fin d) := plain.value[i]
  have eq : w=v := funext fun i => congrArg (fun t : Vector ℚ d => t[i]) point
  have doneEq (z y : Vec d) (h : z=y) (hz hy nz ny) :
      Progress.done (C:=C) (I:=I) (x:=x) (L:=margin d K) z hz nz = Progress.done y hy ny := by cases h; rfl
  have moreEq (z y : Vec d) (j k : Fin d) (hp : z=y) (hj : j=k) (a b c e f g t u) :
      Progress.more (C:=C) (I:=I) (x:=x) (L:=margin d K) z j a b c e = Progress.more y k f g t u := by
    cases hp; cases hj; rfl
  have picked (z y : Vec d) (h : z=y) (hz hy) :
      (selectPeak I (fun i => |z i|) hz).val = (selectPeak I (fun i => |y i|) hy).val := by cases h; rfl
  have repaired (a b : Vec d) (h : a=b) (ha hb ea eb) :
      (repair a ha ea).value.point = (repair b hb eb).value.point := by cases h; rfl
  by_cases flat : error I w=0
  · have stop : error I v=0 := eq ▸ flat
    unfold advance advanceWork
    dsimp only [id]
    rw [dif_pos flat,dif_pos stop]
    exact doneEq w v eq _ _ _ _
  · have go : ¬error I v=0 := eq ▸ flat
    unfold advance advanceWork
    dsimp only [id]
    rw [dif_neg flat,dif_neg go]
    apply moreEq
    · exact repaired w v eq _ _ _ _
    · apply picked
      exact repaired w v eq _ _ _ _


open private Multiflow.DoubleClique.SignProtection.Work.drive from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtectionWork
open private Multiflow.DoubleClique.SignProtection.drive from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection

set_option maxRecDepth 4096 in
private theorem drive_value (C : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (K : ℚ) (H : Unit → ℚ)
    (height : 0≤H ()) (scale : 1+(d:ℚ)*H ()≤K) (RC PC : Unit → ℕ)
    (reader : ∀ I, Reader C I (H ()) (RC ()))
    (repair : ∀ I a, C.mulVec a=b → 0<error I a → BoundedWork (Repair C I a K (margin d K)) (PC ())) :
    ∀ (fuel : ℕ) (I : Finset (Fin d)) (room : I.card≤fuel) (x : Vec d)
      (eq : C.mulVec x=b) (hold : Protected I x (margin d K)),
      (Multiflow.DoubleClique.SignProtection.Work.drive C b K H height scale RC PC reader repair fuel I room x eq hold).value =
      Multiflow.DoubleClique.SignProtection.drive C b K (H ()) height scale (fun I => (reader I).plain)
        (fun I a ha ep => (repair I a ha ep).value) fuel I room x eq hold := by
  intro fuel
  induction fuel with
  | zero =>
    intro I room x eq hold
    have empty : I=∅ := Finset.card_eq_zero.mp (by omega)
    subst I
    have flat : error (∅ : Finset (Fin d)) x=0 :=
      le_antisymm (peak_le le_rfl (by simp)) (peak_nn ..)
    rw [Multiflow.DoubleClique.SignProtection.Work.drive,Multiflow.DoubleClique.SignProtection.drive]
    simp only [dif_pos flat]
  | succ fuel ih =>
    intro I room x eq hold
    rw [Multiflow.DoubleClique.SignProtection.Work.drive,Multiflow.DoubleClique.SignProtection.drive]
    by_cases flat : error I x=0
    · simp only [dif_pos flat]
    · simp only [dif_neg flat]
      have eqRound := advance_value C I x K (H ()) height scale (fun _ => (reader I).plain)
        (RC ()+2*m*d+2*d) (PC ()) (fun _ => prepare (reader I) x) (prepare_eq _ x)
        (fun a ha hp => repair I a (ha.trans eq) hp) (lt_of_le_of_ne (peak_nn ..) (Ne.symm flat)) hold
      rw [eqRound]
      split
      · rename_i _ _ _ _ choice
        rw [choice]
      · rename_i _ z j mem aff _ retained choice
        rw [choice]
        let lift (a : Answer C b fuel) : Answer C b (fuel+1) :=
          ⟨a.point,a.affine,a.nonnegative,a.rounds+1,Nat.succ_le_succ a.rounds_le⟩
        exact congrArg lift (ih (I.erase j) _ z _ retained)

/-- Erasing measured basis reads and correction calls preserves both the
selected point and the number of rounds of the original sign driver. -/
theorem solveWithLimits_value (C : Matrix (Fin m) (Fin d) ℚ) (K : ℚ) (H : Unit → ℚ)
    (height : 0≤H ()) (scale : 1+(d:ℚ)*H ()≤K) (RC PC : Unit → ℕ)
    (reader : ∀ I, Reader C I (H ()) (RC ())) (x : Vec d)
    (repair : ∀ I a, C.mulVec a=C.mulVec x → 0<error I a →
      BoundedWork (Repair C I a K (margin d K)) (PC ())) :
    (solveWithLimits C K H height scale RC PC reader x repair).value =
      SignProtection.solve C K (H ()) height scale (fun I => (reader I).plain) x
        (fun I a ha hp => (repair I a ha hp).value) :=
  drive_value C _ K H height scale RC PC reader repair d Finset.univ _ x rfl _

end Multiflow.DoubleClique.SignProtection.Work
