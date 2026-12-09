import Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection

/-! Pay for the actual basis reads and sign repairs taken by the protected
coordinate iteration. The final stopping scan is charged even at rank zero. -/
namespace Multiflow.DoubleClique.SignProtection.Work
open Matrix Finset
open AlgorithmArithmeticCG (BoundedWork)
open private Progress advanceWork feasible_of_zero from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection
variable {m d : ℕ} {C : Matrix (Fin m) (Fin d) ℚ} {I : Finset (Fin d)} {H : ℚ}

structure Reader (C : Matrix (Fin m) (Fin d) ℚ) (I : Finset (Fin d)) (H : ℚ) (cap : ℕ) where
  plain : SignProtection.Reader C I H
  run : Vec m → BoundedWork (Vector ℚ d) cap
  same : ∀ y, (run y).value = plain.apply y

@[inline] private def prepare {cap : ℕ} (R : Reader C I H cap) (x : Vec d) :
    BoundedWork (Vector ℚ d) (cap+2*m*d+2*d) :=
  let y := Vector.ofFn (C.mulVec (masked I x))
  let out := R.run fun e => y[e]
  ⟨Vector.ofFn (fun i : Fin d => x i-masked I x i+out.value[i]),out.ops+2*m*d+2*d,
    Nat.add_le_add_right (Nat.add_le_add_right out.ops_le _) _⟩

private theorem prepare_eq {cap : ℕ} (R : Reader C I H cap) (x : Vec d) :
    (prepare R x).value = rebaseTable R.plain x := by simp only [prepare,rebaseTable,R.same]

def perRound (m d read repair : ℕ) :=
  (read+2*m*d+2*d)+repair+12*(d+1)+(2*d+1)

private def drive (C : Matrix (Fin m) (Fin d) ℚ) (b : Vec m) (K : ℚ) (H : Unit → ℚ)
    (height : 0≤H ()) (scale : 1+(d:ℚ)*H () ≤ K) (RC PC : Unit → ℕ) (reader : ∀ I, Reader C I (H ()) (RC ()))
    (repair : ∀ I a, C.mulVec a=b → 0<error I a → BoundedWork (Repair C I a K (margin d K)) (PC ())) :
    (fuel : ℕ) → (I : Finset (Fin d)) → I.card ≤ fuel → (x : Vec d) → C.mulVec x = b →
      Protected I x (margin d K) → BoundedWork (Answer C b fuel) (2*d+1+fuel*perRound m d (RC ()) (PC ()))
  | fuel,I,room,x,eq,hold =>
    let guard := 2*I.card+1
    have card : I.card ≤ d := by simpa using Finset.card_le_univ I
    have gd : guard ≤ 2*d+1 := by dsimp only [guard]; omega
    if zero : error I x = 0 then
      ⟨⟨x,eq,feasible_of_zero hold zero,0,Nat.zero_le _⟩,guard,gd.trans (Nat.le_add_right ..)⟩
    else
      have positive : 0<error I x := lt_of_le_of_ne (peak_nn ..) (Ne.symm zero)
      let R := fun _ : Unit => reader I
      let round := advanceWork C I x K (H ()) height scale (fun _ => (R ()).plain)
        (RC ()+2*m*d+2*d) (PC ()) (fun _ => prepare (R ()) x) (prepare_eq _ x)
        (fun a ha h => repair I a (ha.trans eq) h) positive hold
      have spent : guard+round.ops ≤ perRound m d (RC ()) (PC ()) := by
        have rc := round.ops_le
        unfold perRound
        omega
      match round.value with
      | .done z aff nn =>
        have nonempty : I.Nonempty := by
          obtain ⟨i,hi,_⟩ := peak_at positive
          exact ⟨i,hi⟩
        have hf := (card_pos.mpr nonempty).trans_le room
        have limit := Nat.le_mul_of_pos_left (perRound m d (RC ()) (PC ())) hf
        ⟨⟨z,aff.trans eq,nn,1,hf⟩,guard+round.ops,spent.trans (limit.trans (Nat.le_add_left ..))⟩
      | .more z j hj aff _ retained =>
        have dec := card_erase_lt_of_mem hj
        match fuel with
        | 0 => False.elim (by omega)
        | fuel+1 =>
          let tail := drive C b K H height scale RC PC reader repair fuel (I.erase j) (by omega)
            z (aff.trans eq) retained
          ⟨⟨tail.value.point,tail.value.affine,tail.value.nonnegative,tail.value.rounds+1,
              Nat.succ_le_succ tail.value.rounds_le⟩,
            guard+round.ops+tail.ops,by
              exact (Nat.add_le_add spent tail.ops_le).trans_eq (by ring)⟩

/-- A wide round pays only for repair; a nonnegative rebase pays only for
the basis read. The height and budget parameters are thunks because only
proofs use them. The returned total sums the reports on the visited branches. -/
def solveWithLimits (C : Matrix (Fin m) (Fin d) ℚ) (K : ℚ) (H : Unit → ℚ) (height : 0≤H ())
    (scale : 1+(d:ℚ)*H () ≤ K) (RC PC : Unit → ℕ) (reader : ∀ I, Reader C I (H ()) (RC ())) (x : Vec d)
    (repair : ∀ I a, C.mulVec a=C.mulVec x → 0<error I a →
      BoundedWork (Repair C I a K (margin d K)) (PC ())) :
    BoundedWork (Answer C (C.mulVec x) d) (2*d+1+d*perRound m d (RC ()) (PC ())) :=
  drive C (C.mulVec x) K H height scale RC PC reader repair d univ (by simp) x rfl (by
    intro i hi; exact False.elim (hi (mem_univ i)))

def solve (C : Matrix (Fin m) (Fin d) ℚ) (K H : ℚ) (height : 0≤H)
    (scale : 1+(d:ℚ)*H ≤ K) (RC PC : ℕ) (reader : ∀ I, Reader C I H RC) (x : Vec d)
    (repair : ∀ I a, C.mulVec a=C.mulVec x → 0<error I a →
      BoundedWork (Repair C I a K (margin d K)) PC) :
    BoundedWork (Answer C (C.mulVec x) d) (2*d+1+d*perRound m d RC PC) :=
  solveWithLimits C K (fun _ => H) height scale (fun _ => RC) (fun _ => PC) reader x repair

end Multiflow.DoubleClique.SignProtection.Work
