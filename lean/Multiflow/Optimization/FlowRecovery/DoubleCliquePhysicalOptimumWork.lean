import Multiflow.Algorithm.Recursion.DoubleCliqueStrongBackendDispatch

/-! An integer-power certificate for the nine-halves bound on an exact
physical rational optimum, for every terminal arity. -/
namespace Multiflow.DoubleClique.StrongBackendDispatch
open GeneratorAssembly Island.EdgePriceQuery
variable {n m : ℕ}

private theorem attained (G : Network n m) (c : Fin G.nE → ℕ) (a : Answer G)
    (ok : a.check c=true) :
    ∃ ps : Counts G, RawPaths.parse G a.paths = some ps ∧
      Optimal G c (interpret a.pathDen ps) ∧ (a.doubled:ℝ)=2*value (interpret a.pathDen ps) := by
  have pass : OutputCheck.check G c a.pathDen a.paths a.dualDen a.lengths = true :=
    (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨ps,parsed,opt,_⟩ := OutputCheck.check_sound G c a.pathDen a.paths a.dualDen a.lengths pass
  exact ⟨ps,parsed,opt,a.value_eq c ok (interpret a.pathDen ps) opt⟩

private theorem square_bound (C s N ops : ℕ) (sp : 0<s) (sN : s≤2*N)
    (bill : ops ≤ C*s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^6+16) :
    ops^2 ≤ 2^23*(C+16)^2*N^9*(1+Nat.clog 2 N)^12 := by
  let l := 1+Nat.clog 2 s
  let L := 1+Nat.clog 2 N
  have lp : 0<l := by dsimp [l]; omega
  have ll : l≤2*L := by
    have upper : s≤2^(Nat.clog 2 N+1) := calc
      s ≤ 2*N := sN
      _ ≤ 2*2^(Nat.clog 2 N) := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1<2) N)
      _ = _ := by rw [pow_succ,Nat.mul_comm]
    have one := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp upper
    dsimp [l,L]; omega
  let W := s^4*(s.sqrt+1)*l^6
  have one : 0<W := Nat.mul_pos (Nat.mul_pos (pow_pos sp _) (Nat.succ_pos _)) (pow_pos lp _)
  have budget : ops ≤ (C+16)*W := calc
    ops ≤ C*W+16 := by simpa only [W,l,Nat.mul_assoc] using bill
    _ ≤ C*W+16*W := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ one) _
    _ = _ := (Nat.add_mul ..).symm
  have root : (s.sqrt+1)^2 ≤ 4*s := by
    have big : 0<s.sqrt := Nat.sqrt_pos.mpr sp
    calc
      _ ≤ (2*s.sqrt)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4*s.sqrt^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.sqrt_le' s)
  calc
    ops^2 ≤ ((C+16)*W)^2 := Nat.pow_le_pow_left budget _
    _ = ((C+16)^2*s^8)*(s.sqrt+1)^2*l^12 := by dsimp only [W]; ring
    _ ≤ ((C+16)^2*s^8)*(4*s)*l^12 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ root)
    _ = (4*(C+16)^2)*s^9*l^12 := by ring
    _ ≤ (4*(C+16)^2)*(2*N)^9*(2*L)^12 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sN 9)) (Nat.pow_le_pow_left ll 12)
    _ = 2^23*(C+16)^2*N^9*L^12 := by ring

theorem optimum_work_sq (G : Network n m) (c : Fin G.nE → ℕ) :
    let N := 2+G.nV+G.nE
    let L := 1+Nat.clog 2 N
    let out := certified G c
    let a := out.value.val
    (∃ ps : Counts G, RawPaths.parse G a.paths = some ps ∧
      Optimal G c (interpret a.pathDen ps) ∧ (a.doubled:ℝ)=2*value (interpret a.pathDen ps)) ∧
      out.ops^2 ≤ 2^23*161000000000000000016^2*N^9*L^12 := by
  let N := 2+G.nV+G.nE
  let s := 3+G.nV+G.nE
  have sp : 0<s := by dsimp [s]; omega
  have sN : s≤2*N := by dsimp [s,N]; omega
  exact ⟨attained G c (certified G c).value.val (certified G c).value.property,
    square_bound 161000000000000000000 s N (certified G c).ops sp sN (solve_work G c)⟩

end Multiflow.DoubleClique.StrongBackendDispatch
