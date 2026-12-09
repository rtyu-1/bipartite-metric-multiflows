import Multiflow.Complexity.Arithmetic.DoubleCliqueSharpPaddingWork

/-! Dispatch a small nonempty terminal part to an integral two-pole backend.
The same graph bound covers both argument orders and the one isolated vertex
used when the small part is a singleton. -/
namespace Multiflow.DoubleClique.SharpArityWork
open AlgorithmArithmeticSparse (Work)
open GeneratorChannels SharpPaddingWork
variable {n m p q k : ℕ}

def rate (N : ℕ) := N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^13

theorem quartic (N : ℕ) : N^4 ≤ rate N :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0<1+Nat.clog 2 N)))

theorem rate_mono {a b : ℕ} (h : a≤b) : rate a≤rate b :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 1))
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 h) 1) _)

abbrev Paid (G : Network n m) (c : Fin G.nE→ℕ) (k C N : ℕ) :=
  {r : Work (Output G c k) // r.ops ≤ C*rate N}

private def widen {G : Network n m} {c : Fin G.nE→ℕ} {A B N : ℕ} (h : A≤B) (x : Paid G c k A N) : Paid G c k B N :=
  ⟨x.val,x.property.trans (Nat.mul_le_mul_right _ h)⟩

private def back {G : Network n m} {D : Padding G p q} (I : Inverse D) (c : Fin G.nE→ℕ) {C N : ℕ}
    (e : G.nE≤N) (v : D.size≤N) (pos : 0<N) (hk : 0<k) (out : Paid D.network c k C N) :
    Paid G c k (C+51) N := by
  refine ⟨SharpPaddingWork.pull I c hk out.val, (pull_ops I c hk out.val).trans ?_⟩
  have square := Nat.pow_le_pow_left e 2
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 5 square) (by omega : 4*D.size+6≤10*N)
  have b := Nat.pow_le_pow_right pos (by decide : 3≤4)
  have t := quartic N
  have one := Nat.pow_pos (n:=4) pos
  rw [Nat.add_mul]
  nlinarith only [a,b,t,one,out.property]

abbrev Requirement := {a b : ℕ} → (H : Network a b) → (Fin H.nE → ℕ) → Prop

abbrev Lift (P : Requirement) := ∀ {a b p q} {H : Network a b} (D : Padding H p q) (c : Fin H.nE→ℕ),
  P H c → P D.network c

abbrev PairSolver (P : Requirement) (k C : ℕ) := ∀ {r : ℕ}, 0<r → (H : Network 2 r) → (b : Fin H.nE→ℕ) →
  P H b → ∀ N : ℕ, inputSize H ≤ N → Paid H b k C N

private def row (P : Requirement) (lift : Lift @P) {k C : ℕ} (solve : PairSolver @P k C)
    (hk : 0<k) (hn : 0<n) (hm : 0<m) (small : n≤2) (G : Network n m) (c : Fin G.nE→ℕ) (ok : P G c)
    (N : ℕ) (room : inputSize G+1≤N) : Paid G c k (C+51) N := by
  by_cases h : n=1
  · subst n
    let D := addLeft G
    have dim : inputSize D.network = inputSize G+1 := by unfold inputSize; change 2+(G.nV+1)+G.nE=_; omega
    have e : G.nE≤N := by unfold inputSize at room; omega
    have v : D.size≤N := by change G.nV+1≤N; unfold inputSize at room; omega
    exact back (singleton G) c e v (by omega) hk (solve hm D.network c (lift D c ok) N (dim ▸ room))
  · obtain rfl : n=2 := by omega
    exact widen (Nat.le_add_right ..) (solve hm G c ok N (by omega))

def solveSmall (P : Requirement) (lift : Lift @P) {k C : ℕ} (solve : PairSolver @P k C)
    (hk : 0<k) (hn : 0<n) (hm : 0<m) (small : min n m≤2)
    (G : Network n m) (c : Fin G.nE→ℕ) (ok : P G c) : Paid G c k (C+51+51) (inputSize G+1) := by
  let N := inputSize G+1
  by_cases h : n≤2
  · exact widen (Nat.le_add_right ..) (row @P lift solve hk hn hm h G c ok N (Nat.le_refl _))
  · let D := swapParts G
    have e : G.nE≤N := by dsimp [N,inputSize]; omega
    have v : D.size≤N := by change G.nV≤N; dsimp [N,inputSize]; omega
    have pos : 0<N := by dsimp [N]; omega
    exact back (exchange G) c e v pos hk
      (row @P lift solve hk hm hn (by omega) D.network c (lift D c ok) N (Nat.le_refl _))

end Multiflow.DoubleClique.SharpArityWork
