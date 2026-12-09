import Multiflow.Complexity.Arithmetic.DoubleCliqueSharpArityWork
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedSharpInput

/-! Locate the single physical two-pole solver submitted by the sharp arity
driver, and count it by inserting a tick at the backend call. -/
namespace Multiflow.DoubleClique.SharpArityWork
open AlgorithmArithmeticSparse (Work)
open GeneratorChannels SharpPaddingWork
open private row back widen from Multiflow.Complexity.Arithmetic.DoubleCliqueSharpArityWork

structure PairCall where
  right : ℕ
  positive : 0<right
  graph : Network 2 right
  capacity : Fin graph.nE→ℕ

private def rowCall {a b : ℕ} (ha : 0<a) (hb : 0<b) (small : a≤2)
    (G : Network a b) (c : Fin G.nE→ℕ) : PairCall := by
  by_cases h : a=1
  · subst a; exact ⟨b,hb,(addLeft G).network,c⟩
  · obtain rfl : a=2 := by omega
    exact ⟨b,hb,G,c⟩

def selected {a b : ℕ} (ha : 0<a) (hb : 0<b) (small : min a b≤2)
    (G : Network a b) (c : Fin G.nE→ℕ) : PairCall :=
  if left : a≤2 then rowCall ha hb left G c
  else rowCall hb ha (by omega) (swapParts G).network c

theorem selected_view {a b : ℕ} (ha : 0<a) (hb : 0<b) (small : min a b≤2)
    (G : Network a b) (c : Fin G.nE→ℕ) :
    let s := selected ha hb small G c
    RoundedSharpInput.View G c s.graph s.capacity := by
  dsimp only
  by_cases left : a≤2
  · by_cases one : a=1
    · subst a; exact RoundedSharpInput.View.left
    · obtain rfl : a=2 := by omega
      exact RoundedSharpInput.View.direct
  · by_cases one : b=1
    · subst b
      rw [selected,dif_neg left]; exact RoundedSharpInput.View.swappedLeft
    · obtain rfl : b=2 := by omega
      rw [selected,dif_neg left]; exact RoundedSharpInput.View.swapped

def observe {P : Requirement} {k C : ℕ} (solve : PairSolver @P k C) (keep : PairCall→Bool) :
    PairSolver @P k (C+1) :=
  fun {_} hr H d ok N fit =>
    let r := solve hr H d ok N fit
    let tick := if keep ⟨_,hr,H,d⟩ then 1 else 0
    ⟨⟨r.val.value,r.val.ops+tick⟩,by
      have pos : 0<N := by unfold inputSize at fit; omega
      have budget : 1≤rate N := (Nat.one_le_pow _ _ pos).trans (quartic N)
      have one : tick≤1 := by dsimp [tick]; split <;> omega
      exact (Nat.add_le_add r.property (one.trans budget)).trans_eq (by rw [Nat.add_mul,Nat.one_mul])⟩

private def Bump {α : Type} (old new : Work α) (fee : ℕ) : Prop :=
  new.value=old.value ∧ new.ops=old.ops+fee

private theorem pull_bump {a b p q k : ℕ} {G : Network a b} {D : Padding G p q}
    (I : Inverse D) (c : Fin G.nE→ℕ) (hk : 0<k) {x y : Work (Output D.network c k)}
    {fee : ℕ} (chg : Bump x y fee) : Bump (pull I c hk x) (pull I c hk y) fee := by
  obtain ⟨v,o⟩ := chg
  cases x; cases y; dsimp only at v o; subst_vars
  refine ⟨rfl,?_⟩
  dsimp only [pull]
  omega

private theorem row_bump {a b k C : ℕ} (P : Requirement) (lift : Lift @P) (solve : PairSolver @P k C)
    (keep : PairCall→Bool) (hk : 0<k) (ha : 0<a) (hb : 0<b) (small : a≤2)
    (G : Network a b) (c : Fin G.nE→ℕ) (ok : P G c) (N : ℕ) (room : inputSize G+1≤N) :
    Bump (row @P lift solve hk ha hb small G c ok N room).val
      (row @P lift (observe solve keep) hk ha hb small G c ok N room).val
      (if keep (rowCall ha hb small G c) then 1 else 0) := by
  by_cases one : a=1
  · subst a
    change Bump _ _ (if keep ⟨b,hb,(addLeft G).network,c⟩ then 1 else 0)
    apply pull_bump _ _ hk
    exact ⟨rfl,rfl⟩
  · obtain rfl : a=2 := by omega
    exact ⟨rfl,rfl⟩

/-- The actual arity dispatcher calls its recorded two-pole input once, with
the original capacities, and charges no tick for any other input. -/
theorem solveSmall_tick {a b k C : ℕ} (P : Requirement) (lift : Lift @P) (solve : PairSolver @P k C)
    (keep : PairCall→Bool) (hk : 0<k) (ha : 0<a) (hb : 0<b) (small : min a b≤2)
    (G : Network a b) (c : Fin G.nE→ℕ) (ok : P G c) :
    let real := (solveSmall @P lift solve hk ha hb small G c ok).val
    let marked := (solveSmall @P lift (observe solve keep) hk ha hb small G c ok).val
    marked.value=real.value ∧ marked.ops=real.ops+(if keep (selected ha hb small G c) then 1 else 0) := by
  dsimp only
  by_cases left : a≤2
  · simp only [solveSmall,selected,dif_pos left,widen]
    exact row_bump @P lift solve keep hk ha hb left G c ok _ le_rfl
  · simp only [solveSmall,selected,dif_neg left,back]
    apply pull_bump _ _ hk
    exact row_bump @P lift solve keep hk hb ha (by omega) (swapParts G).network c (lift _ _ ok) _ le_rfl

end Multiflow.DoubleClique.SharpArityWork
