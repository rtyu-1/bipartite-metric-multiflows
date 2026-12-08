import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalBudgetCertificate
import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-! Materialize the canonical bank capacities once. Short-circuiting
physical scans return their work and distinguish a parity rejection from
a bank solve. Proofs identify the measured arrays with the canonical ones. -/
namespace Karzanov.DoubleClique.CanonicalCuts.ColorTable
open Island OptimizedPricing.SparseNewton.Prepared AlgorithmArithmeticSparse
open private rootBlue rootBlue_iff neighborBlue from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalColorTable
variable {n m : ℕ}

private def anyRead {α : Type} (test : α→Bool) : List α→Work Bool
  | [] => ⟨false,0⟩
  | i::xs => if test i then ⟨true,1⟩ else let tail := anyRead test xs;⟨tail.value,tail.ops+1⟩

private theorem any_spec {α : Type} (test : α→Bool) (xs : List α) :
    (anyRead test xs).value=xs.any test ∧ (anyRead test xs).ops≤xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i xs ih =>
    cases h : test i <;> simp [anyRead,h,ih.1] <;> omega

private def allRead {α : Type} (test : α→Work Bool) : List α→Work Bool
  | [] => ⟨true,0⟩
  | i::xs => let v := test i
             if v.value then let tail := allRead test xs;⟨tail.value,v.ops+1+tail.ops⟩ else ⟨false,v.ops+1⟩

private theorem all_spec {α : Type} (test : α→Work Bool) (xs : List α) {b : ℕ} (max : ∀i,(test i).ops≤b) :
    (allRead test xs).value=xs.all (fun i => (test i).value) ∧ (allRead test xs).ops≤xs.length*(b+1) := by
  induction xs with
  | nil => simp [allRead]
  | cons i xs ih =>
    have localBound := max i
    cases h : (test i).value <;> simp [allRead,h,ih.1,Nat.succ_mul] <;> omega

structure Prepared (G : Network n m) where
  capacity : Bool→Fin G.nE→ℕ
  parity : Bool
  same : capacity=budgets G
  tested : parity=evenTest G capacity

/-- Charge every tested physical edge in the neighborhood search and
every visited ordinary vertex's two degree sums. The same bank arrays
are passed to the solver after parity accepts. -/
def prepare (G : Network n m) : Work (Prepared G) := by
  let own := ownerTable G
  let blue (v : Fin G.nV) : Bool := match own.value[v.val] with
    | some (.inr _) => true
    | _ => false
  have isBlue (v) : blue v=rootBlue G v := by
    apply Bool.eq_iff_iff.mpr
    rw [rootBlue_iff]
    cases h : own.value[v.val] with
    | none => simp [blue,h];exact fun b eq => (owner_none G v).mp h ⟨_,eq.symm⟩
    | some t =>
      have eq := (owner_some G v t).mp h
      cases t with
      | inr b => simp [blue,h];exact ⟨b,eq.symm⟩
      | inl i =>
        simp [blue,h];intro b bad
        exact Sum.noConfusion (G.terminal_injective (eq.trans bad))
  let edges := List.finRange G.nE
  let side (v : Fin G.nV) : Work Bool :=
    match blue v with
    | true => ⟨true,1⟩
    | false =>
      let test (e : Fin G.nE) : Bool := (decide (v=(G.edge e).1) && blue (G.edge e).2) ||
        (decide (v=(G.edge e).2) && blue (G.edge e).1)
      let scan := anyRead test edges
      (⟨scan.value,1+8*scan.ops⟩ : Work Bool)
  let sides := Vector.ofFn side
  have flag (v : Fin G.nV) : sides[v.val].value=(colors G)[v.val] := by
    simp only [sides,Vector.getElem_ofFn,colors,Fin.eta]
    cases h : blue v with
    | false =>
      simp only [side,h,true_and,(isBlue v).symm,Bool.false_or]
      rw [(any_spec _ _).1]
      simp only [neighborBlue,isBlue,edges]
    | true => simp [side,h,(isBlue v).symm]
  let red := Vector.ofFn (fun e : Fin G.nE => slot sides[(G.edge e).1.val].value sides[(G.edge e).2.val].value false)
  let d (b : Bool) (e : Fin G.nE) := if b then 2-red[e.val] else red[e.val]
  have same : d=budgets G := by
    funext b e
    simp only [d,budgets,red,Vector.getElem_ofFn,Fin.eta,flag]
  let test (v : Fin G.nV) : Work Bool :=
    if own.value[v.val].isSome then ⟨true,1⟩
    else ⟨decide (Even (degree G (d false) v)) && decide (Even (degree G (d true) v)),16*G.nE+4⟩
  have vbound (v) : (test v).ops≤16*G.nE+4 := by dsimp only [test];split <;> simp
  let run := allRead test (List.finRange G.nV)
  have result := all_spec test (List.finRange G.nV) vbound
  have parity : run.value=evenTest G d := by
    rw [show run.value=_ from result.1]
    unfold evenTest
    congr 1
    funext v
    have eq : (own.value[v.val].isSome)= !(decide (∀t,v≠G.terminal t)) := by
      cases h : own.value[v.val] with
      | none =>
        have ord : ∀t,v≠G.terminal t := fun t eq => (owner_none G v).mp h ⟨t,eq.symm⟩
        simp [ord]
      | some t =>
        have no : ¬∀s,v≠G.terminal s := fun f => f t ((owner_some G v t).mp h).symm
        rw [decide_eq_false no];rfl
    simp only [test,eq];cases (decide (∀t,v≠G.terminal t)) <;> rfl
  exact ⟨⟨d,run.value,same,parity⟩,own.ops+(∑ v : Fin G.nV,sides[v.val].ops)+
    8*G.nE+3*G.nV+run.ops+2⟩

theorem prepare_bound (G : Network n m) : (prepare G).ops≤
    G.nV*(n+m)+G.nV*(1+8*G.nE)+8*G.nE+3*G.nV+G.nV*(16*G.nE+5)+2 := by
  unfold prepare
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    apply Nat.add_le_add (owner_table_ops G)
    calc
      _ ≤ ∑ _v : Fin G.nV,(1+8*G.nE) := Finset.sum_le_sum (fun v _ => by
        simp only [Vector.getElem_ofFn,Fin.eta]
        split
        · simp
        · exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 ((any_spec _ _).2.trans_eq List.length_finRange)) 1)
      _ = _ := by simp
  · have C (test : Fin G.nV→Work Bool) (max : ∀v,(test v).ops≤16*G.nE+4) :
        (allRead test (List.finRange G.nV)).ops≤G.nV*(16*G.nE+5) := by
      simpa only [List.length_finRange] using (all_spec test (List.finRange G.nV) max).2
    apply C
    intro v
    split <;> simp

end Karzanov.DoubleClique.CanonicalCuts.ColorTable
