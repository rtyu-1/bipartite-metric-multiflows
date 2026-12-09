import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerColorPackets

/-! Simultaneously count the total uses and both color shares through a
physical corner recovery.  The same matching and the same output paths
satisfy all three counts on every retained edge. -/
namespace Multiflow.DoubleClique.Island.CornerColorLedger
open CornerPackets Sewing
open private partition_sum from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ} {G H : Network n m}

def charge (p : Route G) (j : Fin G.nE) : Option Bool → ℕ
  | none => hit p j
  | some b => if terminalBlue p.src=b then hit p j else 0

def total {A : Type*} (ps : List A) (f : A→ℕ) := (ps.map f).sum

@[simp] theorem total_nil {A : Type*} (f : A→ℕ) : total [] f=0 := rfl
@[simp] theorem total_cons {A : Type*} (p : A) (ps : List A) (f : A→ℕ) :
    total (p::ps) f=f p+total ps f := rfl
@[simp] theorem total_append {A : Type*} (xs ys : List A) (f : A→ℕ) :
    total (xs++ys) f=total xs f+total ys f := by simp [total]

theorem total_hit (ps : List (Route G)) (j : Fin G.nE) : total ps (hit · j)=bill ps j := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [total_cons,ih,←count_route]
    simp [bill]

theorem total_zero {A : Type*} (ps : List A) (f : A→ℕ) (h : ∀ p∈ps,f p=0) : total ps f=0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [total_cons,h p List.mem_cons_self,ih (fun q mem => h q (.tail _ mem)),Nat.zero_add]

section Matching
variable {A B I : Type*} (inRow : A→I→ℕ) (outRow : B→I→ℕ)
    (scoreA : A→ℕ) (scoreB : B→ℕ) (extra : I→ℕ)

private theorem singles (ps : List A)
    (step : ∀ p∈ps,∃ qs : List B,(∀ i,total qs (outRow · i)≤ inRow p i) ∧ scoreA p≤total qs scoreB) :
    ∃ qs : List B,(∀ i,total qs (outRow · i)≤total ps (inRow · i)) ∧ total ps scoreA≤total qs scoreB := by
  induction ps with
  | nil => exact ⟨[],fun _ => le_rfl,le_rfl⟩
  | cons p ps ih =>
    obtain ⟨a,bound,reward⟩ := step p List.mem_cons_self
    obtain ⟨b,tail,rest⟩ := ih (fun q mem => step q (.tail _ mem))
    exact ⟨a++b,fun i => by simpa using Nat.add_le_add (bound i) (tail i),
      by simpa using Nat.add_le_add reward rest⟩

private theorem pairs (ps rs : List A) (len : ps.length=rs.length)
    (step : ∀ p∈ps,∀ q∈rs,∃ qs : List B,
      (∀ i,total qs (outRow · i)≤ inRow p i+inRow q i+extra i) ∧
      scoreA p+scoreA q≤total qs scoreB+2) :
    ∃ qs : List B,(∀ i,total qs (outRow · i)≤total ps (inRow · i)+total rs (inRow · i)+ps.length*extra i) ∧
      total ps scoreA+total rs scoreA≤total qs scoreB+2*ps.length := by
  induction ps generalizing rs with
  | nil => obtain rfl := List.length_eq_zero_iff.mp len.symm; exact ⟨[],by simp,by simp⟩
  | cons p ps ih =>
    cases rs with
    | nil => simp at len
    | cons q rs =>
      obtain ⟨a,bound,reward⟩ := step p List.mem_cons_self q List.mem_cons_self
      obtain ⟨b,tail,rest⟩ := ih rs (by simpa using len) (fun u hu v hv => step u (.tail _ hu) v (.tail _ hv))
      refine ⟨a++b,fun i => ?_,?_⟩
      · have := Nat.add_le_add (bound i) (tail i)
        simp only [total_append,total_cons,List.length_cons,Nat.succ_mul]
        omega
      · simp only [total_append,total_cons,List.length_cons]; omega

private theorem split_total (ps : List A) (uses : A→Bool→Bool) (f : A→ℕ)
    (ex : ∀ p∈ps,uses p false=true → uses p true=false) :
    total ps f=total (ps.filter (fun p => !uses p false && !uses p true)) f+
      total (ps.filter (fun p => uses p false)) f+total (ps.filter (fun p => uses p true)) f := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := ih (fun q mem => ex q (.tail _ mem))
    have dis := ex p List.mem_cons_self
    cases l : uses p false <;> cases r : uses p true <;>
      simp_all [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Zip the two active lists and add all untouched paths. One marriage of
path copies controls every coordinate in the ledger. -/
theorem reconcile (ps : List A) (uses : A→Bool→Bool) (k : ℕ)
    (ex : ∀ p∈ps,uses p false=true → uses p true=false)
    (len : ∀ b,(ps.filter fun p => uses p b).length=k)
    (plain : ∀ p∈ps,uses p false=false → uses p true=false →
      ∃ qs : List B,(∀ i,total qs (outRow · i)≤ inRow p i) ∧ scoreA p≤total qs scoreB)
    (pair : ∀ p∈ps,uses p false=true → ∀ q∈ps,uses q true=true →
      ∃ qs : List B,(∀ i,total qs (outRow · i)≤ inRow p i+inRow q i+extra i) ∧
        scoreA p+scoreA q≤total qs scoreB+2) :
    ∃ qs : List B,(∀ i,total qs (outRow · i)≤total ps (inRow · i)+k*extra i) ∧
      total ps scoreA≤total qs scoreB+2*k := by
  let plainPs := ps.filter (fun p => !uses p false && !uses p true)
  let left := ps.filter (fun p => uses p false)
  let right := ps.filter (fun p => uses p true)
  have parts (f : A→ℕ) : total ps f=total plainPs f+total left f+total right f := split_total _ _ _ ex
  obtain ⟨a,boundA,rewardA⟩ := singles inRow outRow scoreA scoreB plainPs (by
    intro p mem
    obtain ⟨inside,h⟩ := List.mem_filter.mp mem
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    exact plain p inside h.1 h.2)
  obtain ⟨b,boundB,rewardB⟩ := pairs inRow outRow scoreA scoreB extra left right
    ((len false).trans (len true).symm) (by
      intro p mp q mq
      obtain ⟨inside,hit⟩ := List.mem_filter.mp mp
      obtain ⟨inq,used⟩ := List.mem_filter.mp mq
      exact pair p inside hit q inq used)
  have lk : left.length=k := len false
  refine ⟨a++b,fun i => ?_,?_⟩
  · have A := boundA i
    have B := boundB i
    rw [lk] at B
    rw [total_append,parts]
    omega
  · rw [total_append,parts,←lk]; omega
end Matching

end Multiflow.DoubleClique.Island.CornerColorLedger
