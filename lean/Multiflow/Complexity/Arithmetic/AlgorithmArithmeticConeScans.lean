import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticConeGeometry

/-! Bounded scans for a live residue column and the minimum-ratio pivot.
The target enters the second scan only through rational comparisons and
division by positive internally generated weights. -/
namespace Multiflow.Algorithm.ArithmeticCone
variable {p : Nat}

def tableScan (R : Mat p) : List (Fin p × Fin p) → Option (Fin p) × Nat
  | [] => (none,0)
  | (i,j)::xs =>
    if R i j=0 then let tail := tableScan R xs; (tail.1,tail.2+1)
    else (some j,1)

theorem tableScan_spec (R : Mat p) (xs : List (Fin p × Fin p)) :
    (tableScan R xs).2≤xs.length ∧
    match (tableScan R xs).1 with
    | none => ∀ij∈xs,R ij.1 ij.2=0
    | some j => ∃i,R i j≠0 := by
  induction xs with
  | nil => simp [tableScan]
  | cons a xs ih =>
    obtain ⟨i,j⟩ := a
    by_cases eq : R i j=0
    · simp only [tableScan,if_pos eq,List.length_cons,Nat.add_le_add_iff_right]
      refine ⟨ih.1,?_⟩
      cases res : (tableScan R xs).1 with
      | some k => simpa [res] using ih.2
      | none =>
        have h := ih.2
        simp only [res] at h
        intro a ha
        rcases List.mem_cons.mp ha with rfl|mem
        · exact eq
        · exact h _ mem
    · simp [tableScan,eq];exact ⟨i,eq⟩

structure LiveColumn (R : Mat p) where
  val : Fin p
  property : ∃ i,R i val≠0
  work : Nat
  bound : work≤p*p

def scanColumn (R : Mat p) (live : ∃ j i,R i j≠0) : LiveColumn R := by
  let all := (List.finRange p).flatMap fun j=>(List.finRange p).map fun i=>(i,j)
  have len : all.length=p*p := by simp [all,List.length_flatMap]
  let z := tableScan R all
  have checked := tableScan_spec R all
  match e : z.1 with
  | some j => exact ⟨j,by simpa [z,e] using (show (match z.1 with | none=>_ | some j=>∃ i,R i j≠0) from checked.2),
      z.2,checked.1.trans len.le⟩
  | none =>
    exfalso
    have allZero := checked.2
    change (match z.1 with | none=>∀ij∈all,R ij.1 ij.2=0 | some j=>∃i,R i j≠0) at allZero
    rw [e] at allZero
    obtain ⟨j,i,ne⟩ := live
    apply ne
    exact allZero (i,j) (by simp [all])

structure Best (p : Nat) where
  candidate : Option (Fin p × ℚ)
  work : Nat

def best (b : Coords p) (W : Fin p → Nat) : List (Fin p) → Best p
  | [] => ⟨none,0⟩
  | j::xs =>
    let rest := best b W xs
    if W j=0 then ⟨rest.candidate,rest.work+1⟩ else
      let v := b j/(W j:ℚ)
      match rest.candidate with
      | none => ⟨some (j,v),rest.work+2⟩
      | some (i,u) => ⟨if v≤u then some (j,v) else some (i,u),rest.work+3⟩

def Minimal (b : Coords p) (W : Fin p→Nat) (xs : List (Fin p)) : Option (Fin p × ℚ) → Prop
  | none => ∀j∈xs,W j=0
  | some (i,u) => 0<W i ∧ u=b i/(W i:ℚ) ∧ ∀ j∈xs,0<W j → u≤b j/(W j:ℚ)

theorem best_spec (b : Coords p) (W : Fin p→Nat) (xs : List (Fin p)) :
    (best b W xs).work≤3*xs.length ∧ Minimal b W xs (best b W xs).candidate := by
  induction xs with
  | nil => simp [best,Minimal]
  | cons j xs ih =>
    let rest := best b W xs
    have cost : rest.work≤3*xs.length := ih.1
    have old : Minimal b W xs rest.candidate := ih.2
    by_cases zero : W j=0
    · simp only [best,if_pos zero,List.length_cons,Nat.mul_succ]
      change rest.work+1≤_ ∧ Minimal b W (j::xs) rest.candidate
      refine ⟨by omega,?_⟩
      cases eq : rest.candidate with
      | none => rw [eq] at old;exact List.forall_mem_cons.mpr ⟨zero,old⟩
      | some v =>
        obtain ⟨i,u⟩ := v
        rw [eq] at old
        exact ⟨old.1,old.2.1,by simpa [zero] using old.2.2⟩
    · have pos : 0<W j := Nat.pos_of_ne_zero zero
      simp only [best,if_neg zero,List.length_cons,Nat.mul_succ]
      rw [show best b W xs=rest from rfl]
      cases eq : rest.candidate with
      | none =>
        rw [eq] at old
        refine ⟨by dsimp only;omega,pos,rfl,?_⟩
        intro v hv pv
        rcases List.mem_cons.mp hv with rfl|mem
        · rfl
        · have := old v mem;omega
      | some v =>
        obtain ⟨i,u⟩ := v
        rw [eq] at old
        by_cases win : b j/(W j:ℚ)≤u
        · simp only [if_pos win]
          refine ⟨by omega,pos,rfl,?_⟩
          intro k hk active
          rcases List.mem_cons.mp hk with rfl|mem
          · rfl
          · exact win.trans (old.2.2 k mem active)
        · simp only [if_neg win]
          exact ⟨by omega,old.1,old.2.1,by
            intro k hk active
            rcases List.mem_cons.mp hk with rfl|mem
            · exact le_of_not_ge win
            · exact old.2.2 _ mem active⟩

structure Chosen (b : Coords p) (W : Fin p → Nat) where
  val : Fin p
  property : 0<W val ∧ ∀ j,0<W j → b val/(W val:ℚ)≤b j/(W j:ℚ)
  work : Nat
  bound : work≤3*p

def scanPivot (b : Coords p) (W : Fin p → Nat) (live : ∃j,0<W j) : Chosen b W := by
  let r := best b W (List.finRange p)
  have spec := best_spec b W (List.finRange p)
  have ok : Minimal b W (List.finRange p) r.candidate := spec.2
  match eq : r.candidate with
  | none =>
    exfalso
    rw [eq] at ok
    obtain ⟨j,pos⟩ := live
    have zero := ok j (List.mem_finRange j)
    omega
  | some (i,u) =>
    rw [eq] at ok
    refine ⟨i,⟨ok.1,?_⟩,r.work,by simpa [r] using spec.1⟩
    intro j h
    rw [←ok.2.1]
    exact ok.2.2 j (List.mem_finRange _) h

end Multiflow.Algorithm.ArithmeticCone
