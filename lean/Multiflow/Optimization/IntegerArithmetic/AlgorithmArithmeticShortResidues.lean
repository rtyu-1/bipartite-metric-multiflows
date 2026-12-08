import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticConePivot

/-! Short quotient representatives under a containing-cone ray exchange.
The nonpivot division is exact in the field. Only the final canonical
reduction uses Euclidean division, on inputs bounded by the old index. -/
namespace Multiflow.Algorithm.ArithmeticCone.ShortResidues
open Matrix Finset ArithmeticDivision
open private restore restore_work from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionSigned
variable {m : ℕ}
abbrev IV (m : ℕ) := Fin m → ℤ

private def nz {D : ℕ} (pos : 0<D) : (D:ℤ)≠0 := by exact_mod_cast pos.ne'

/-- Arithmetic on the integer representation of an exact field quotient. -/
def exactQuot (a : ℤ) (D : ℕ) (_exact : (D:ℤ)∣a) : ℤ := a/(D:ℤ)

theorem exactQuot_field (a : ℤ) (D : ℕ) (pos : 0<D) (ok : (D:ℤ)∣a) :
    (exactQuot a D ok : ℚ) = (a:ℚ)/(D:ℚ) := by
  obtain ⟨z,hz⟩ := ok
  apply (eq_div_iff (by exact_mod_cast pos.ne' : (D:ℚ)≠0)).2
  rw [show exactQuot a D _ = z by simp [exactQuot,hz,Int.mul_ediv_cancel_left _ (nz pos)]]
  exact_mod_cast (mul_comm z (D:ℤ)).trans hz.symm

private def numer (D : ℕ) (i : Fin m) (W : Fin m → ℕ) (R : IV m) (j : Fin m) : ℤ :=
  if j=i then (D:ℤ)*R i else (W i:ℤ)*R j-(W j:ℤ)*R i

private theorem zero_col (A : Mat m) (a x : IV m) (i : Fin m) (zero : x i=0) :
    (A.updateCol i a) *ᵥ x = A *ᵥ x := by
  funext r
  simp only [Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  by_cases h : j=i
  · subst j; simp [zero]
  · rw [Matrix.updateCol_ne h]

private theorem numer_image (A : Mat m) (a : IV m) (D : ℕ) (W : Fin m → ℕ) (i : Fin m)
    (R v : IV m) (dir : A *ᵥ (fun j => (W j:ℤ))=(D:ℤ) • a)
    (lift : A *ᵥ R=(D:ℤ) • v) :
    (A.updateCol i a) *ᵥ numer D i W R = (D:ℤ) • ((W i:ℤ) • v) := by
  let U : IV m := (W i:ℤ) • R - R i • (fun j => (W j:ℤ))
  let t : IV m := Pi.single i ((D:ℤ)*R i)
  have z : U i=0 := by simp [U,mul_comm]
  have rewrite : numer D i W R = U+t := by
    funext j
    by_cases h : j=i
    · subst j; simp [numer,z,t]
    · simp [numer,h,U,t,Pi.single_eq_of_ne h,mul_comm]
  rw [rewrite,mulVec_add,zero_col _ _ _ _ z]
  have single : (A.updateCol i a) *ᵥ t = ((D:ℤ)*R i) • a := by
    funext r
    simp [t,Matrix.mulVec,dotProduct,Pi.single_apply]
    ring
  rw [single]
  dsimp only [U]
  rw [mulVec_sub,mulVec_smul,mulVec_smul,dir,lift]
  funext r
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Integral numerator vector in the exchanged basis. Its entries before
shortening are the scaled inverse applied to the given ambient lift. -/
theorem integral (A : Mat m) (a : IV m) (D : ℕ) (pos : 0<D) (W : Fin m → ℕ)
    (i : Fin m) (live : 0<W i) (T : Mat m)
    (left : T*(A.updateCol i a)=(W i:ℤ) • 1) (R v : IV m)
    (dir : A *ᵥ (fun j => (W j:ℤ))=(D:ℤ) • a) (lift : A *ᵥ R=(D:ℤ) • v) :
    (T *ᵥ v) i = R i ∧ ∀ j, j≠i →
      (W i:ℤ)*R j-(W j:ℤ)*R i=(D:ℤ)*(T *ᵥ v) j := by
  have eq := congrArg T.mulVec (numer_image A a D W i R v dir lift)
  rw [mulVec_mulVec,left,smul_mulVec_assoc,one_mulVec,mulVec_smul,mulVec_smul] at eq
  have coord (j : Fin m) : numer D i W R j = (D:ℤ)*(T *ᵥ v) j := by
    have atj := congrFun eq j
    change (W i:ℤ)*numer D i W R j = (D:ℤ)*((W i:ℤ)*(T *ᵥ v) j) at atj
    rw [mul_left_comm] at atj
    exact mul_left_cancel₀ (nz live) atj
  refine ⟨mul_left_cancel₀ (nz pos) (by simpa [numer] using (coord i).symm),?_⟩
  intro j ne
  simpa [numer,ne] using coord j

/-- The scaled adjugate supplies the integral inverse on every admissible
ray exchange, including directions from a short quotient representative. -/
theorem inverse_exists (f : Frame m) (a : IV m) (W : Fin m → ℕ) (i : Fin m)
    (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a) :
    ∃ T : Mat m, T*(f.A.updateCol i a)=(W i:ℤ) • 1 ∧
      (f.A.updateCol i a)*T=(W i:ℤ) • 1 := by
  let B := f.A.updateCol i a
  have determinant := pivot_determinant f.A W i f.d a (fun r => (congrFun dir r).symm)
  have orientation : f.s*B.det=(W i:ℤ) := by
    apply mul_left_cancel₀ (nz f.positive)
    calc
      (f.d:ℤ)*(f.s*B.det)=f.s*((f.d:ℤ)*B.det) := by ring
      _ = f.s*((W i:ℤ)*f.A.det) := congrArg (f.s*·) determinant
      _ = (f.s*f.A.det)*(W i:ℤ) := by ring
      _ = _ := by rw [f.determinant]
  exact ⟨f.s • B.adjugate,by rw [Matrix.smul_mul,B.adjugate_mul,smul_smul,orientation],
    by rw [Matrix.mul_smul,B.mul_adjugate,smul_smul,orientation]⟩

def Divisible (D : ℕ) (i : Fin m) (W : Fin m → ℕ) (R : IV m) : Prop :=
  ∀ j, j≠i → (D:ℤ)∣ (W i:ℤ)*R j-(W j:ℤ)*R i

def coordinate (D : ℕ) (i : Fin m) (W : Fin m → ℕ) (R : IV m) (h : Divisible D i W R)
    (j : Fin m) : ℤ :=
  if eq : j=i then R i else exactQuot ((W i:ℤ)*R j-(W j:ℤ)*R i) D (h j eq)

/-- Apply one comparison and at most four exact arithmetic operations to
form a numerator, then run the signed binary reduction at the new index. -/
def cell (D : ℕ) (i : Fin m) (W : Fin m → ℕ) (R : IV m) (h : Divisible D i W R)
    (j : Fin m) : Value :=
  let r := signed (coordinate D i W R h j) (W i:ℤ)
  ⟨r.rem,r.work + if j=i then 1 else 5⟩

def update (D : ℕ) (i : Fin m) (W : Fin m → ℕ) (R : IV m) (h : Divisible D i W R) :=
  Vector.ofFn fun j => cell D i W R h j

theorem divisible_of_lift (f : Frame m) (a : IV m) (W : Fin m → ℕ) (i : Fin m)
    (live : 0<W i) (R v : IV m) (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a)
    (lift : f.A *ᵥ R=(f.d:ℤ) • v) : Divisible f.d i W R := by
  obtain ⟨T,left,_⟩ := inverse_exists f a W i dir
  have ints := integral f.A a f.d f.positive W i live T left R v dir lift
  exact fun j ne => ⟨_,ints.2 j ne⟩

theorem cell_spec (D : ℕ) (i : Fin m) (W : Fin m → ℕ) (R : IV m) (h : Divisible D i W R)
    (j : Fin m) : ((update D i W R h)[j]).value = coordinate D i W R h j % (W i:ℤ) := by
  simp [update,cell,signed_spec]

/-- Reducing by the new modulus changes a lift by an element of the new
column lattice. In particular all prefix subgroups containing that lattice
are unaltered by the shortening. -/
theorem same_coset (f : Frame m) (a : IV m) (W : Fin m → ℕ) (i : Fin m)
    (live : 0<W i) (R v : IV m) (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a)
    (lift : f.A *ᵥ R=(f.d:ℤ) • v) (h : Divisible f.d i W R) :
    let B := f.A.updateCol i a
    let S := fun j : Fin m => ((update f.d i W R h)[j]).value
    (∀ j,0≤S j ∧ S j<(W i:ℤ)) ∧ ∃ v' k : IV m, B *ᵥ S=(W i:ℤ) • v' ∧ v'+B *ᵥ k=v := by
  obtain ⟨T,left,right⟩ := inverse_exists f a W i dir
  obtain ⟨pivot,other⟩ := integral f.A a f.d f.positive W i live T left R v dir lift
  let B := f.A.updateCol i a
  let k : IV m := fun j => (T *ᵥ v) j / (W i:ℤ)
  let S : IV m := fun j => ((update f.d i W R h)[j]).value
  have eq (j : Fin m) : coordinate f.d i W R h j=(T *ᵥ v) j := by
    by_cases e : j=i
    · subst j; simp [coordinate,pivot]
    · simp [coordinate,e,exactQuot,other j e,Int.mul_ediv_cancel_left _ (nz f.positive)]
  have sm (j : Fin m) : S j=(T *ᵥ v) j%(W i:ℤ) := (cell_spec ..).trans (congrArg (·%(W i:ℤ)) (eq j))
  have res : S=T *ᵥ v - (W i:ℤ) • k := by
    funext j
    rw [sm,Int.emod_def]
    rfl
  have short (j : Fin m) : 0≤S j ∧ S j<(W i:ℤ) := by
    rw [sm j]
    exact ⟨Int.emod_nonneg _ (nz live), Int.emod_lt_of_pos _ (by exact_mod_cast live)⟩
  refine ⟨short,
    v-B *ᵥ k,k,?_,sub_add_cancel ..⟩
  change B *ᵥ S=_
  rw [res,mulVec_sub,mulVec_smul,mulVec_mulVec,right,smul_mulVec_assoc,one_mulVec,smul_sub]

/-- The binary search depth depends on the numerator/divisor ratio. -/
theorem signed_ratio (a : ℤ) (g k : ℕ) (positive : 0<g) (small : a.natAbs<2^k*g) :
    (signed a (g:ℤ)).work ≤ 14+6*k := by
  have bound := positive_work k (magnitude a) g positive (magnitude_eq a ▸ small)
  have nat : (natural (magnitude a) g).work ≤ 2+6*k := by
    simp only [natural,dif_pos positive]
    omega
  have hz := restore_work a g (natural (magnitude a) g)
  simp only [signed,if_neg (nz positive),if_pos (Int.natCast_nonneg _),magnitude_eq (g:ℤ),
    Int.natAbs_natCast]
  omega

def dropBits (D g : ℕ) := Nat.log 2 D - Nat.log 2 g

private theorem ratio (D g : ℕ) (hg : 0<g) (le : g≤D) :
    D < 2^(1+dropBits D g)*g := by
  have order := Nat.log_mono_right (b:=2) le
  calc
    D < 2^(Nat.log 2 D+1) := Nat.lt_pow_succ_log_self (by decide) _
    _ = 2^(1+dropBits D g)*2^(Nat.log 2 g) := by
      rw [←pow_add]; congr 1; dsimp [dropBits]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hg.ne')

private theorem short_coord (D : ℕ) (pos : 0<D) (i : Fin m) (W : Fin m → ℕ) (R : IV m)
    (h : Divisible D i W R) (short : ∀ j, 0≤R j ∧ R j<(D:ℤ)) (wbound : ∀ j,W j≤D)
    (j : Fin m) : (coordinate D i W R h j).natAbs ≤ D := by
  have bound (a b : Fin m) : 0≤(W a:ℤ)*R b ∧ (W a:ℤ)*R b≤(D:ℤ)*D :=
    ⟨mul_nonneg (Int.natCast_nonneg _) (short b).1,
      mul_le_mul (by exact_mod_cast wbound a) (short b).2.le (short b).1 (Int.natCast_nonneg _)⟩
  have z : |coordinate D i W R h j|≤(D:ℤ) := by
    by_cases eq : j=i
    · subst j; simpa [coordinate,abs_of_nonneg (short i).1] using (short i).2.le
    · obtain ⟨t,ht⟩ := h j eq
      have co : coordinate D i W R h j=t := by
        simp [coordinate,eq,exactQuot,ht,Int.mul_ediv_cancel_left _ (nz pos)]
      rw [co,abs_le]
      have small := bound i j
      have large := bound j i
      have dp : (0:ℤ)<D := by exact_mod_cast pos
      constructor
      · apply (mul_le_mul_left dp).mp
        rw [mul_neg,←ht]
        omega
      · apply (mul_le_mul_left dp).mp
        rw [←ht]
        omega
  simpa only [←Int.natCast_natAbs,Int.ofNat_le] using z

def work (z : Vector Value m) := ∑ j : Fin m,z[j].work

theorem update_work (D : ℕ) (pos : 0<D) (i : Fin m) (W : Fin m → ℕ) (R : IV m)
    (h : Divisible D i W R) (short : ∀ j,0≤R j ∧ R j<(D:ℤ))
    (live : 0<W i) (wbound : ∀ j,W j≤D) :
    work (update D i W R h) ≤ m*(25+6*dropBits D (W i)) := by
  have cap (j : Fin m) : (cell D i W R h j).work ≤ 25+6*dropBits D (W i) := by
    have k := (short_coord D pos i W R h short wbound j).trans_lt (ratio D (W i) live (wbound i))
    have t := signed_ratio (coordinate D i W R h j) (W i) _ live k
    simp only [cell]
    split <;> omega
  simpa [work,update] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => cap j)

private def removedNumer (D : ℕ) (i : Fin m) (W : Fin m → ℕ) (j : Fin m) : ℤ :=
  if j=i then D else -(W j:ℤ)

/-- Cheap numerator and reduction for the old basis column displaced by
the pivot. No dependent quotient computation is required for this entry. -/
def removed (D : ℕ) (i : Fin m) (W : Fin m → ℕ) : Vector Value m :=
  Vector.ofFn fun j =>
    let d := signed (removedNumer D i W j) (W i:ℤ)
    ⟨d.rem,d.work + 2⟩

theorem removed_work (D : ℕ) (i : Fin m) (W : Fin m → ℕ) (live : 0<W i) (small : ∀ j,W j≤D) :
    work (removed D i W) ≤ m*(22+6*dropBits D (W i)) := by
  have cap (j : Fin m) : (removedNumer D i W j).natAbs ≤ D := by
    by_cases h : j=i <;> simp [removedNumer,h,small]
  have each (j : Fin m) : (removed D i W)[j].work ≤ 22+6*dropBits D (W i) := by
    have h := signed_ratio _ _ _ live ((cap j).trans_lt (ratio D (W i) live (small i)))
    simp only [removed,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta]
    omega
  simpa only [work,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)

theorem removed_same_coset (f : Frame m) (a : IV m) (W : Fin m → ℕ) (i : Fin m) (live : 0<W i)
    (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a) :
    let B := f.A.updateCol i a
    let S := fun j : Fin m => (removed f.d i W)[j].value
    (∀ j,0≤S j ∧ S j<(W i:ℤ)) ∧ ∃ v' k : IV m, B *ᵥ S=(W i:ℤ) • v' ∧ v'+B *ᵥ k=f.A.col i := by
  let R : IV m := Pi.single i (f.d:ℤ)
  have lift : f.A *ᵥ R = (f.d:ℤ) • f.A.col i := by
    funext r
    simp [R,Matrix.mulVec,dotProduct,Pi.single_apply,Matrix.col]
    ring
  let h := divisible_of_lift f a W i live R (f.A.col i) dir lift
  have same (j : Fin m) : ((update f.d i W R h)[j]).value = (removed f.d i W)[j].value := by
    rw [cell_spec]
    simp only [removed,Fin.getElem_fin,Vector.getElem_ofFn,(signed_spec ..).2]
    apply congrArg (· % (W i:ℤ))
    by_cases eq : j=i
    · subst j; simp [R,coordinate,removedNumer]
    · have ident : (W i:ℤ)*R j-(W j:ℤ)*R i = (f.d:ℤ)*(-(W j:ℤ)) := by
        simp [R,Pi.single_eq_of_ne eq,mul_comm]
      simp only [coordinate,dif_neg eq,removedNumer,if_neg eq,exactQuot,ident,
        Int.mul_ediv_cancel_left _ (nz f.positive)]
  have q := same_coset f a W i live R (f.A.col i) dir lift h
  simpa only [same] using q

/-- One physical pivot applied to an ordered batch of short representatives.
The table shares every computed cell between values and operation counts. -/
structure Batch (m : ℕ) where
  D : ℕ
  positive : 0<D
  pivot : Fin m
  W : Fin m → ℕ
  live : 0<W pivot
  small : ∀ j, W j≤D
  count : ℕ
  R : Fin count → IV m
  short : ∀ t j, 0≤R t j ∧ R t j<(D:ℤ)
  exact : ∀ t, Divisible D pivot W (R t)

def Batch.index (b : Batch m) := b.W b.pivot

def Batch.run (b : Batch m) : Vector (Vector Value m) b.count :=
  Vector.ofFn fun t => update b.D b.pivot b.W (b.R t) (b.exact t)

def Batch.ops (b : Batch m) : ℕ :=
  let tab := b.run
  ∑ t : Fin b.count, work tab[t]

theorem Batch.ops_le (b : Batch m) :
    b.ops ≤ b.count*m*(25+6*dropBits b.D b.index) := by
  have per := Finset.sum_le_sum (s:=Finset.univ) (fun t _ =>
    update_work b.D b.positive b.pivot b.W (b.R t) (b.exact t) (b.short t) b.live b.small)
  simpa [Batch.ops,Batch.run,Batch.index,Nat.mul_assoc] using per

/-- Adjacent batches share the determinant of their common basis. -/
def Linked : ℕ → List (Batch m) → Prop
  | _,[] => True
  | D,b::bs => b.D=D ∧ Linked b.index bs

def finalIndex (D : ℕ) : List (Batch m) → ℕ
  | [] => D
  | b::bs => finalIndex b.index bs

theorem telescope (D : ℕ) (bs : List (Batch m)) (chain : Linked D bs) :
    (bs.map fun b => dropBits b.D b.index).sum + Nat.log 2 (finalIndex D bs) = Nat.log 2 D := by
  induction bs generalizing D with
  | nil => simp [finalIndex]
  | cons b bs ih =>
    obtain ⟨rfl,rest⟩ := chain
    have lower := Nat.log_mono_right (b:=2) (b.small b.pivot)
    have tail := ih b.index rest
    dsimp only [List.map_cons,List.sum_cons,finalIndex,dropBits,Batch.index] at *
    omega

theorem all_batches_work (D : ℕ) (bs : List (Batch m)) (chain : Linked D bs) (B : ℕ)
    (size : ∀ b∈bs,b.count≤B) :
    (bs.map Batch.ops).sum ≤ B*m*(25*bs.length+6*(Nat.log 2 D - Nat.log 2 (finalIndex D bs))) := by
  have each : (bs.map Batch.ops).sum ≤ B*m*(25*bs.length+6*(bs.map fun b => dropBits b.D b.index).sum) := by
    clear chain
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have h := b.ops_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m (size b (by simp))))
      have t := ih (fun a ha => size a (List.mem_cons_of_mem _ ha))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      apply (Nat.add_le_add h t).trans_eq
      ring
  have log := telescope D bs chain
  rwa [show Nat.log 2 D - Nat.log 2 (finalIndex D bs) =
    (bs.map fun b => dropBits b.D b.index).sum by omega]

theorem dropBits_le_log_ratio (D g : ℕ) (hg : 0<g) (le : g≤D) :
    dropBits D g ≤ Nat.log 2 (D/g)+1 := by
  have lg := Nat.log_mono_right (b:=2) le
  cases n : dropBits D g with
  | zero => omega
  | succ k =>
    have h : k+(Nat.log 2 g+1)=Nat.log 2 D := by dsimp [dropBits] at n; omega
    have b : 2^k*g≤D := calc
      _ ≤ 2^k*2^(Nat.log 2 g+1) :=
        Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1<2) g).le
      _ = 2^(Nat.log 2 D) := by rw [←pow_add,h]
      _ ≤ D := Nat.pow_log_le_self _ (by omega)
    have q := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.le_div_iff_mul_le hg).2 b)
    omega

/-- Replacing a lift by the shortened lift preserves every prefix group
that has already adjoined the new basis lattice. -/
theorem adjoin_eq (B : Mat m) (H : AddSubgroup (IV m)) (contains : ∀ k, B *ᵥ k ∈ H)
    (x y k : IV m) (eq : y + B *ᵥ k = x) :
    H ⊔ AddSubgroup.zmultiples x = H ⊔ AddSubgroup.zmultiples y := by
  have member (z : IV m) : z ∈ H ⊔ AddSubgroup.zmultiples z :=
    (le_sup_right : AddSubgroup.zmultiples z ≤ H ⊔ _) (AddSubgroup.zmultiples_le.mp le_rfl)
  have diff (z : IV m) : B *ᵥ k ∈ H ⊔ AddSubgroup.zmultiples z :=
    (le_sup_left : H ≤ H ⊔ AddSubgroup.zmultiples z) (contains k)
  apply le_antisymm
  · apply sup_le le_sup_left (AddSubgroup.zmultiples_le.mpr _)
    rw [←eq]
    exact AddSubgroup.add_mem _ (member y) (diff y)
  · apply sup_le le_sup_left (AddSubgroup.zmultiples_le.mpr _)
    have h := AddSubgroup.sub_mem _ (member x) (diff x)
    rw [show x-B *ᵥ k=y by rw [←eq,add_sub_cancel_right]] at h
    exact h

end Multiflow.Algorithm.ArithmeticCone.ShortResidues
