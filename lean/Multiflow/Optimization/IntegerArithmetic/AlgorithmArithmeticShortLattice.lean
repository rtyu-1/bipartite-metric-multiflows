import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticShortResidues
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! The generating subgroups carried by an ordered list of short quotient
representatives. Initial unit lifts and a two-entry exchange preserve the
ambient integer lattice. -/
namespace Multiflow.Algorithm.ArithmeticCone.ShortLattice
open Matrix Finset ShortResidues
variable {m : ℕ}

def lattice (A : Mat m) : AddSubgroup (IV m) := A.mulVecLin.range.toAddSubgroup

theorem lattice_iff (A : Mat m) (v : IV m) : v ∈ lattice A ↔ ∃ k : IV m, A *ᵥ k=v := Iff.rfl

theorem column_mem (A : Mat m) (j : Fin m) : A.col j ∈ lattice A :=
  ⟨Pi.single j 1, A.mulVec_single_one j⟩

theorem image_eq (A : Mat m) (x : IV m) : A *ᵥ x=∑ j,x j • A.col j := by
  funext r
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,mul_comm (x _)]

theorem lattice_le (A : Mat m) (H : AddSubgroup (IV m)) :
    lattice A ≤ H ↔ ∀ j,A.col j∈H := by
  constructor
  · exact fun le j => le (column_mem A j)
  · intro cols v hv
    obtain ⟨k,rfl⟩ := (lattice_iff A v).mp hv
    rw [image_eq]
    exact H.sum_mem fun j _ => H.zsmul_mem (cols j) (k j)

def unitVector (j : Fin m) : IV m := Pi.single j 1

theorem initial (f : Frame m) (j : Fin m) :
    (∀ r,0≤f.R r j ∧ f.R r j<(f.d:ℤ)) ∧
    ∃ v q : IV m, f.A *ᵥ f.R.col j=(f.d:ℤ) • v ∧ v+f.A *ᵥ q=unitVector j := by
  let q : IV m := fun r => f.Z r j/(f.d:ℤ)
  have modEq : f.R.col j=f.Z.col j-(f.d:ℤ) • q := by
    funext r
    change f.R r j=f.Z r j-(f.d:ℤ)*q r
    rw [f.residue,Int.emod_def]
  have unit : f.A *ᵥ f.Z.col j=(f.d:ℤ) • unitVector j := by
    rw [show f.Z.col j=f.Z *ᵥ unitVector j from (f.Z.mulVec_single_one j).symm,mulVec_mulVec,f.right,
      smul_mulVec_assoc,one_mulVec]
  refine ⟨fun r => ?_,unitVector j-f.A *ᵥ q,q,?_,sub_add_cancel ..⟩
  · rw [f.residue]
    exact ⟨Int.emod_nonneg _ (by exact_mod_cast f.positive.ne'),Int.emod_lt_of_pos _ (by exact_mod_cast f.positive)⟩
  · rw [modEq,mulVec_sub,mulVec_smul,unit,smul_sub]

/-- Any subgroup which contains the old column lattice and every unit
representative is already the entire ambient integer module. -/
theorem initial_generates (A : Mat m) (v q : Fin m → IV m)
    (same : ∀ j,v j + A *ᵥ q j=unitVector j) (H : AddSubgroup (IV m))
    (base : lattice A≤H) (reps : ∀ j,v j∈H) : H=⊤ := by
  have units (j : Fin m) : unitVector j∈H := same j ▸ H.add_mem (reps j) (base ((lattice_iff ..).mpr ⟨_,rfl⟩))
  apply top_unique
  intro x _
  have sum : x=∑ j,x j • unitVector j := by
    funext r
    simp [unitVector,Pi.single_apply,smul_eq_mul,mul_ite,Finset.sum_apply]
  rw [sum]
  exact H.sum_mem fun j _ => H.zsmul_mem (units j) (x j)

def adjoin (H : AddSubgroup (IV m)) (v : IV m) := H ⊔ AddSubgroup.zmultiples v

private theorem le_adjoin (H : AddSubgroup (IV m)) (v : IV m) : H≤adjoin H v := le_sup_left

private theorem in_adjoin (H : AddSubgroup (IV m)) (v : IV m) : v∈adjoin H v :=
  (le_sup_right : AddSubgroup.zmultiples v ≤ H ⊔ _) (AddSubgroup.zmultiples_le.mp le_rfl)

private theorem adjoin_le {H K : AddSubgroup (IV m)} {v : IV m} (base : H≤K) (mem : v∈K) : adjoin H v≤K :=
  sup_le base (AddSubgroup.zmultiples_le.mpr mem)

/-- Replace the first representative v by the removed old column and v.
A new generator congruent to a multiple of v modulo the old lattice gives
identical groups after the replaced tower. -/
theorem exchange (A : Mat m) (a v : IV m) (i : Fin m) (multiple : ℤ) (q : IV m)
    (ray : a=multiple • v+A *ᵥ q) :
    adjoin (adjoin (lattice (A.updateCol i a)) (A.col i)) v = adjoin (lattice A) v := by
  let B := A.updateCol i a
  let H := adjoin (lattice A) v
  let K := adjoin (adjoin (lattice B) (A.col i)) v
  have old : lattice A≤H := le_adjoin (lattice A) v
  have mv : v∈H := in_adjoin (lattice A) v
  have member : a∈H := ray ▸ H.add_mem (H.zsmul_mem mv _) (old ((lattice_iff ..).mpr ⟨q,rfl⟩))
  have row (j : Fin m) (ne : j≠i) : B.col j=A.col j := by
    funext r; exact Matrix.updateCol_ne ne
  have new : lattice B≤H := (lattice_le B H).mpr fun j => by
    by_cases eq : j=i
    · subst j
      have sm : B.col i=a := funext fun _ => Matrix.updateCol_self ..
      exact sm ▸ member
    · exact row j eq ▸ old (column_mem A j)
  have restored : lattice A≤K := (lattice_le A K).mpr fun j => by
    by_cases eq : j=i
    · subst j; exact (le_adjoin _ _) (in_adjoin (lattice B) (A.col i))
    · rw [←row j eq]
      exact (le_adjoin _ _) ((le_adjoin _ _) (column_mem B j))
  exact le_antisymm (adjoin_le (adjoin_le new (old (column_mem A i))) mv)
    (adjoin_le restored (in_adjoin _ _))

/-- The reduced direction from a multiple of a short numerator represents
the same multiple of its ambient lift modulo the current column lattice. -/
theorem multiple_ray (A : Mat m) (D : ℕ) (pos : 0<D) (a v R W : IV m) (t : ℤ)
    (rep : A *ᵥ R=(D:ℤ) • v) (dir : A *ᵥ W=(D:ℤ) • a)
    (modEq : ∀ j, W j=t*R j%(D:ℤ)) :
    ∃ q : IV m, a=t • v+A *ᵥ q := by
  let q : IV m := fun j => -(t*R j/(D:ℤ))
  have digits : W=t • R+(D:ℤ) • q := by
    funext j
    rw [modEq,Int.emod_def]
    simp [q,sub_eq_add_neg]
  have eq := dir.symm
  rw [digits,mulVec_add,mulVec_smul,mulVec_smul,rep] at eq
  refine ⟨q,?_⟩
  funext j
  have z := congrFun eq j
  change (D:ℤ)*a j=t*((D:ℤ)*v j)+(D:ℤ)*(A *ᵥ q) j at z
  apply mul_left_cancel₀ (by exact_mod_cast pos.ne' : (D:ℤ)≠0)
  change (D:ℤ)*a j=(D:ℤ)*(t*v j+(A *ᵥ q) j)
  rw [z]; ring

def tower (H : AddSubgroup (IV m)) (xs : List (IV m)) : AddSubgroup (IV m) := xs.foldl adjoin H

theorem same_suffix {H K : AddSubgroup (IV m)} (eq : H=K) (xs : List (IV m)) :
    tower H xs=tower K xs := congrArg (fun L => tower L xs) eq

/-- The product of the successive relative indices of a nested generating
chain is the
relative index of its endpoints. -/
noncomputable def orders (H : AddSubgroup (IV m)) : List (IV m) → List ℕ
  | [] => []
  | v::vs => H.relindex (adjoin H v) :: orders (adjoin H v) vs

private theorem base_le_prefix (H : AddSubgroup (IV m)) (xs : List (IV m)) : H≤tower H xs := by
  induction xs generalizing H with
  | nil => exact le_rfl
  | cons v vs ih => exact (le_adjoin H v).trans (ih _)

theorem orders_product (H : AddSubgroup (IV m)) (vs : List (IV m)) :
    (orders H vs).prod=H.relindex (tower H vs) := by
  induction vs generalizing H with
  | nil => simp [orders,tower]
  | cons v vs ih =>
    change H.relindex (adjoin H v)*(orders (adjoin H v) vs).prod=_
    rw [ih]
    exact AddSubgroup.relindex_mul_relindex H (adjoin H v) _ (le_adjoin H v) (base_le_prefix ..)

/-- The two actually stored short lifts restore the old leading subgroup.
Every later representative consequently has the same relative order after
the exchange. -/
theorem short_exchange (A : Mat m) (a v u v' : IV m) (i : Fin m)
    (t : ℤ) (q k k' : IV m) (ray : a=t • v+A *ᵥ q)
    (old : u+(A.updateCol i a) *ᵥ k=A.col i) (active : v'+(A.updateCol i a) *ᵥ k'=v) :
    adjoin (adjoin (lattice (A.updateCol i a)) u) v'=adjoin (lattice A) v := by
  let B := A.updateCol i a
  have inL (k : IV m) : B *ᵥ k∈lattice B := ⟨k,rfl⟩
  have first : adjoin (lattice B) (A.col i) = adjoin (lattice B) u :=
    adjoin_eq B (lattice B) inL _ _ _ old
  have second : adjoin (adjoin (lattice B) u) v= adjoin (adjoin (lattice B) u) v' :=
    adjoin_eq B _ (fun k => (le_adjoin (lattice B) u) (inL k)) _ _ _ active
  change adjoin (adjoin (lattice B) u) v'=_
  rw [←second,←first]
  exact exchange A a v i t q ray

theorem discard_iff (H : AddSubgroup (IV m)) (v : IV m) :
    H.relindex (adjoin H v)=1 ↔ adjoin H v=H := by
  rw [AddSubgroup.relindex_eq_one]
  exact ⟨fun h => h.antisymm (le_adjoin ..),fun h => h.le⟩

private def counted (hs : List ℕ) := (hs.filter (fun h => 1<h)).length

private theorem two_pow_count (hs : List ℕ) (pos : 0<hs.prod) :
    2^counted hs≤hs.prod := by
  induction hs with
  | nil => simp [counted]
  | cons h hs ih =>
    change 0<h*hs.prod at pos
    have hz := pos_of_mul_pos_left pos (Nat.zero_le _)
    have rest := pos_of_mul_pos_right pos (Nat.zero_le _)
    by_cases hi : 1<h
    · have c : counted (h::hs)=counted hs+1 := by simp [counted,hi]
      rw [c,pow_succ,List.prod_cons]
      exact (Nat.mul_le_mul (ih rest) hi).trans_eq (Nat.mul_comm ..)
    · have one : h=1 := by omega
      subst h
      simpa [counted] using ih rest

private theorem counted_split (hs : List ℕ) (pos : 0<hs.prod) :
    hs.length=(hs.filter (·=1)).length+counted hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change 0<h*hs.prod at pos
    have hz := pos_of_mul_pos_left pos (Nat.zero_le _)
    have rest := pos_of_mul_pos_right pos (Nat.zero_le _)
    specialize ih rest
    by_cases one : h=1
    · subst h
      simp [counted] at ih ⊢
      omega
    · have large : 1<h := by omega
      simp [counted,one,large] at ih ⊢
      omega

/-- Nontrivial relative orders each contribute a factor at least two.
Only the specified number of unfiltered initial representatives can have
order one. -/
theorem pool_length (H : AddSubgroup (IV m)) (vs : List (IV m))
    (generate : tower H vs=⊤) (pos : 0<H.index) (originals : ℕ)
    (leftover : ((orders H vs).filter (·=1)).length ≤ originals) :
    vs.length ≤ originals + Nat.log 2 H.index := by
  have mass : (orders H vs).prod=H.index := (orders_product H vs).trans
    (generate ▸ AddSubgroup.relindex_top_right H)
  have len : (orders H vs).length=vs.length := by
    clear generate pos leftover mass
    induction vs generalizing H with
    | nil => rfl
    | cons v vs ih => simp [orders,ih]
  have p : 0<(orders H vs).prod := mass ▸ pos
  have bound := Nat.le_log_of_pow_le (by decide : 1<2) ((two_pow_count _ p).trans_eq mass)
  have split := counted_split _ p
  omega

/-- The order of the ambient quotient is exactly the absolute determinant,
including the empty-dimensional lattice. -/
theorem lattice_index (A S : Mat m) (g : ℕ) (pos : 0<g) (left : S*A=(g:ℤ) • 1) :
    (lattice A).index=A.det.natAbs := by
  have inject : Function.Injective A.mulVecLin := by
    intro x y eq
    have tx := congrArg S.mulVec eq
    change S *ᵥ (A *ᵥ x) = S *ᵥ (A *ᵥ y) at tx
    simp only [mulVec_mulVec,left,smul_mulVec_assoc,one_mulVec] at tx
    funext j
    exact mul_left_cancel₀ (by exact_mod_cast pos.ne' : (g:ℤ)≠0) (congrFun tx j)
  let N : Submodule ℤ (IV m) := LinearMap.range A.mulVecLin
  let e : (IV m) ≃ₗ[ℤ] N := LinearEquiv.ofInjective A.mulVecLin inject
  calc
    _ = Nat.card ((IV m) ⧸ N) := rfl
    _ = (LinearMap.det A.mulVecLin).natAbs := (Submodule.natAbs_det_equiv N e).symm
    _ = A.det.natAbs := by rw [←Matrix.toLin'_apply',LinearMap.det_toLin']

theorem frame_index (f : Frame m) : (lattice f.A).index=f.d :=
  (lattice_index f.A f.Z f.d f.positive f.left).trans f.modulus_abs

theorem basis_pool_length (f : Frame m) (vs : List (IV m)) (gen : tower (lattice f.A) vs=⊤)
    (unprocessed : ((orders (lattice f.A) vs).filter (·=1)).length≤m) :
    vs.length≤m+Nat.log 2 f.d := by
  simpa only [frame_index] using pool_length (lattice f.A) vs gen (frame_index f ▸ f.positive) m unprocessed

/-- Covolume identity for the two replacement entries. This applies with
L the old lattice, M the new lattice, K obtained by adjoining the old ray,
and H the common ending subgroup of the exchanged first block. -/
theorem second_order (L M K H : AddSubgroup (IV m)) (old : L≤H) (mid : M≤K) (last : K≤H)
    (positive : 0<L.index) (newPositive : 0<M.index) :
    K.relindex H=(L.relindex H*M.index)/(L.index*M.relindex K) := by
  have a := AddSubgroup.relindex_mul_index old
  have b := AddSubgroup.relindex_mul_index mid
  have c := AddSubgroup.relindex_mul_index last
  have hp : 0<M.relindex K := pos_of_mul_pos_left (b.symm ▸ newPositive) (Nat.zero_le _)
  have total : L.relindex H*M.index=(L.index*M.relindex K)*K.relindex H := by
    rw [←a,←b,←c]
    ring
  rw [total,Nat.mul_div_right _ (Nat.mul_pos positive hp)]

end Multiflow.Algorithm.ArithmeticCone.ShortLattice
