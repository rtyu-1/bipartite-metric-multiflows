import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticShortLattice
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionGCDLinear
import Mathlib.Data.ZMod.QuotientGroup

/-! Executable relative orders in the short-representative cone controller.
The first representative in a basis is reduced by one gcd. After a ray
exchange, recompute the order of the removed column and recover the next
relative order by an exact division of covolumes. All later orders survive. -/
namespace Multiflow.Algorithm.ArithmeticCone.ShortPivotOrders
open Matrix ShortResidues ShortLattice ArithmeticDivision
open private order_eq from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionOrder
variable {m : ℕ}

/-- The order of a short numerator column in the quotient by the current basis. -/
def columnOrder (D : ℕ) (R : IV m) :=
  let as := List.ofFn fun j => (R j).toNat
  let o := reduceOrder D as
  (o.modulus,o.work+m)

private theorem modulus_dvd (D : ℕ) (pos : 0<D) (as : List ℕ) (t : ℕ) :
    (reduceOrder D as).modulus ∣ t ↔ ∀ x∈as, D ∣ t*x := by
  let g := columnGCD D as
  have div : g∣D := ((dvd_columnGCD ..).mp (dvd_refl _)).1
  have gp : 0<g := Nat.pos_of_dvd_of_pos div pos
  have prod : g*(D/g)=D := Nat.mul_div_cancel' div
  have both : D ∣ t*g ↔ ∀x∈as,D∣t*x := by
    rw [←columnGCD_mul,dvd_columnGCD]
    simp
  rw [(order_eq D as).2.1,←both]
  change D/g∣t ↔ D∣t*g
  constructor
  · intro h
    simpa only [prod,Nat.mul_comm g t] using Nat.mul_dvd_mul_left g h
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left gp
    simpa only [prod,Nat.mul_comm g t] using h

private theorem inject (A Z : Mat m) (D : ℕ) (pos : 0<D) (left : Z*A=(D:ℤ) • 1) :
    Function.Injective A.mulVec := by
  intro x y eq
  have h := congrArg Z.mulVec eq
  change Z *ᵥ (A *ᵥ x)=Z *ᵥ (A *ᵥ y) at h
  simp only [mulVec_mulVec,left,smul_mulVec_assoc,one_mulVec] at h
  funext j
  exact mul_left_cancel₀ (by exact_mod_cast pos.ne' : (D:ℤ)≠0) (congrFun h j)

private theorem multiple_mem (A Z : Mat m) (D : ℕ) (pos : 0<D) (left : Z*A=(D:ℤ) • 1)
    (R v : IV m) (rep : A *ᵥ R=(D:ℤ) • v) (t : ℕ) :
    t • v∈lattice A ↔ ∀ j,(D:ℤ)∣(t:ℤ)*R j := by
  have dn : (D:ℤ)≠0 := by exact_mod_cast pos.ne'
  have circ : A *ᵥ ((t:ℤ) • R)=(D:ℤ) • (t • v) := by
    rw [mulVec_smul,rep,smul_comm (t:ℤ) (D:ℤ)]
    simp only [natCast_zsmul]
  constructor
  · intro mem
    obtain ⟨k,hk⟩ := (lattice_iff A _).mp mem
    have eq : (t:ℤ) • R=(D:ℤ) • k := inject A Z D pos left (by rw [circ,←hk,mulVec_smul])
    exact fun j => ⟨k j,congrFun eq j⟩
  · intro div
    let k := fun j => ((t:ℤ)*R j)/(D:ℤ)
    have eq : (D:ℤ) • k=(t:ℤ) • R := by
      funext j
      exact Int.mul_ediv_cancel' (div j)
    refine (lattice_iff A _).mpr ⟨k,?_⟩
    have same : (D:ℤ) • (A *ᵥ k)=(D:ℤ) • (t • v) := by rw [←mulVec_smul,eq,circ]
    funext j
    exact mul_left_cancel₀ dn (congrFun same j)

private theorem order_iff (H : AddSubgroup (IV m)) (v : IV m) (t : ℕ) :
    H.relindex (adjoin H v) ∣ t ↔ t • v∈H := by
  let π := QuotientAddGroup.mk' H
  have idx := AddSubgroup.relindex_ker (AddSubgroup.zmultiples v) π
  change (QuotientAddGroup.mk' H).ker.relindex _ = _ at idx
  rw [QuotientAddGroup.ker_mk',AddMonoidHom.map_zmultiples,Nat.card_zmultiples] at idx
  rw [adjoin,AddSubgroup.relindex_sup_left,idx,addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul]
  exact QuotientAddGroup.eq_zero_iff _

theorem columnOrder_eq (A Z : Mat m) (D : ℕ) (pos : 0<D) (left : Z*A=(D:ℤ) • 1)
    (R v : IV m) (nonneg : ∀ j,0≤R j) (rep : A *ᵥ R=(D:ℤ) • v) :
    (columnOrder D R).1=(lattice A).relindex (adjoin (lattice A) v) := by
  have equiv (t : ℕ) : (columnOrder D R).1∣t ↔ (lattice A).relindex (adjoin (lattice A) v)∣t := by
    rw [order_iff,multiple_mem A Z D pos left R v rep]
    change (reduceOrder D (List.ofFn fun j => (R j).toNat)).modulus ∣ t ↔ _
    rw [modulus_dvd D pos]
    simp only [List.mem_ofFn,Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff]
    apply forall_congr'; intro j
    rw [←Int.natCast_dvd_natCast,Int.natCast_mul,Int.toNat_of_nonneg (nonneg j)]
  exact Nat.dvd_antisymm ((equiv _).mpr (dvd_refl _)) ((equiv _).mp (dvd_refl _))

theorem columnOrder_work (D K : ℕ) (pos : 0<D) (bits : D<2^K) (R : IV m)
    (short : ∀ j,0≤R j ∧ R j<(D:ℤ)) : (columnOrder D R).2≤64*(m+1)*(K+1)+m := by
  let as := List.ofFn fun j => (R j).toNat
  have small : ∀ x∈as,x<2^K := by
    intro x hx; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    have h := short j
    exact (show (R j).toNat<D by omega).trans bits
  simpa [columnOrder,as] using Nat.add_le_add_right (reduceOrder_linear pos bits as small) m

/-- Compute both replacement orders, even when one is 1 and can be discarded.
The leading order of the old tower is already available to the controller. -/
def replacement (D : ℕ) (i : Fin m) (W : Fin m → ℕ) (oldOrder : ℕ) :=
  let cells := removed D i W
  let first := columnOrder (W i) (fun j => cells[j].value)
  let second := natural (oldOrder*(W i)) (D*first.1)
  (first.1,second.quot,work cells+first.2+second.work+2)

private theorem indices (f : Frame m) (a : IV m) (W : Fin m → ℕ) (i : Fin m)
    (live : 0<W i) (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a) :
    (lattice (f.A.updateCol i a)).index=W i := by
  obtain ⟨Z,left,_⟩ := inverse_exists f a W i dir
  rw [lattice_index _ Z (W i) live left]
  have det := pivot_determinant f.A W i f.d a (fun r => (congrFun dir r).symm)
  have h := congrArg Int.natAbs det
  simp only [Int.natAbs_mul,Int.natAbs_natCast,f.modulus_abs] at h
  exact Nat.eq_of_mul_eq_mul_left f.positive (h.trans (Nat.mul_comm ..))

/-- The returned integers are exactly the two relative indices of the
new prefix. No subgroup operation is executed when computing either entry. -/
theorem replacement_exact (f : Frame m) (a v : IV m) (W : Fin m → ℕ) (i : Fin m)
    (live : 0<W i) (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a)
    (t : ℤ) (q : IV m) (ray : a=t • v+f.A *ᵥ q) (h : ℕ)
    (head : h=(lattice f.A).relindex (adjoin (lattice f.A) v)) :
    let M := lattice (f.A.updateCol i a)
    let K := adjoin M (f.A.col i)
    let H := adjoin (lattice f.A) v
    let out := replacement f.d i W h
    out.1=M.relindex K ∧ out.2.1=K.relindex H := by
  let B := f.A.updateCol i a
  let M := lattice B
  let K := adjoin M (f.A.col i)
  let H := adjoin (lattice f.A) v
  let cells := removed f.d i W
  let R := fun j : Fin m => cells[j].value
  obtain ⟨short,u,k,lift,rep⟩ := removed_same_coset f a W i live dir
  obtain ⟨T,left,_⟩ := inverse_exists f a W i dir
  have diff : adjoin M (f.A.col i)=adjoin M u := adjoin_eq B M
    (fun z => (lattice_iff B _).mpr ⟨z,rfl⟩) _ _ _ rep
  have first : (columnOrder (W i) R).1=M.relindex K := by
    rw [show K=adjoin M u from diff]
    exact columnOrder_eq B T _ live left R u (fun j => (short j).1) lift
  have total : adjoin K v=H := exchange f.A a v i t q ray
  have includes : K≤H := total ▸ (le_sup_left : K≤adjoin K v)
  have newidx : M.index=W i := indices f a W i live dir
  have second := second_order (lattice f.A) M K H le_sup_left le_sup_left includes
    (frame_index f ▸ f.positive) (newidx ▸ live)
  refine ⟨first,?_⟩
  change (natural (h*W i) (f.d*(columnOrder (W i) R).1)).quot=K.relindex H
  rw [(natural_spec ..).1,first,head,←newidx,←frame_index f]
  exact second.symm

theorem replacement_work (D K : ℕ) (i : Fin m) (W : Fin m → ℕ) (old : ℕ)
    (live : 0<W i) (small : ∀ j,W j≤D) (bits : D<2^K) (cap : old≤D) :
    (replacement D i W old).2.2 ≤ m*(22+6*dropBits D (W i))+64*(m+1)*(K+1)+m+(2+6*(K+K))+2 := by
  let cells := removed D i W
  have short (j : Fin m) : 0≤cells[j].value ∧ cells[j].value<(W i:ℤ) := by
    simp only [cells,removed,Fin.getElem_fin,Vector.getElem_ofFn,(signed_spec ..).2]
    exact ⟨Int.emod_nonneg _ (by exact_mod_cast live.ne'),Int.emod_lt_of_pos _ (by exact_mod_cast live)⟩
  have read := columnOrder_work (W i) K live ((small i).trans_lt bits) _ short
  have next := removed_work D i W live small
  have product : old*W i<2^(K+K) := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (cap.trans_lt bits) live).trans_le
      (Nat.mul_le_mul_left _ ((small i).trans bits.le))
  have div := natural_work_of_lt_pow (old*W i) (D*(columnOrder (W i) (fun j => cells[j].value)).1) (K+K) product
  change work cells+(columnOrder (W i) (fun j => cells[j].value)).2+_+2≤_
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add next read) div) 2).trans_eq
  ring

end Multiflow.Algorithm.ArithmeticCone.ShortPivotOrders
