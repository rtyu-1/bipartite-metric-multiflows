import Multiflow.Optimization.SupportReduction.DoubleCliqueTightBasisSolve
import Multiflow.Optimization.FlowRecovery.DoubleCliqueSupportThinning
import Mathlib.Data.List.MinMax

/-! Streaming rational support reduction for the physical path/slack matrix.
Insert a row into the current independent family and pivot on the unique
dependence, choosing the orientation that does not decrease reward. -/
namespace Multiflow.DoubleClique.SupportPivot
open CapacityRays RawPriceProgress Finset
open private Frame frame Decomp applyFrame frame_work apply_work expand entry entry_spec
  from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private represented_residual from Multiflow.Optimization.SupportReduction.DoubleCliqueTightBasisSolve
open private positive_entry from Multiflow.Optimization.FlowRecovery.DoubleCliqueSupportThinning
variable {n m : ℕ} {G : Network n m}

structure Basis (G : Network n m) where
  size : ℕ
  ray : Fin size → Ray G
  weight : Fin size → ℚ
  nonnegative : ∀ i, 0 ≤ weight i
  independent : LinearIndependent ℚ (fun i => column (ray i))

def Basis.rep (B : Basis G) (e : Fin G.nE) := ∑ i, B.weight i * column (B.ray i) e
def Basis.gain (B : Basis G) := ∑ i, B.weight i * (2*(B.ray i).reward : ℚ)

theorem Basis.bound (B : Basis G) : B.size ≤ G.nE := by
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    B.independent.fintype_card_le_finrank

/-- Serialize both path and slack rows in the same order as the independent family. -/
def Basis.pool (B : Basis G) : Pool G := List.ofFn fun i => (B.ray i,B.weight i)

theorem Basis.pool_spec (B : Basis G) :
    LinearIndependent ℚ (fun i : Fin B.pool.length => column (B.pool.get i).1) ∧
    (∀ z ∈ B.pool, 0 ≤ z.2) ∧ (∀ e, represented B.pool e = B.rep e) ∧
    reward B.pool = B.gain := by
  let idx : Fin B.pool.length ≃ Fin B.size := finCongr List.length_ofFn
  have get (i : Fin B.pool.length) : B.pool.get i = (B.ray (idx i),B.weight (idx i)) := by
    simp [Basis.pool,idx,List.get_eq_getElem]; exact ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [get] using B.independent.comp idx idx.injective
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact B.nonnegative i
  · intro e
    simp [Basis.pool,Basis.rep,represented,column,List.map_ofFn,Function.comp_def,Fin.sum_ofFn]
  · simp [Basis.pool,Basis.gain,reward,List.map_ofFn,Function.comp_def,Fin.sum_ofFn]

private theorem vget {α : Type*} {k : ℕ} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f)[i] = f i := Vector.getElem_ofFn i.isLt

private inductive Position (B : Basis G) (r : Ray G)
  | inside (a : Fin B.size → ℚ) (eqn : ∀ e, (∑ i, a i * column (B.ray i) e) = column r e)
  | outside (fresh : column r ∉ Submodule.span ℚ (Set.range fun i => column (B.ray i)))

/-- Read the incoming path or slack once per coordinate, using the same
short-circuit physical edge scan as the already cached frame columns. -/
private def projectRay {rs : List (Ray G)} (f : Frame G rs) (r : Ray G) :
    Decomp rs (column r) × ℕ :=
  let cells := Vector.ofFn (entry r)
  let x (e : Fin G.nE) := (cells[e]).1
  have eq : x = column r := funext fun e => by simpa only [x,cells,vget] using (entry_spec r e).1
  let result := applyFrame f x
  (eq ▸ result.1,result.2+∑ e : Fin G.nE, (cells[e]).2)

private theorem projectRay_work {rs : List (Ray G)} (f : Frame G rs) (r : Ray G)
    (dim : rs.length ≤ G.nE) :
    (projectRay f r).2 ≤ G.nE*(9*G.nE+4)+G.nE*(G.nE+1) := by
  let cells := Vector.ofFn (entry r)
  let x (e : Fin G.nE) := (cells[e]).1
  have reads : (∑ e : Fin G.nE, (cells[e]).2) ≤ G.nE*(G.nE+1) := calc
    _ ≤ ∑ _e : Fin G.nE,(G.nE+1) := Finset.sum_le_sum (fun e _ => by
      simpa only [cells,vget] using (entry_spec r e).2)
    _ = _ := by simp
  exact Nat.add_le_add ((apply_work f x dim).trans (Nat.mul_le_mul_right _ dim)) reads

private def locate (B : Basis G) (r : Ray G) : Position B r × ℕ :=
  let rs := List.ofFn B.ray
  let idx : Fin rs.length ≃ Fin B.size := finCongr List.length_ofFn
  have lookup (i : Fin rs.length) : rs.get i = B.ray (idx i) := by
    simp [rs,idx,List.get_eq_getElem]; rfl
  let f := frame rs
  let dec := projectRay f.1 r
  let x := dec.1
  let work := f.2 + dec.2 + (2*G.nE+1)
  if zero : ∀ e : Fin G.nE, (Decomp.residual x)[e] = 0 then
    let a := Vector.ofFn fun i : Fin B.size => (Decomp.coeff x)[idx.symm i]
    (.inside (fun i => a[i]) (fun e => by
      have h := Decomp.split x e
      rw [zero,zero_add] at h
      rw [←idx.sum_comp (fun i => a[i] * column (B.ray i) e)]
      simpa only [a,vget,Equiv.symm_apply_apply,expand,lookup,column] using h.symm),work)
  else
    (.outside (fun mem => by
      obtain ⟨a,rep⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
      apply zero
      apply represented_residual rs r.column x (fun i => a (idx i))
      intro e
      have atE := congrFun rep e
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul] at atE
      simpa only [TightBasisSolve.combination,lookup,column] using
        (idx.sum_comp (fun i => a i * column (B.ray i) e)).trans atE),work)

private theorem locate_work (B : Basis G) (r : Ray G) :
    (locate B r).2 ≤ 32*(G.nE+1)^3 := by
  let rs := List.ofFn B.ray
  have size : rs.length ≤ G.nE := by simpa [rs] using B.bound
  have one := (frame_work rs size).trans (Nat.mul_le_mul_right _ size)
  have two := projectRay_work (frame rs).1 r size
  unfold locate
  dsimp only
  split <;> change (frame rs).2 + (projectRay (frame rs).1 r).2 + _ ≤ _ <;>
    nlinarith only [one,two,Nat.zero_le G.nE,Nat.zero_le (G.nE^2)]

private theorem after_removal {k : ℕ} (v : Fin (k+1) → Fin G.nE → ℚ)
    (tail : LinearIndependent ℚ (fun i : Fin k => v i.succ))
    (d : Fin (k+1) → ℚ) (at0 : d 0 ≠ 0)
    (kernel : ∑ i, d i • v i = 0) (j : Fin (k+1)) (dj : d j ≠ 0) :
    LinearIndependent ℚ (fun i => v (j.succAbove i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a eqn i
  let b : Fin (k+1) → ℚ := j.insertNth 0 a
  have bkernel : ∑ h, b h • v h = 0 := by
    rw [Fin.sum_univ_succAbove _ j]
    simpa [b] using eqn
  let t := b 0 / d 0
  let z (h) := b h - t*d h
  have z0 : z 0 = 0 := by simp [z,t,at0]
  have zkernel : ∑ h, z h • v h = 0 := by
    simp only [z,sub_smul,mul_smul,sum_sub_distrib,←smul_sum,kernel,bkernel,smul_zero,sub_zero]
  rw [Fin.sum_univ_succ] at zkernel
  have ztail := Fintype.linearIndependent_iff.mp tail (fun h : Fin k => z h.succ)
    (by simpa only [z0,zero_smul,zero_add] using zkernel)
  have allz (h : Fin (k+1)) : z h = 0 := Fin.cases z0 ztail h
  have val (h) : b h = t*d h := sub_eq_zero.mp (allz h)
  have tz : t = 0 := (mul_eq_zero.mp ((val j).symm.trans (by simp [b]))).resolve_right dj
  have vanishes := val (j.succAbove i)
  simpa only [b,Fin.insertNth_apply_succAbove,tz,zero_mul] using vanishes

private def ratioMin {k : ℕ} (a d : Fin k → ℚ) (hit : ∃ i, 0 < d i) :
    {j : Fin k // 0 < d j ∧ ∀ i, 0 < d i → a j/d j ≤ a i/d i} :=
  let xs := (List.finRange k).filter (fun i => decide (0 < d i))
  let key (i : Fin k) := a i / d i
  match ok : xs.argmin key with
  | some j => ⟨j,by
      have h : j ∈ xs.argmin key := ok
      exact ⟨of_decide_eq_true (List.mem_filter.mp (List.argmin_mem h)).2,
        fun i hp => List.le_of_mem_argmin
          (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hp⟩) h⟩⟩
  | none => False.elim (by
      obtain ⟨j,hj⟩ := hit
      have mem : j ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hj⟩
      rw [List.argmin_eq_none.mp ok] at mem
      exact List.not_mem_nil mem)

private structure Packed {k : ℕ} (r : Fin k → Ray G) (a : Fin k → ℚ) where
  basis : Basis G
  rep : ∀ e, basis.rep e = ∑ i, a i * column (r i) e
  gain : (∑ i, a i * (2*(r i).reward : ℚ)) ≤ basis.gain
  source : ∀ i, ∃ j, basis.ray i = r j

private def pivot {k : ℕ} (r : Fin (k+1) → Ray G) (a : Fin (k+1) → ℚ)
    (nn : ∀ i, 0 ≤ a i) (tail : LinearIndependent ℚ (fun i : Fin k => column (r i.succ)))
    (δ : Fin (k+1) → ℚ) (δ0 : δ 0 ≠ 0) (rel : ∑ i, δ i • column (r i) = 0) :
    Packed r a :=
  let obj (z : Fin (k+1) → ℚ) := ∑ i, z i * (2*(r i).reward : ℚ)
  let down := decide (obj δ ≤ 0)
  let ds := Vector.ofFn (fun i => if down then δ i else -δ i)
  let d (i : Fin (k+1)) := ds[i]
  have kernel : ∑ i, d i • column (r i) = 0 := by
    by_cases h : obj δ ≤ 0
    · simpa [d,ds,down,h] using rel
    · simpa [d,ds,down,h,neg_smul,sum_neg_distrib] using congrArg Neg.neg rel
  have d0 : d 0 ≠ 0 := by by_cases h : obj δ ≤ 0 <;> simp [d,ds,down,h,δ0]
  have cost : obj d ≤ 0 := by
    by_cases h : obj δ ≤ 0
    · simp [d,ds,down,h]
    · have inv : obj d = -obj δ := by
        simp [d,ds,down,h,obj,neg_mul,sum_neg_distrib]
      exact inv ▸ neg_nonpos.mpr (le_of_not_ge h)
  let hit := ratioMin a d (positive_entry r d ⟨0,d0⟩ kernel)
  let j := hit.val
  have hp : 0 < d j := hit.property.1
  let τ := a j / d j
  have hτ : 0 ≤ τ := div_nonneg (nn j) hp.le
  let w (i) := a i - τ*d i
  have nnw (i) : 0 ≤ w i := by
    by_cases hi : 0 < d i
    · exact sub_nonneg.mpr ((le_div_iff₀ hi).mp (hit.property.2 i hi))
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hτ (le_of_not_gt hi)).trans (nn i))
  have dead : w j = 0 := by simp [w,τ,hp.ne']
  let rays := Vector.ofFn (fun i => r (j.succAbove i))
  let weights := Vector.ofFn (fun i => w (j.succAbove i))
  let B : Basis G := ⟨k,fun i => rays[i],fun i => weights[i],
    fun i => by simpa [weights] using nnw (j.succAbove i),
    by simpa [rays] using after_removal (fun i => column (r i)) tail d d0 kernel j hp.ne'⟩
  have erase (h : Fin (k+1) → ℚ) : ∑ i, w (j.succAbove i)*h (j.succAbove i) = ∑ i, w i*h i := by
    rw [Fin.sum_univ_succAbove (fun i => w i*h i) j,dead,zero_mul,zero_add]
  { basis := B
    source := fun i => ⟨j.succAbove i,by simp [B,rays]⟩
    rep := fun e => by
      simp only [B,Basis.rep,weights,rays,vget]
      rw [erase (fun i => column (r i) e)]
      have ke := congrFun kernel e
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ke
      simp only [w,sub_mul,mul_assoc,sum_sub_distrib,←Finset.mul_sum,ke,mul_zero,sub_zero]
    gain := by
      simp only [B,Basis.gain,weights,rays,vget]
      rw [erase (fun i => (2*(r i).reward : ℚ))]
      simp only [w,sub_mul,mul_assoc,sum_sub_distrib,←Finset.mul_sum]
      have h := mul_nonpos_of_nonneg_of_nonpos hτ cost
      dsimp only [obj] at h
      linarith only [h] }

private def extend (B : Basis G) (z : Ray G × ℚ) (nn : 0 ≤ z.2)
    (pos : Position B z.1) : Packed (Fin.cons z.1 B.ray) (Fin.cons z.2 B.weight) :=
  let r := Fin.cons z.1 B.ray
  let a := Fin.cons z.2 B.weight
  have nn' (i : Fin (B.size+1)) : (0 : ℚ) ≤ a i :=
    Fin.cases (motive := fun j => (0 : ℚ) ≤ a j)
      (by simpa only [a,Fin.cons_zero] using nn)
      (fun k => by simpa only [a,Fin.cons_succ] using B.nonnegative k) i
  match pos with
  | .inside q eqn =>
    let δ : Fin (B.size+1) → ℚ := Fin.cons 1 (fun i => -q i)
    have rel : ∑ i, δ i • column (r i) = 0 := by
      funext e
      rw [Fin.sum_univ_succ]
      simp only [δ,r,Fin.cons_zero,Fin.cons_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        one_mul,sum_apply,neg_mul,sum_neg_distrib,eqn,Pi.zero_apply,add_neg_cancel]
    pivot r a nn' (by simpa only [r,Fin.cons_succ] using B.independent) δ
      (by simp [δ]) rel
  | .outside fresh =>
    let v := Vector.ofFn r
    let w := Vector.ofFn a
    have ind : LinearIndependent ℚ (fun i => column (r i)) := by
      have eq : (fun i => column (r i)) = Fin.cons (column z.1) (fun i => column (B.ray i)) := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      rw [eq]
      exact linearIndependent_fin_cons.mpr ⟨B.independent,fresh⟩
    let C : Basis G := ⟨B.size+1,fun i => v[i],fun i => w[i],
      fun i => by simpa only [w,vget] using nn' i,
      by simpa only [v,vget] using ind⟩
    ⟨C,fun e => by simp only [C,v,w,vget,Basis.rep,r,a],
      by simp only [C,v,w,vget,Basis.gain,r,a,le_refl],fun i => ⟨i,by simp only [C,v,vget,r]⟩⟩

structure Result (rows : Pool G) where
  basis : Basis G
  rep : ∀ e, basis.rep e = represented rows e
  gain : reward rows ≤ basis.gain
  source : ∀ i, basis.ray i ∈ rows.map Prod.fst
  ops : ℕ

private def empty (G : Network n m) : Basis G :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,linearIndependent_empty_type⟩

/-- One projection per supplied row. For a dependent insertion, the linear
charge covers doubled rewards, orientation, positive-direction tests, two
ratio divisions and a comparison per candidate, and the weight update. -/
def solve : (rows : Pool G) → (∀ z ∈ rows, 0 ≤ z.2) → Result rows
  | [], _ => ⟨empty G,by simp [empty,Basis.rep,represented],by simp [empty,Basis.gain,reward],
      fun i => i.elim0,0⟩
  | z::zs, nn =>
    let prev := solve zs (fun t ht => nn t (List.mem_cons_of_mem _ ht))
    let projection := locate prev.basis z.1
    let out := extend prev.basis z (nn z List.mem_cons_self) projection.1
    { basis := out.basis
      rep := fun e => by
        rw [out.rep,Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        change _ + prev.basis.rep e = _ + represented zs e
        rw [prev.rep]
        rfl
      gain := by
        have h := out.gain
        rw [Fin.sum_univ_succ] at h
        simp only [Fin.cons_zero,Fin.cons_succ] at h
        exact (add_le_add_left prev.gain _).trans h
      source := fun i => by
        obtain ⟨j,hj⟩ := out.source i
        rw [hj]
        exact Fin.cases List.mem_cons_self (fun k => List.mem_cons_of_mem _ (prev.source k)) j
      ops := prev.ops + projection.2 + 32*(prev.basis.size+1) }

/-- Arithmetic, comparison and physical column-read charge for all insertions. -/
theorem solve_work (rows : Pool G) (nn : ∀ z ∈ rows, 0 ≤ z.2) :
    (solve rows nn).ops ≤ rows.length * (64*(G.nE+1)^3) := by
  induction rows with
  | nil => simp [solve]
  | cons z zs ih =>
    let small := fun t ht => nn t (List.mem_cons_of_mem _ ht)
    let prev := solve zs small
    have h := ih small
    have locateCost := locate_work prev.basis z.1
    have size := prev.basis.bound
    change prev.ops + (locate prev.basis z.1).2 + 32*(prev.basis.size+1) ≤
      (zs.length+1)*(64*(G.nE+1)^3)
    change prev.ops ≤ _ at h
    rw [Nat.succ_mul]
    nlinarith only [h,locateCost,size,Nat.zero_le G.nE,Nat.zero_le (G.nE^2),Nat.zero_le (G.nE^3)]

end Multiflow.DoubleClique.SupportPivot
