import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionGCD

/-! Derivation of the exact cyclic order from a denominator and an arbitrary
nonzero residue column. Neither a coprimality witness nor a preselected
multiplier is required by the executable routine. -/
namespace Multiflow.Algorithm.ArithmeticDivision

structure OrderData where
  scale : Nat
  modulus : Nat
  slopes : List Nat
  work : Nat

def reduceOrder (d : Nat) (as : List Nat) : OrderData :=
  let g := common d as
  let denominator := natural d g.value
  let entries := as.map (fun a=>natural a g.value)
  ⟨g.value,denominator.quot,entries.map Result.quot,
    g.work+denominator.work+(entries.map Result.work).sum⟩

private theorem order_eq (d : Nat) (as : List Nat) :
    let s := reduceOrder d as
    let g := columnGCD d as
    s.scale=g ∧ s.modulus=d/g ∧ s.slopes=as.map (·/g) := by
  simp only [reduceOrder,common_exact,(natural_spec ..).1,List.map_map]
  refine ⟨trivial,trivial,?_⟩
  apply List.map_congr_left
  intro a _
  exact (natural_spec ..).1

theorem reduceOrder_spec {d : Nat} (hd : 0<d) (as : List Nat) (small : ∀a∈as,a<d)
    (live : ∃a∈as, a≠0) :
    let s := reduceOrder d as
    0<s.scale ∧ s.scale*s.modulus=d ∧ s.slopes.map (s.scale*·)=as ∧
    2≤s.modulus ∧ (∀a∈s.slopes,a<s.modulus) ∧ columnGCD s.modulus s.slopes=1 := by
  let g := columnGCD d as
  let s := reduceOrder d as
  obtain ⟨scale,modulus,slopes⟩ := order_eq d as
  have ds : g∣d ∧ ∀a∈as,g∣a := (dvd_columnGCD ..).mp (dvd_refl _)
  have gp : 0<g := by
    apply Nat.pos_of_ne_zero
    intro z
    have dd := ds.1
    rw [z,Nat.zero_dvd] at dd
    omega
  have product : g*s.modulus=d := by rw [modulus];exact Nat.mul_div_cancel' ds.1
  have rows : s.slopes.map (g*·)=as := by
    rw [slopes,List.map_map]
    conv_rhs => rw [←List.map_id as]
    apply List.map_congr_left
    intro a ha
    exact Nat.mul_div_cancel' (ds.2 _ ha)
  have inner : ∀a∈s.slopes,a<s.modulus := by
    intro a ha
    rw [slopes] at ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    apply (Nat.mul_lt_mul_left gp).mp
    rw [product,Nat.mul_div_cancel' (ds.2 _ hu)]
    exact small u hu
  have large : 2≤s.modulus := by
    obtain ⟨a,ha,live⟩ := live
    have ga := ds.2 _ ha
    have al := small a ha
    have lo := Nat.le_of_dvd (Nat.pos_of_ne_zero live) ga
    apply (Nat.mul_lt_mul_left gp).mp
    rw [Nat.mul_one,product]
    exact lo.trans_lt al
  have unit : columnGCD s.modulus s.slopes=1 := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [←columnGCD_mul,rows,product,Nat.mul_one]
  dsimp only
  rw [scale]
  exact ⟨gp,product,rows,large,inner,unit⟩

theorem unit_column_order {q : Nat} {as : List Nat} (unit : columnGCD q as=1)
    (t : Nat) (zero : ∀a∈as,a*t%q=0) : q∣t := by
  have scaled : q∣columnGCD (t*q) (as.map (t*·)) := by
    apply (dvd_columnGCD ..).mpr
    refine ⟨dvd_mul_left ..,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [Nat.mul_comm]
    exact Nat.dvd_of_mod_eq_zero (zero a ha)
  simpa only [columnGCD_mul,unit,Nat.mul_one] using scaled

private theorem entry_cost {g K : Nat} (as : List Nat) (small : ∀a∈as,a<2^K) :
    ((as.map (fun a => natural a g)).map Result.work).sum≤as.length*(2+6*K) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have a := natural_work_of_lt_pow a g K (small a (by simp))
    have tail := ih (fun x hx => small x (by simp [hx]))
    rw [List.length_cons,Nat.succ_mul]
    simp only [List.map_cons,List.sum_cons]
    omega

theorem reduceOrder_work {d K : Nat} (hd : 0<d) (hm : d<2^K) (as : List Nat)
    (small : ∀a∈as,a<d) :
    (reduceOrder d as).work≤as.length*((1+K+K)*(4+6*K))+(1+as.length)*(2+6*K) := by
  have slopes := fun x hx => (small x hx).trans hm
  have g := common_work hd hm as slopes
  have div := natural_work_of_lt_pow d (common d as).value K hm
  have entries := entry_cost (g:=(common d as).value) as slopes
  rw [Nat.add_mul 1 as.length (2+6*K),Nat.one_mul]
  dsimp only [reduceOrder];omega

/-- Nonzero and simultaneous shrink, starting with the original table column
instead of a presumed exact order or a supplied good multiplier. -/
theorem raw_column_shrink {d : Nat} (hd : 0<d) (as : List Nat) (small : ∀a∈as,a<d)
    (live : ∃a∈as, a≠0) :
    let s := reduceOrder d as
    let q2 := (reduceOrder_spec hd as small live).2.2.2.1
    let t := (goodMultiplier s.modulus s.slopes q2).index
    1≤t ∧ t<s.modulus ∧ (∃a∈s.slopes, a*t%s.modulus≠0) ∧
      ∀a∈s.slopes, (4*s.slopes.length)*(a*t%s.modulus)+s.modulus≤(4*s.slopes.length)*s.modulus := by
  let s := reduceOrder d as
  obtain ⟨_,_,rows,q2,_,unit⟩ := reduceOrder_spec hd as small live
  have p : 0<s.slopes.length := by
    rcases live with ⟨a,ha,_⟩
    rw [←rows] at ha
    rcases List.mem_map.mp ha with ⟨b,hb,_⟩
    exact List.length_pos_of_mem hb
  have sh := goodMultiplier_shrink s.slopes q2 p (unit_column_order unit)
  obtain ⟨pos,lt,_⟩ := goodMultiplier_correct _ s.slopes q2
  exact ⟨pos,lt,sh⟩

end Multiflow.Algorithm.ArithmeticDivision
