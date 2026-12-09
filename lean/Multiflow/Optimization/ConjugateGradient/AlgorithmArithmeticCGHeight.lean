import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGCramer
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas

/-! Magnitudes of a common integer denominator and numerators for all
coordinates of each computed CG iterate on an integral SPD system. -/
namespace Multiflow.AlgorithmArithmeticCG
open Matrix Submodule

variable {d r : Nat}

private theorem inner_height (x y : ZVec d) {Q L E : ℤ} (dim : (d:ℤ)≤Q)
    (l : 0≤L) (e : 0≤E) (hx : ∀ j,|x j|≤L) (hy : ∀ j,|y j|≤E) :
    |dotProduct x y| ≤ Q*(L*E) := by
  refine (boundSum (fun i=>x i*y i) (L*E) ?_).trans ?_
  · intro i
    rw [abs_mul]
    exact mul_le_mul (hx i) (hy i) (abs_nonneg _) l
  · exact mul_le_mul_of_nonneg_right dim (mul_nonneg l e)

private theorem det_pow {Q : ℤ} (pos : 1≤Q) (rank : (r:ℤ)≤Q) (T : ZMatrix r) (a : Nat)
    (b : ∀ i j,|T i j|≤ Q^a) : |T.det|≤Q^((a+1)*r) := by
  have fac : (r.factorial:ℤ)≤(r:ℤ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have fac' := fac.trans (pow_le_pow_left₀ (by positivity) rank r)
  refine (det_height T (Q^a) b).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right fac' (by positivity : 0≤(Q^a)^r))
  rw [←pow_mul,←pow_add]
  apply le_of_eq
  congr 1
  ring

private theorem representation_height (M : ZMatrix d) (u : ZVec d) (X : Fin r→ZVec d)
    (k : Nat) {Q : ℤ} (pos : 1≤Q) (dim : (d:ℤ)≤Q) (rk : r≤k) (rd : r≤d)
    (hm : ∀ i j,|M i j|≤Q) (hu : ∀ i,|u i|≤Q)
    (hx : ∀ i j,|X i j|≤Q^(2*k+1)) :
    |(gram M X).det|≤Q^(10*(k+1)^2) ∧
    ∀ j,|numerator M u X j|≤Q^(10*(k+1)^2) := by
  let a := 4*k+5
  have rank : (r:ℤ)≤Q := (show (r:ℤ)≤(d:ℤ) by exact_mod_cast rd).trans dim
  have C (i j) : |gram M X i j|≤Q^a := by
    have prod := mat_height M (X j) (by omega) dim hm (hx j) (by positivity)
    have h := inner_height (X i) (M.mulVec (X j)) dim (by positivity) (by positivity) (hx i) prod
    refine h.trans_eq ?_
    rw [←pow_add,←pow_add,←pow_succ']
    congr 1
    dsimp [a]
    omega
  have B (i) : |moments u X i|≤Q^a := by
    have h := inner_height (X i) u dim (by positivity) (by omega) (hx i) hu
    refine h.trans ?_
    rw [←pow_succ,←pow_succ']
    apply pow_le_pow_right₀ pos
    dsimp [a]
    omega
  have det := det_pow pos rank (gram M X) a C
  have rep (i) : |cramer (gram M X) (moments u X) i|≤Q^((a+1)*r) := by
    rw [cramer_apply]
    apply det_pow pos rank
    intro t j
    by_cases eq : j=i
    · subst j
      simpa using B t
    · simpa [updateCol_ne eq] using C t j
  have exponent : (a+1)*r+(2*k+1)+1 ≤ 10*(k+1)^2 := by
    have e := Nat.mul_le_mul_left (a+1) rk
    dsimp [a] at e ⊢
    nlinarith
  refine ⟨det.trans (pow_le_pow_right₀ pos (by omega)),fun j=>?_⟩
  have n (i) : |cramer (gram M X) (moments u X) i * X i j| ≤ Q^((a+1)*r)*Q^(2*k+1) := by
    rw [abs_mul]
    exact mul_le_mul (rep i) (hx i j) (abs_nonneg _) (by positivity)
  refine (boundSum _ _ n).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right rank (by positivity : 0≤Q^((a+1)*r)*Q^(2*k+1)))
  rw [←pow_add,←pow_succ']
  exact pow_le_pow_right₀ pos exponent

/-- Every Galerkin iterate of an integer system has a common denominator
and integer coordinate numerators of polynomial bit length. The same bound
holds if the Krylov family becomes dependent before iteration k. -/
theorem galerkin_height (A : Operator d) (M : ZMatrix d) (model : IntegralModel A M)
    (H : SPD A) (u : ZVec d) (k : Nat) (x : Space d) (G : Galerkin A (castVec u) k x)
    {Q : ℤ} (q : 1≤Q) (dim : (d:ℤ)≤Q) (hm : ∀ i j,|M i j|≤Q) (hu : ∀ i,|u i|≤Q) :
    ∃ D : ℤ,∃ N : ZVec d,D≠0 ∧ (D:ℚ) • x=castVec N ∧
      |D|≤Q^(10*(k+1)^2) ∧ ∀ j,|N j|≤Q^(10*(k+1)^2) := by
  classical
  let P := fun i : Fin k=>castVec (powerVector M u i.val)
  let s := Set.range P
  let r := Module.finrank ℚ (span ℚ s)
  have rank : r≤k := by simpa [r,s,Set.finrank] using finrank_range_le_card (R:=ℚ) P
  have ambient : r≤d := by
    simpa [r,Space,Module.finrank_pi] using (span ℚ s).finrank_le
  obtain ⟨V,select,sp,li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ s
  choose indices chosen using select
  let X : Fin r→ZVec d := fun i=>powerVector M u (indices i).val
  have same : (fun i=>castVec (X i))=V := funext chosen
  have spans : span ℚ (Set.range fun i=>castVec (X i))=krylov A (castVec u) k := by
    rw [same,sp,krylov_span A M model]
  have g := cramer_representation A M model H u X (same.symm ▸ li) x (spans.symm ▸ G.member)
    (fun i=>G.equations _ (spans ▸ subset_span (Set.mem_range_self i)))
  refine ⟨_,_,g.1,g.2,representation_height M u X k q dim rank ambient hm hu ?_⟩
  intro i j
  apply (power_height M u q dim hm hu (indices i).val j).trans
  exact pow_le_pow_right₀ q (by have hi := (indices i).isLt; omega)

/-- Binary magnitude bound for actual finite executions. B covers the
absolute input entries, with the dimension separately bounded by 2^B. -/
theorem intermediate_bits (h : Product d) (A : Operator d) (realizes : Realizes h A)
    (M : ZMatrix d) (model : IntegralModel A M) (H : SPD A)
    (v : Vec d) (u : ZVec d) (input : coordinates v=castVec u) (k B : Nat)
    (dim : (d:ℤ)≤2^B) (hm : ∀ i j,|M i j|≤2^B) (hu : ∀ i,|u i|≤2^B) :
    ∃ D : ℤ,∃ N : ZVec d,D≠0 ∧
      (D:ℚ) • coordinates (iterate h k (initial v).value).value.x=castVec N ∧
      |D|≤2^(B*(10*(k+1)^2)) ∧ ∀ j,|N j|≤2^(B*(10*(k+1)^2)) := by
  have G := (intermediate h A realizes H v k).2
  rw [input] at G
  simpa only [pow_mul] using galerkin_height A M model H u k _ G
    (one_le_pow₀ (by decide : (1:ℤ)≤2)) dim hm hu

private theorem reduced_size (q : ℚ) {D N : ℤ} (e : Nat) (nz : D≠0)
    (rep : (D:ℚ)*q=N) (d_bound : |D|≤2^e) (n_bound : |N|≤2^e) :
    q.num.natAbs.size≤e+1 ∧ q.den.size≤e+1 := by
  have hd : (D:ℚ)≠0 := by exact_mod_cast nz
  have eq : q=Rat.divInt N D := by
    rw [Rat.divInt_eq_div,eq_div_iff hd,mul_comm]
    exact rep
  obtain ⟨c,hn,hd'⟩ := Rat.num_den_mk nz eq
  have hc : c≠0 := by rintro rfl; simp at hd'; contradiction
  have cp : 1≤|c| := by have := abs_pos.mpr hc; omega
  have bound (m : ℤ) : |m|≤|c*m| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right cp (abs_nonneg m)
  have nle := (bound q.num).trans (hn ▸ n_bound)
  have dle := (bound (q.den:ℤ)).trans (hd' ▸ d_bound)
  have n : q.num.natAbs≤2^e := by
    exact_mod_cast (by simpa only [Int.natCast_natAbs] using nle : (q.num.natAbs:ℤ)≤2^e)
  have d : q.den≤2^e := by exact_mod_cast (by simpa using dle : (q.den:ℤ)≤2^e)
  have lt : 2^e < 2^(e+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨Nat.size_le.mpr (n.trans_lt lt),Nat.size_le.mpr (d.trans_lt lt)⟩

/-- Bit lengths of Lean's stored, reduced rational numerator magnitude and
positive denominator at every coordinate of the k-th iterate. -/
theorem intermediate_encoding (h : Product d) (A : Operator d) (realizes : Realizes h A)
    (M : ZMatrix d) (model : IntegralModel A M) (H : SPD A)
    (v : Vec d) (u : ZVec d) (input : coordinates v=castVec u) (k B : Nat)
    (dim : (d:ℤ)≤2^B) (hm : ∀ i j,|M i j|≤2^B) (hu : ∀ i,|u i|≤2^B) (j : Fin d) :
    let z := coordinates (iterate h k (initial v).value).value.x j
    z.num.natAbs.size≤B*(10*(k+1)^2)+1 ∧ z.den.size≤B*(10*(k+1)^2)+1 := by
  obtain ⟨D,N,nz,rep,dh,nh⟩ := intermediate_bits h A realizes M model H v u input k B dim hm hu
  exact reduced_size _ _ nz (congrFun rep j) dh (nh j)


private theorem scaled_space (A : Operator d) (u : Space d) (s : ℚ) (ne : s≠0) (k : Nat) :
    krylov (s • A) (s • u) k=krylov A u k := by
  have line : span ℚ {s • u}=span ℚ {u} := by
    apply le_antisymm
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact (span ℚ {u}).smul_mem s (mem_span_singleton_self u)
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      have m := (span ℚ {s • u}).smul_mem s⁻¹ (mem_span_singleton_self (s • u))
      simpa [smul_smul,ne] using m
  have maps (U : Submodule ℚ (Space d)) : U.map (s • A)=U.map A := by
    ext v
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨s • y,U.smul_mem _ hy,by simp⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨s⁻¹ • y,U.smul_mem _ hy,by simp [smul_smul,ne]⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [krylov,krylov,ih,line,maps]

private theorem Galerkin.scale {A : Operator d} {u x : Space d} {k : Nat}
    (g : Galerkin A u k x) {s : ℚ} (ne : s≠0) : Galerkin (s • A) (s • u) k x := by
  have eq := scaled_space A u s ne k
  constructor
  · exact eq.symm ▸ g.member
  · intro v hv
    change dotProduct (s • u - s • (A x)) v=0
    rw [←smul_sub,smul_dotProduct,g.equations v (eq ▸ hv),smul_zero]

private theorem SPD.scale {A : Operator d} (p : SPD A) {s : ℚ} (h : 0<s) : SPD (s • A) := by
  constructor
  · intro x y
    simp [LinearMap.smul_apply,smul_dotProduct,dotProduct_smul,p.symmetric]
  · intro x ne
    change 0<dotProduct x (s • A x)
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_pos h (p.positive x ne)

/-- Apply the same bit bound to the unscaled program when a common
positive factor clears both the rational matrix and the right-hand side. -/
theorem intermediate_encoding_scaled (h : Product d) (A : Operator d) (realizes : Realizes h A)
    (s : ℚ) (hs : 0<s) (M : ZMatrix d) (clears : IntegralModel (s • A) M) (H : SPD A)
    (v : Vec d) (u : ZVec d) (input : s • coordinates v=castVec u) (k B : Nat)
    (dim : (d:ℤ)≤2^B) (hm : ∀ i j,|M i j|≤2^B) (hu : ∀ i,|u i|≤2^B) (j : Fin d) :
    let z := coordinates (iterate h k (initial v).value).value.x j
    z.num.natAbs.size≤B*(10*(k+1)^2)+1 ∧ z.den.size≤B*(10*(k+1)^2)+1 := by
  have g := (intermediate h A realizes H v k).2.scale hs.ne'
  rw [input] at g
  obtain ⟨D,N,nz,rep,dh,nh⟩ := galerkin_height (s • A) M clears (H.scale hs) u k _ g
    (one_le_pow₀ (by decide : (1:ℤ)≤2)) dim hm hu
  apply reduced_size _ _ nz (congrFun rep j)
  · simpa only [pow_mul] using dh
  · simpa only [pow_mul] using nh j


end Multiflow.AlgorithmArithmeticCG

