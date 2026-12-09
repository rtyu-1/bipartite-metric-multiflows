import Multiflow.Optimization.Pricing.AlgorithmArithmeticSchedule

/-! Initialize the decreasing phase with the auxiliary objective computed
by the same sparse gradient routine as the Newton solver. -/
namespace Multiflow.AlgorithmArithmeticSparse.Newton
open AlgorithmArithmeticCG (coordinates)

/-- Compute the gradient sum Σaᵢ/sᵢ by passing the zero objective to the
existing physical right-hand-side kernel. -/
def auxiliaryWork (G : Instance) (x : Vec (dimension G)) : Work (Vec (dimension G)) :=
  (prepare x (constraints G)).bind fun rows => rhs rows (Vector.replicate _ 0)

def auxiliary (G : Instance) (x : Vec (dimension G)) : Vec (dimension G) :=
  (auxiliaryWork G x).value

theorem auxiliary_coord (G : Instance) (x : Vec (dimension G)) (i : Fin (dimension G)) :
    (auxiliary G x)[i.val] = ((pricingRows G x).map (fun r=>coefficient r.terms i/r.slack)).sum := by
  simp [auxiliary,auxiliaryWork,Work.bind,(prepare_spec x _).1,rhs_value,pricingRows]

theorem auxiliary_ops (G : Instance) (x : Vec (dimension G)) :
    (auxiliaryWork G x).ops = 2*(45+124*G.nE+60*G.nV)+dimension G := by
  have es : entries (pricingRows G x)=30+90*G.nE+2*dimension G := by
    simpa only [pricingRows,entries,List.map_map,Function.comp_def,weighted] using entries_count G
  have len : (pricingRows G x).length=15+30*G.nE+2*dimension G := by simp [pricingRows]
  simp only [auxiliaryWork,Work.bind,prepare_pricing_ops,(prepare_spec x _).1,rhs_ops]
  change _+(dimension G+entries (pricingRows G x)+(pricingRows G x).length)=_
  rw [es,len]
  unfold dimension
  omega

theorem auxiliary_energy (G : Instance) {x : Vec (dimension G)} (h : interior G x) :
    energy G x (direction G x (auxiliary G x)).value = 0 := by
  let y := (direction G x (auxiliary G x)).value
  have zero (i : Fin (dimension G)) : (product (pricingRows G x) y).value[i.val] = 0 := by
    calc
      _ = operator (pricingRows G x) (coordinates y) i := congrFun (realizes _ _) i
      _ = 0 := by rw [direction_correct G h,auxiliary_coord];ring
  rw [energy_eq]
  change pairing y (product (pricingRows G x) y).value=0
  simp only [pairing,zero,mul_zero,Finset.sum_const_zero]

theorem auxiliary_direction (G : Instance) {x : Vec (dimension G)} (h : interior G x) :
    (direction G x (auxiliary G x)).value=Vector.replicate _ 0 := by
  let y := (direction G x (auxiliary G x)).value
  have eqn := auxiliary_energy G h
  rw [energy_eq] at eqn
  ext i hi
  rw [Vector.getElem_replicate]
  by_contra nz
  exact (positive_direction G h y ⟨⟨i,hi⟩,nz⟩).ne' eqn

theorem auxiliary_centered (G : Instance) :
    Schedule.Centered G (start G,auxiliary G (start G)) := by
  refine ⟨start_interior G,?_⟩
  change energy G (start G) (direction G (start G) (auxiliary G (start G))).value ≤ 1/64
  rw [auxiliary_energy G (start_interior G)]
  norm_num

private theorem start_integer (G : Instance) (i : Fin (dimension G)) :
    ∃ z : ℤ, (start G)[i.val]=z := by
  obtain ⟨a,rfl⟩ := (coords G).surjective i
  rcases a with e|⟨k,v⟩
  · exact ⟨7, start_len G e⟩
  · change ∃ z : ℤ, (start G)[(potVar G k v).val]=z
    rw [start_pot]
    unfold startPotential
    split_ifs
    · exact ⟨6,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩

private theorem start_dot_integer (G : Instance) (ts : Terms (dimension G)) :
    ∃ z : ℤ, rowDot ts (start G)=z := by
  induction ts with
  | nil => exact ⟨0,rfl⟩
  | cons t ts ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := start_integer G t.1
    change ∃ a : ℤ, scalar t.2*(start G)[t.1.val]+rowDot ts (start G)=a
    rw [hw,hz]
    cases h : t.2
    · exact ⟨-w+z, by simp [scalar]⟩
    · exact ⟨w+z, by simp [scalar]⟩

private theorem rhs_integer (G : Instance) (c : Constraint (dimension G)) (h : c∈constraints G) :
    ∃ z : ℤ,c.rhs=z := by
  rcases List.mem_append.mp h with geo|boxes
  · obtain ⟨k,_,hc⟩ := List.mem_flatMap.mp geo
    rcases List.mem_cons.mp hc with rfl|lr
    · exact ⟨metric k,by norm_cast⟩
    · obtain ⟨e,_,p⟩ := List.mem_flatMap.mp lr
      rcases List.mem_cons.mp p with rfl|p
      · exact ⟨0,rfl⟩
      · obtain rfl := List.mem_singleton.mp p
        exact ⟨0,rfl⟩
  · obtain ⟨i,_,p⟩ := List.mem_flatMap.mp boxes
    rcases List.mem_cons.mp p with rfl|p
    · exact ⟨0,rfl⟩
    · obtain rfl := List.mem_singleton.mp p
      exact ⟨-8,rfl⟩

theorem start_slack (G : Instance) (c : Constraint (dimension G)) (h : c∈constraints G) :
    1≤slack c (start G) := by
  obtain ⟨z,hz⟩ := start_dot_integer G c.terms
  obtain ⟨w,hw⟩ := rhs_integer G c h
  have pos := start_interior G c h
  simp only [slack,hz,hw,←Int.cast_sub] at pos ⊢
  have positive : (0:ℤ)<z-w := by exact_mod_cast pos
  exact_mod_cast (show (1:ℤ)≤z-w by omega)

private theorem coefficient_abs (ts : Terms d) (i : Fin d) :
    |coefficient ts i|≤ts.length := by
  induction ts with
  | nil => simp [coefficient]
  | cons t ts ih =>
    let a : ℚ := if t.1=i then scalar t.2 else 0
    have ha : |a|≤1 := by dsimp [a,scalar];split_ifs <;> norm_num
    change |a+coefficient ts i|≤(ts.length+1 : Nat)
    push_cast
    linarith [abs_add_le a (coefficient ts i),ha,ih]

private theorem sum_abs_bound (rs : List (WeightedRow d)) (i : Fin d)
    (minimum : ∀ r∈rs,1≤r.slack) :
    |(rs.map (fun r=>coefficient r.terms i/r.slack)).sum| ≤ entries rs := by
  induction rs with
  | nil => simp [entries]
  | cons r rs ih =>
    have hr := minimum r (List.mem_cons_self ..)
    have bound := ih fun s hs=>minimum s (List.mem_cons_of_mem _ hs)
    have one : |coefficient r.terms i/r.slack|≤r.terms.length := by
      rw [abs_div,abs_of_pos (show 0<r.slack by linarith)]
      apply (div_le_iff₀ (show 0<r.slack by linarith)).mpr
      have h := mul_le_mul_of_nonneg_left hr (show 0≤(r.terms.length:ℚ) by positivity)
      rw [mul_one] at h
      exact (coefficient_abs _ _).trans h
    change |coefficient r.terms i/r.slack+_| ≤ ((r.terms.length+entries rs : Nat):ℚ)
    rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add one bound)

/-- The signed entries in one column cost at most one per stored occurrence,
since the explicit initial slacks are positive integers. -/
theorem auxiliary_start_abs (G : Instance) (i : Fin (dimension G)) :
    |(auxiliary G (start G))[i.val]| ≤ ((30+90*G.nE+2*dimension G : Nat):ℚ) := by
  have es : entries (pricingRows G (start G))=30+90*G.nE+2*dimension G := by
    simpa only [pricingRows,entries,List.map_map,Function.comp_def,weighted] using entries_count G
  rw [auxiliary_coord,←es]
  apply sum_abs_bound
  intro r hr
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp hr
  exact start_slack G c h

theorem auxiliary_start_norm (G : Instance) :
    let q := auxiliary G (start G)
    pairing q q ≤ (dimension G : ℚ)*((30+90*G.nE+2*dimension G:Nat):ℚ)^2 := by
  let q := auxiliary G (start G)
  let b : ℚ := ((30+90*G.nE+2*dimension G : Nat):ℚ)
  have h (i : Fin (dimension G)) : q[i.val]*q[i.val] ≤ b^2 := by
    have le : |q[i.val]| ≤ b := auxiliary_start_abs G i
    have z := pow_le_pow_left₀ (abs_nonneg _) le 2
    rw [sq_abs] at z
    simpa only [pow_two] using z
  calc
    _ ≤ ∑ _i : Fin (dimension G),b^2 := Finset.sum_le_sum (fun i _=>h i)
    _ = _ := by simp [b]

end Multiflow.AlgorithmArithmeticSparse.Newton
