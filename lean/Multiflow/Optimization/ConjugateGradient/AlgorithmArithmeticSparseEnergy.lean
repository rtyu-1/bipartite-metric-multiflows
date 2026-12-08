import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparsePrice

/-! Strict initialization and a coercivity certificate for the physical
length-potential barrier used by the Newton solve. -/
namespace Multiflow.AlgorithmArithmeticSparse
open AlgorithmPrice

def interior (G : Instance) (x : Vec (dimension G)) : Prop := ∀ c∈constraints G,0<slack c x

private theorem terminal_inj (G : Instance) : Function.Injective (terminal G) := by
  intro a b same
  have h := G.terminal_injective same
  have table : ∀ i j : Fin 6, decide (3≤i.val)=decide (3≤j.val) → i.val%3=j.val%3 → i=j := by decide
  exact table a b h.1 (congrArg Fin.val h.2)

private theorem source_ne_target (G : Instance) (k : Fin 15) : source G k ≠ target G k :=
  fun eq => (pairTable_valid.1 k).ne (terminal_inj G eq)

private theorem metric_le : ∀ k : Fin 15,metric k≤4 := by decide

def startPotential (G : Instance) (k : Fin 15) (v : Fin G.nV) : ℚ :=
  if v=source G k then 6 else if v=target G k then 1 else 3

def start (G : Instance) : Vec (dimension G) :=
  Vector.ofFn fun i => match (coords G).symm i with
  | .inl _ => 7
  | .inr (k,v) => startPotential G k v

@[simp] theorem start_len (G : Instance) (e : Fin G.nE) : (start G)[(lenVar G e).val]=7 := by
  simp [start,lenVar]
@[simp] theorem start_pot (G : Instance) (k : Fin 15) (v : Fin G.nV) :
    (start G)[(potVar G k v).val]=startPotential G k v := by simp [start,potVar]

private theorem start_range (G : Instance) (k : Fin 15) (v : Fin G.nV) :
    1≤startPotential G k v ∧ startPotential G k v≤6 := by unfold startPotential; split_ifs <;> norm_num

private theorem start_box (G : Instance) (i : Fin (dimension G)) : 0<(start G)[i.val] ∧ (start G)[i.val]<8 := by
  obtain ⟨a,rfl⟩ := (coords G).surjective i
  rcases a with e|⟨k,v⟩
  · change 0<(start G)[(lenVar G e).val] ∧ (start G)[(lenVar G e).val]<8
    rw [start_len]; norm_num
  · change 0<(start G)[(potVar G k v).val] ∧ (start G)[(potVar G k v).val]<8
    rw [start_pot]; have h := start_range G k v; constructor <;> linarith [h.1,h.2]

theorem start_interior (G : Instance) : interior G (start G) := by
  intro c hc
  rcases List.mem_append.mp hc with geometry|boxes
  · obtain ⟨k,_,row⟩ := List.mem_flatMap.mp geometry
    rcases List.mem_cons.mp row with rfl|liprow
    · simp only [separate_slack,start_pot,startPotential,if_pos rfl,if_true,if_neg (source_ne_target G k).symm]
      have h : (metric k:ℚ)≤4 := by exact_mod_cast metric_le k
      linarith
    · obtain ⟨e,_,lr⟩ := List.mem_flatMap.mp liprow
      have u := start_range G k (G.edge e).1
      have v := start_range G k (G.edge e).2
      rcases List.mem_cons.mp lr with rfl|lr
      · simp only [lip_slack,start_len,start_pot,if_false,Bool.false_eq_true];linarith [u.1,u.2,v.1,v.2]
      · have := List.mem_singleton.mp lr
        subst c; simp only [lip_slack,start_len,start_pot,if_true];linarith [u.1,u.2,v.1,v.2]
  · obtain ⟨i,_,row⟩ := List.mem_flatMap.mp boxes
    rcases List.mem_cons.mp row with rfl|one
    · simpa using (start_box G i).1
    · obtain rfl := List.mem_singleton.mp one
      rw [upper_slack]
      linarith [(start_box G i).2]

def pairing (p q : Vec d) : ℚ := ∑ i : Fin d,p[i.val]*q[i.val]
def contribution (p q : Vec d) (r : WeightedRow d) : ℚ :=
  rowDot r.terms p * rowDot r.terms q / (r.slack*r.slack)

theorem pairing_product (rs : List (WeightedRow d)) (p q : Vec d) :
    pairing p (product rs q).value=(rs.map (contribution p q)).sum := by
  simp only [pairing,product_value]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]
    congr 1
    simp only [contribution,action,rowDot_eq r.terms p,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem pairing_symmetric (rs : List (WeightedRow d)) (p q : Vec d) :
    pairing p (product rs q).value=pairing q (product rs p).value := by
  rw [pairing_product,pairing_product]
  congr 1
  apply List.map_congr_left
  intro r _
  simp [contribution,mul_comm]

private theorem contribution_nn (p : Vec d) (r : WeightedRow d) : 0≤contribution p p r :=
  div_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem interior_box (G : Instance) {x : Vec (dimension G)} (h : interior G x) (i : Fin (dimension G)) :
    0<x[i.val] ∧ x[i.val]<8 := by
  have box (c : Constraint _) (hm : c∈[lower i,upper i]) : c∈constraints G :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hm⟩)
  have lo := h _ (box _ (List.mem_cons_self : lower i ∈ _))
  have hi := h _ (box (upper i) (by simp))
  rw [lower_slack] at lo
  rw [upper_slack] at hi
  exact ⟨lo,by linarith⟩

private theorem lower_charge {x : Vec d} (p : Vec d) (i : Fin d) (lo : 0<x[i.val]) (hi : x[i.val]<8) :
    p[i.val]*p[i.val]/64 ≤ contribution p p (weighted x (lower i)) := by
  change _ ≤ (rowDot (lower i).terms p * rowDot (lower i).terms p) / (slack (lower i) x * slack (lower i) x)
  rw [lower_slack]
  simp only [lower,rowDot,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero,
    scalar,if_true,one_mul]
  apply div_le_div_of_nonneg_left (mul_self_nonneg _) (mul_pos lo lo)
  nlinarith [mul_pos (by linarith : 0<8-x[i.val]) (by linarith : 0<8+x[i.val])]

/-- Both box rows are present in every coordinate. The positive lower-box
row by itself prices at least 1/64 of each squared coordinate. -/
theorem coercive (G : Instance) {x : Vec (dimension G)} (h : interior G x) (p : Vec (dimension G)) :
    pairing p p / 64 ≤ pairing p (product (pricingRows G x) p).value := by
  rw [pairing_product]
  let f := fun c : Constraint (dimension G) => contribution p p (weighted x c)
  have nonneg (cs : List (Constraint (dimension G))) : 0≤(cs.map f).sum :=
    List.sum_nonneg fun y hy => by obtain ⟨c,_,rfl⟩ := List.mem_map.mp hy; exact contribution_nn ..
  have boxes (xs : List (Fin (dimension G))) :
      (xs.map (fun i=>p[i.val]*p[i.val]/64)).sum ≤ ((xs.flatMap (fun i=>[lower i,upper i])).map f).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have pair := interior_box G h a
      have lower := lower_charge (x:=x) p a pair.1 pair.2
      have upper : 0≤f (upper a) := contribution_nn ..
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
      change _≤f _+(f _+_)
      change _≤f _ at lower
      linarith
  have b := boxes (List.finRange (dimension G))
  have geo := nonneg (geometry G)
  change _ ≤ (((constraints G).map (weighted x)).map (contribution p p)).sum
  rw [List.map_map]
  change _ ≤ ((constraints G).map f).sum
  rw [constraints,List.map_append,List.sum_append]
  apply le_trans _ (le_add_of_nonneg_left geo)
  convert b using 1
  unfold pairing
  simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [←List.toFinset_finRange (dimension G),List.sum_toFinset _ (List.nodup_finRange _)]

/-- A nonzero rational direction has strictly positive curvature. -/
theorem positive_direction (G : Instance) {x : Vec (dimension G)} (h : interior G x)
    (p : Vec (dimension G)) (nz : ∃ i : Fin (dimension G),p[i.val]≠0) :
    0<pairing p (product (pricingRows G x) p).value := by
  obtain ⟨i,hi⟩ := nz
  have le := Finset.single_le_sum (f:=fun j : Fin (dimension G)=>p[j.val]*p[j.val])
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have pp : 0<pairing p p := lt_of_lt_of_le (mul_self_pos.mpr hi) le
  exact lt_of_lt_of_le (div_pos pp (by norm_num)) (coercive G h p)

end Multiflow.AlgorithmArithmeticSparse
