import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparseDual

/-! A minimizing Γ label constructs an optimal rational point of the
specific compact length LP consumed by the Newton kernels. -/
namespace Multiflow.AlgorithmArithmeticSparse
open AlgorithmPrice Gamma

def metricPoint (G : Instance) (f : Fin G.nV → Label) : Vec (dimension G) :=
  Vector.ofFn fun i => match (coords G).symm i with
  | .inl e => (dist (f (G.edge e).1) (f (G.edge e).2) : ℚ)
  | .inr (k,v) => (dist (f v) (arm (pairTable[k.val]).2) : ℚ)

@[simp] theorem metricPoint_len (G : Instance) (f : Fin G.nV→Label) (e : Fin G.nE) :
    (metricPoint G f)[(lenVar G e).val]=dist (f (G.edge e).1) (f (G.edge e).2) := by
  simp [metricPoint,lenVar]

@[simp] theorem metricPoint_pot (G : Instance) (f : Fin G.nV→Label) (k : Fin 15) (v : Fin G.nV) :
    (metricPoint G f)[(potVar G k v).val]=dist (f v) (arm (pairTable[k.val]).2) := by
  simp [metricPoint,potVar]

private theorem bounded {G : Instance} (f : Fin G.nV→Label) (i : Fin (dimension G)) :
    0≤(metricPoint G f)[i.val] ∧ (metricPoint G f)[i.val]≤8 := by
  have bound : ∀ a b : Label,dist a b≤8 := by decide +kernel
  obtain ⟨u,rfl⟩ := (coords G).surjective i
  rcases u with e|⟨k,v⟩
  · change 0≤(metricPoint G f)[(lenVar G e).val] ∧ (metricPoint G f)[(lenVar G e).val]≤8
    rw [metricPoint_len];exact ⟨Nat.cast_nonneg _,by exact_mod_cast bound _ _⟩
  · change 0≤(metricPoint G f)[(potVar G k v).val] ∧ (metricPoint G f)[(potVar G k v).val]≤8
    rw [metricPoint_pot];exact ⟨Nat.cast_nonneg _,by exact_mod_cast bound _ _⟩

theorem metricPoint_feasible {G : Instance} {f : Fin G.nV→Label} (pin : NaturalPins G f) :
    Feasible G (metricPoint G f) := by
  intro c hc
  rcases List.mem_append.mp hc with geom|boxes
  · obtain ⟨k,_,row⟩ := List.mem_flatMap.mp geom
    rcases List.mem_cons.mp row with rfl|other
    · rw [separate_slack,metricPoint_pot,metricPoint_pot]
      rw [source,target,natural_at pin,natural_at pin,(dist_eq_zero _ _).mpr rfl]
      simp [metric]
    · obtain ⟨e,_,lg⟩ := List.mem_flatMap.mp other
      let a := f (G.edge e).1
      let b := f (G.edge e).2
      let z := arm (pairTable[k.val]).2
      have fwd : (dist a z:ℚ)≤(dist a b:ℚ)+(dist b z:ℚ) := by exact_mod_cast dist_triangle a b z
      have rev : (dist b z:ℚ)≤(dist a b:ℚ)+(dist a z:ℚ) := by
        rw [dist_symm a b];exact_mod_cast dist_triangle b a z
      rcases List.mem_cons.mp lg with rfl|lg
      · simp only [lip_slack,Bool.false_eq_true,if_false,metricPoint_len,metricPoint_pot]
        change 0≤(dist a b:ℚ)-dist a z+dist b z;linarith
      · obtain rfl := List.mem_singleton.mp lg
        simp only [lip_slack,if_true,metricPoint_len,metricPoint_pot]
        change 0≤(dist a b:ℚ)+dist a z-dist b z;linarith
  · obtain ⟨i,_,row⟩ := List.mem_flatMap.mp boxes
    have b := bounded f i
    rcases List.mem_cons.mp row with rfl|row
    · simpa using b.1
    · obtain rfl := List.mem_singleton.mp row
      rw [upper_slack];linarith [b.2]

theorem metricPoint_value {G : Instance} (f : Fin G.nV→Label) (c : Fin G.nE→ℚ) :
    objective G c (metricPoint G f) = AlgorithmPrice.cost G c f := by
  simp [objective,AlgorithmPrice.cost]

/-- The computed oracle value is the minimum of the concrete rational
feasible region. The Γ sufficiency input is the same as in the constructor. -/
theorem compact_optimum (L : FreeLP) (gamma : CriterionSufficient) (G : Instance)
    (c : Fin G.nE→ℚ) (nn : ∀ e,0≤c e) :
    (∃ x : Vec (dimension G),Feasible G x ∧ objective G c x=L.value G c) ∧
      ∀ x : Vec (dimension G),Feasible G x → L.value G c≤objective G c x := by
  obtain ⟨f,pin,score⟩ := L.attained gamma nn
  exact ⟨⟨metricPoint G f,metricPoint_feasible pin,(metricPoint_value f c).trans score⟩,
    fun x hx=>free_value_le L c nn hx⟩

end Multiflow.AlgorithmArithmeticSparse
