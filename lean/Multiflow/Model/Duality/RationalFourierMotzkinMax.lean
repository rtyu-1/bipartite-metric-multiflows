import Multiflow.Model.Duality.RationalFourierMotzkin

/-! Exact rational optimization with Fourier–Motzkin elimination. Retain
the objective coordinate until the last projection, choose the tightest
upper bound, and back-substitute to recover an optimal point. -/
namespace Multiflow.RationalFourierMotzkin
open private project restore upper tail cut valid_project valid_restore
  from Multiflow.Model.Duality.RationalFourierMotzkin

private theorem value_one (r : Row 1) (x : Fin 1 → ℚ) :
    r.value x = r.constant + r.coeff 0 * x 0 := by simp [Row.value]

private theorem cut_one (r : Row 1) (y : Fin 0 → ℚ) :
    cut r y = -r.constant / r.coeff 0 := by simp [cut,tail,Row.value]

private abbrev Valid (rs : List (Row d)) (x : Fin d → ℚ) := ∀ r ∈ rs, 0 ≤ r.value x

private abbrev Best (rs : List (Row (d+1))) :=
  {x : Fin (d+1) → ℚ // Valid rs x ∧ ∀ y, Valid rs y → y (Fin.last d) ≤ x (Fin.last d)}

private def maximizeOne (rs : List (Row 1)) (existsPoint : ∃ x, Valid rs x)
    (bounded : ∃ K, ∀ x, Valid rs x → x (Fin.last 0) ≤ K) : Best rs := by
  let y : Fin 0 → ℚ := Fin.elim0
  let highs := (upper rs y).toFinset
  have has : highs.Nonempty := by
    by_contra empty
    obtain ⟨z,hz⟩ := existsPoint
    obtain ⟨K,cap⟩ := bounded
    let t := max K (z 0) + 1
    have grown : z 0 ≤ t := by dsimp [t]; linarith only [le_max_right K (z 0)]
    have up (r : Row 1) (mem : r∈rs) : 0 ≤ r.coeff 0 := by
      by_contra! neg
      exact empty ⟨cut r y,List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨r,List.mem_filter.mpr ⟨mem,decide_eq_true neg⟩,rfl⟩)⟩
    have legal : Valid rs (fun _ => t) := by
      intro r hr
      have prev := hz r hr
      rw [value_one] at prev ⊢
      exact prev.trans (add_le_add_left (mul_le_mul_of_nonneg_left grown (up r hr)) _)
    have bad := cap (fun _ => t) legal
    dsimp only [t] at bad
    linarith only [bad,le_max_left K (z 0)]
  let top := highs.min' has
  have major (z : Fin 1 → ℚ) (hz : Valid rs z) : z 0 ≤ top := by
    have mem := List.mem_toFinset.mp (Finset.min'_mem highs has)
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    obtain ⟨hr,sgn⟩ := List.mem_filter.mp hr
    have high : r.coeff 0 < 0 := of_decide_eq_true sgn
    have atZ := hz r hr
    rw [value_one] at atZ
    change z 0 ≤ highs.min' has
    rw [←eq,cut_one,le_div_iff_of_neg high]
    linarith only [atZ]
  refine ⟨fun _ => top,?_,fun z hz => major z hz⟩
  obtain ⟨z,hz⟩ := existsPoint
  intro r hr
  rw [value_one]
  by_cases neg : r.coeff 0 < 0
  · have incl : cut r y ∈ highs := List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true neg⟩,rfl⟩)
    have lead : top ≤ cut r y := Finset.min'_le _ _ incl
    rw [cut_one,le_div_iff_of_neg neg] at lead
    linarith only [lead]
  · have prev := hz r hr
    rw [value_one] at prev
    exact prev.trans (add_le_add_left (mul_le_mul_of_nonneg_left (major z hz) (le_of_not_gt neg)) _)

private abbrev readVec (v : Vector ℚ d) (i : Fin d) := v[i.val]

private def maximizeStored : {d : ℕ} → (rs : List (Row (d+1))) →
    (∃ x, Valid rs x) → (∃ K, ∀ x, Valid rs x → x (Fin.last d) ≤ K) →
    {v : Vector ℚ (d+1) // Valid rs (readVec v) ∧
      ∀ y, Valid rs y → y (Fin.last d) ≤ readVec v (Fin.last d)}
  | 0, rs, point, bounded => by
    let result := maximizeOne rs point bounded
    refine ⟨Vector.ofFn result.val,?_,?_⟩
    · simpa only [readVec,Vector.getElem_ofFn,Fin.eta] using result.property.1
    · simpa only [readVec,Vector.getElem_ofFn,Fin.eta] using result.property.2
  | d+1, rs, point, bounded => by
    have drop (x : Fin ((d+1)+1) → ℚ) (ok : Valid rs x) : Valid (project rs) (Fin.tail x) :=
      valid_project rs (x 0) _ ((Fin.cons_self_tail x).symm ▸ ok)
    have point' : ∃ y, Valid (project rs) y := by
      obtain ⟨x,hx⟩ := point
      exact ⟨Fin.tail x,drop x hx⟩
    have bounded' : ∃ K, ∀ y, Valid (project rs) y → y (Fin.last d) ≤ K := by
      obtain ⟨K,hK⟩ := bounded
      refine ⟨K,fun y hy => ?_⟩
      exact hK (restore rs y) (valid_restore rs y hy)
    let result := maximizeStored (project rs) point' bounded'
    let lifted := restore rs (readVec result.val)
    have eq : readVec (Vector.ofFn lifted) = lifted := by funext i; exact Vector.getElem_ofFn i.isLt
    refine ⟨Vector.ofFn lifted,?_,?_⟩
    · rw [eq]
      exact valid_restore rs (readVec result.val) result.property.1
    · intro x hx
      rw [eq]
      exact result.property.2 (Fin.tail x) (drop x hx)

/-- Optimize the last coordinate of any nonempty rational polyhedron on
which that coordinate is bounded above. Both promises are proof arguments.
The algorithm performs a single elimination pass and stores each lifted
coordinate vector before the next back-substitution. -/
def maximizeLast {d : ℕ} (rs : List (Row (d+1)))
    (point : ∃ x, ∀ r ∈ rs, 0 ≤ r.value x)
    (bounded : ∃ K, ∀ x, (∀ r ∈ rs, 0 ≤ r.value x) → x (Fin.last d) ≤ K) :
    {x : Fin (d+1) → ℚ // (∀ r ∈ rs, 0 ≤ r.value x) ∧
      ∀ y, (∀ r ∈ rs, 0 ≤ r.value y) → y (Fin.last d) ≤ x (Fin.last d)} :=
  let answer := maximizeStored rs point bounded
  ⟨readVec answer.val,answer.property⟩

end Multiflow.RationalFourierMotzkin
