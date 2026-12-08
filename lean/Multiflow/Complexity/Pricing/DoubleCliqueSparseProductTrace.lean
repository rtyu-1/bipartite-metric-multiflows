import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse

/-! The sparse Hessian product reads signed entries in order. Its scalar
writes can be recovered without forming a dense matrix, including repeated
entries in the same coordinate. There is exactly one write per charged
field operation. -/
namespace Multiflow.AlgorithmArithmeticSparse.ProductTrace

def gatherWrites (x : Vec d) : Terms d → ℚ → List ℚ
  | [], _ => []
  | e :: es, acc =>
    let z := (op e.2 acc x[e.1.val]).value
    z :: gatherWrites x es z

def scatterWrites (q : ℚ) : Terms d → Vec d → List ℚ
  | [], _ => []
  | e :: es, y =>
    let z := (op e.2 y[e.1.val] q).value
    z :: scatterWrites q es (y.set e.1.val z)

def rowWrites (x : Vec d) (r : WeightedRow d) (y : Vec d) : List ℚ :=
  let dot := (gather x r.terms 0).value
  let sq := (times r.slack r.slack).value
  let weight := (quotient dot sq).value
  gatherWrites x r.terms 0 ++ sq :: weight :: scatterWrites weight r.terms y

def writes (x : Vec d) : List (WeightedRow d) → Vec d → List ℚ
  | [], _ => []
  | r :: rs, y =>
    rowWrites x r y ++ writes x rs (update x r y).value

private theorem gather_length (x : Vec d) (es : Terms d) (acc : ℚ) :
    (gatherWrites x es acc).length = es.length := by
  induction es generalizing acc with
  | nil => rfl
  | cons e es ih => simp [gatherWrites, ih]

private theorem scatter_length (q : ℚ) (es : Terms d) (y : Vec d) :
    (scatterWrites q es y).length = es.length := by
  induction es generalizing y with
  | nil => rfl
  | cons e es ih => simp [scatterWrites, ih]

theorem writes_length (x : Vec d) (rs : List (WeightedRow d)) (y : Vec d) :
    (writes x rs y).length = (evaluate x rs y).ops := by
  induction rs generalizing y with
  | nil => rfl
  | cons r rs ih =>
    simp only [writes, List.length_append, rowWrites, List.length_cons, gather_length,
      scatter_length, ih, evaluate, Work.bind, (update_spec x r y).2]
    omega

theorem gather_prefix {x : Vec d} {es : Terms d} {acc z : ℚ}
    (mem : z ∈ gatherWrites x es acc) :
    ∃ t, z = (gather x (es.take t) acc).value := by
  induction es generalizing acc with
  | nil => simp [gatherWrites] at mem
  | cons e es ih =>
    rcases List.mem_cons.mp mem with first | tail
    · exact ⟨1, first⟩
    · obtain ⟨t, eq⟩ := ih tail
      exact ⟨t+1, eq⟩

theorem scatter_prefix {q : ℚ} {es : Terms d} {y : Vec d} {z : ℚ}
    (mem : z ∈ scatterWrites q es y) :
    ∃ (t : ℕ) (i : Fin d), z = (scatter q (es.take t) y).value[i.val] := by
  induction es generalizing y with
  | nil => simp [scatterWrites] at mem
  | cons e es ih =>
    rcases List.mem_cons.mp mem with first | tail
    · refine ⟨1, e.1, ?_⟩
      simpa [scatter, Work.bind] using first
    · obtain ⟨t, i, eq⟩ := ih tail
      exact ⟨t+1, i, eq⟩

/-- Identify a row by its original position, even if two rows have the
same coefficients. Its incoming vector includes exactly the preceding rows. -/
theorem row_at_write {α : Type} {toRow : α → WeightedRow d} {rs : List α}
    {x y : Vec d} {z : ℚ} (mem : z ∈ writes x (rs.map toRow) y) :
    ∃ (r : α) (u : ℕ), r ∈ rs ∧
      z ∈ rowWrites x (toRow r) (evaluate x ((rs.take u).map toRow) y).value := by
  induction rs generalizing y with
  | nil => simp [writes] at mem
  | cons a rs ih =>
    rcases List.mem_append.mp mem with head | tail
    · exact ⟨a, 0, List.mem_cons_self, head⟩
    · obtain ⟨r, u, hr, hz⟩ := ih tail
      exact ⟨r, u+1, .tail _ hr, hz⟩

end Multiflow.AlgorithmArithmeticSparse.ProductTrace
