import Multiflow.Complexity.Pricing.DoubleCliqueHessianWrites

/-! Ordered scalar results of an actual conjugate-gradient solve. For a
comparison the entry is the tested residual norm. A zero norm terminates
the trace immediately, just as it terminates the production loop. -/
namespace Multiflow.DoubleClique.CGWrites

open Multiflow.AlgorithmArithmeticCG
open OptimizedPricing OptimizedPricing.SparseNewton GeneratorRootBits RecursiveInputRegisters
open private active from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private dot_fit step_fit from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
open private HessianWrites.bounded HessianWrites.newton_read from Multiflow.Complexity.Pricing.DoubleCliqueHessianWrites

private def dotWrites (x y : Vec d) : List (Fin d) → List ℚ
  | [] => []
  | j::js => dotWrites x y js ++ [x[j]*y[j], (dotList x y (j::js)).value]

private theorem dot_length (x y : Vec d) (js : List (Fin d)) :
    (dotWrites x y js).length = 2*js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [dotWrites, ih]; omega

private theorem dot_read {x y : Vec d} {js : List (Fin d)} (small : js.length ≤ d)
    {z : ℚ} (hz : z ∈ dotWrites x y js) : DotRead x y z := by
  induction js with
  | nil => simp [dotWrites] at hz
  | cons j js ih =>
    rcases List.mem_append.mp hz with tail | head
    · exact ih (by simpa using (Nat.le_succ js.length).trans small) tail
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at head
      rcases head with eq|eq
      · exact eq ▸ DotRead.product j
      · exact eq ▸ DotRead.sum _ small

private def updates (d : ℕ) (term result : Fin d → ℚ) :=
  (List.finRange d).flatMap fun j => [term j,result j]

private theorem updates_length (d : ℕ) (t r : Fin d → ℚ) :
    (updates d t r).length = 2*d := by
  have aux (js : List (Fin d)) : (js.flatMap fun j => [t j,r j]).length = 2*js.length := by
    induction js with
    | nil => rfl
    | cons j js ih => simp [ih]; omega
  simpa [updates] using aux (List.finRange d)

private theorem updates_mem {t r : Fin d → ℚ} {z : ℚ} (hz : z ∈ updates d t r) :
    ∃ j, z=t j ∨ z=r j := by
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hz
  exact ⟨j,by simpa using h⟩

private def stepWrites (h : Product d) (matrix : Vec d → List ℚ) (s : State d) : List ℚ :=
  let ap := (h s.p).value
  let next := (step h s).value
  let a := s.rho / (dot s.p ap).value
  let b := next.rho / s.rho
  matrix s.p ++ dotWrites s.p ap (List.finRange d) ++ [a] ++
    updates d (fun j => a * s.p[j]) (coordinates next.x) ++
    updates d (fun j => a * ap[j]) (coordinates next.r) ++
    dotWrites next.r next.r (List.finRange d) ++ [b] ++
    updates d (fun j => b * s.p[j]) (coordinates next.p)

private theorem step_length (h : Product d) (matrix : Vec d → List ℚ)
    (cost : ∀ x, (matrix x).length=(h x).ops) (s : State d) :
    (stepWrites h matrix s).length = (step h s).ops := by
  simp only [stepWrites, List.length_append, cost, dot_length, List.length_finRange,
    List.length_cons, List.length_nil, updates_length, step_ops]
  omega

private theorem step_read {h : Product d} {matrix : Vec d → List ℚ} {s : State d} {z : ℚ}
    (hz : z ∈ stepWrites h matrix s) : z ∈ matrix s.p ∨ StepRead h s z := by
  simp only [stepWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with ((((((hm|hd)|ha)|hx)|hr)|hn)|hb)|hp
  · exact Or.inl hm
  · exact .inr (.inner (dot_read (by simp) hd))
  · exact .inr (ha ▸ .alpha)
  · obtain ⟨j,hj|hj⟩ := updates_mem hx
    · exact .inr (hj ▸ .scaledSearch j)
    · exact .inr (hj ▸ .nextX j)
  · obtain ⟨j,hj|hj⟩ := updates_mem hr
    · exact .inr (hj ▸ .scaledImage j)
    · exact .inr (hj ▸ .nextR j)
  · exact .inr (.norm (dot_read (by simp) hn))
  · exact .inr (hb ▸ .beta)
  · obtain ⟨j,hj|hj⟩ := updates_mem hp
    · exact .inr (hj ▸ .recurrentTerm j)
    · exact .inr (hj ▸ .nextP j)

private def loop (h : Product d) (matrix : Vec d → List ℚ) : ℕ → State d → List ℚ
  | 0, _ => []
  | f+1, s =>
    if s.rho=0 then [s.rho] else
      s.rho :: (stepWrites h matrix s ++ loop h matrix f (step h s).value)

private theorem loop_length (h : Product d) (matrix : Vec d → List ℚ)
    (cost : ∀ x, (matrix x).length=(h x).ops) (fuel : ℕ) (s : State d) :
    (loop h matrix fuel s).length = (iterate h fuel s).ops := by
  induction fuel generalizing s with
  | zero => rfl
  | succ f ih =>
    by_cases stop : s.rho=0
    · simp [loop,iterate,stop]
    · simp only [loop,iterate,if_neg stop,List.length_cons,List.length_append,
        step_length _ _ cost, ih]
      omega

private def allWrites (h : Product d) (matrix : Vec d → List ℚ) (b : Vec d) :=
  dotWrites b b (List.finRange d) ++ loop h matrix d (initial b).value

private theorem all_length (h : Product d) (matrix : Vec d → List ℚ)
    (cost : ∀ x, (matrix x).length=(h x).ops) (b : Vec d) :
    (allWrites h matrix b).length = (AlgorithmArithmeticCG.solve h b).ops := by
  simp only [allWrites, List.length_append, dot_length, List.length_finRange,
    loop_length _ _ cost, AlgorithmArithmeticCG.solve, initial, dot_ops]

/-- Classify the writes of an early-terminating execution by their live
iteration. The zero guard is the initial or most recently computed norm. -/
private theorem reads (P : ℚ → Prop) (h : Product d) (matrix : Vec d → List ℚ) (b : Vec d)
    (init : ∀ z, DotRead b b z → P z)
    (live : ∀ i, i+1≤d → let s := TraceBits.run h b i
      s.rho≠0 → ∀ z, z∈matrix s.p ∨ StepRead h s z → P z) :
    ∀ z∈allWrites h matrix b, P z := by
  have rest (f i : ℕ) (lim : i+f≤d) (guard : P (TraceBits.run h b i).rho) :
      ∀ z ∈ loop h matrix f (TraceBits.run h b i), P z := by
    induction f generalizing i with
    | zero => simp [loop]
    | succ f ih =>
      let s := TraceBits.run h b i
      by_cases stop : s.rho=0
      · intro z hz
        change z ∈ (if s.rho=0 then [s.rho] else
          s.rho :: (stepWrites h matrix s ++ loop h matrix f (step h s).value)) at hz
        rw [if_pos stop, List.mem_singleton] at hz
        exact hz ▸ guard
      · intro z hz
        change z ∈ (if s.rho=0 then [s.rho] else
          s.rho :: (stepWrites h matrix s ++ loop h matrix f (step h s).value)) at hz
        rw [if_neg stop] at hz
        rcases List.mem_cons.mp hz with hz|more
        · exact hz ▸ guard
        rcases List.mem_append.mp more with stepMem|tail
        · exact live i (by omega) stop z (step_read stepMem)
        have eqn : TraceBits.run h b (i+1) = (step h s).value := active i stop
        have next : P (TraceBits.run h b (i+1)).rho := by
          rw [eqn]
          exact live i (by omega) stop _ (.inr (.norm (.sum (List.finRange d) (by simp))))
        rw [←eqn] at tail
        exact ih (i+1) (by omega) next z tail
  intro z hz
  rcases List.mem_append.mp hz with first|tail
  · exact init _ (dot_read (by simp) first)
  · exact rest d 0 (by omega) (init _ (.sum (List.finRange d) (by simp))) z tail

variable {n m : ℕ} {G : Network n m}

def events (G : Network n m) (x q : AlgorithmArithmeticSparse.Vec (dim G)) : List ℚ :=
  let rs := cgRows G x
  allWrites (AlgorithmArithmeticSparse.Newton.realize rs)
    (fun v => AlgorithmArithmeticSparse.ProductTrace.writes v rs (Vector.replicate (dim G) 0))
    (AlgorithmArithmeticSparse.Newton.rhs rs q).value

theorem events_length (G : Network n m) (x q : AlgorithmArithmeticSparse.Vec (dim G)) :
    let rs := cgRows G x
    (events G x q).length = (AlgorithmArithmeticCG.solve (AlgorithmArithmeticSparse.Newton.realize rs)
      (AlgorithmArithmeticSparse.Newton.rhs rs q).value).ops := by
  exact all_length _ _ (fun v => AlgorithmArithmeticSparse.ProductTrace.writes_length v _ _) _

theorem at_outer_call {W : ℕ} {x q : AlgorithmArithmeticSparse.Vec (dim G)}
    (regs : ProjectionInputBits.NewtonRegisters G x q W) : ∀ z ∈ events G x q, Fits W z := by
  apply reads
  · exact fun _ h => dot_fit regs.initial h
  · intro i hi
    dsimp only
    intro live z hz
    rcases hz with h|h
    · exact HessianWrites.bounded regs (by omega : i≤dim G) h
    · exact step_fit (regs.conjugate i hi live) h

theorem at_recursive_call {c : Fin G.nE → ℕ} {x q : AlgorithmArithmeticSparse.Vec (dim G)}
    (call : OptimizedPricing.RecursiveRoundedPriceBits.NewtonCall G c x q) :
    ∀ z ∈ events G x q, NewtonRead G c z := by
  apply reads
  · exact fun _ h => .initial call h
  · intro i hi
    dsimp only
    intro live z hz
    rcases hz with h|h
    · exact HessianWrites.newton_read call (by omega : i≤dim G) h
    · exact .step call i hi ⟨live,h⟩

end Multiflow.DoubleClique.CGWrites
