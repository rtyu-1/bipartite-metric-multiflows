import Multiflow.Model.Duality.DoubleCliquePrice

/-! A computable dual check for the output format of the weighted solver.
Only the integer edge numerators and their common denominator are needed.
Relaxing distances from each terminal builds candidate vertex potentials;
the final inequalities provide the certificate even on disconnected graphs. -/
namespace Multiflow.DoubleClique.OutputCheck

variable {n m : ℕ}

private def terminals (n m : ℕ) : List (Terminal n m) :=
  (List.ofFn fun i : Fin n => Sum.inl i) ++ (List.ofFn fun j : Fin m => Sum.inr j)

private theorem mem_terminals (s : Terminal n m) : s ∈ terminals n m := by
  cases s <;> simp [terminals]

private def relax (G : Network n m) (lengths : Fin G.nE → ℕ)
    (d : Vector ℕ G.nV) (e : Fin G.nE) : Vector ℕ G.nV :=
  let (u,v) := G.edge e
  let a := d[u]
  let b := d[v]
  (d.set u (min a (b + lengths e))).set v (min b (a + lengths e))

/-- Distances are capped at twice the denominator, the largest terminal reward
in these integer units. -/
def distances (G : Network n m) (den : ℕ) (lengths : Fin G.nE → ℕ)
    (s : Terminal n m) : Vector ℕ G.nV :=
  let start := Vector.ofFn fun v : Fin G.nV => if v = G.terminal s then 0 else 2*den
  Nat.repeat (fun d => (List.finRange G.nE).foldl (relax G lengths) d) G.nV start

private def checkFrom (G : Network n m) (den : ℕ) (lengths : Fin G.nE → ℕ)
    (s : Terminal n m) (d : Vector ℕ G.nV) : Bool :=
  (List.finRange G.nE).all (fun e =>
    let (u,v) := G.edge e
    decide (d[v] ≤ d[u] + lengths e ∧ d[u] ≤ d[v] + lengths e)) &&
  (terminals n m).all fun t => decide (d[G.terminal s] + den*dist s t ≤ d[G.terminal t])

def checkLengths (G : Network n m) (den : ℕ) (lengths : Fin G.nE → ℕ) : Bool :=
  (terminals n m).all fun s => checkFrom G den lengths s (distances G den lengths s)

theorem checkLengths_sound (G : Network n m) (den : ℕ) (hden : 0 < den)
    (lengths : Fin G.nE → ℕ) (ok : checkLengths G den lengths = true) :
    Admissible G (fun e => (lengths e : ℝ) / den) := by
  let d := distances G den lengths
  have h (s : Terminal n m) := (List.all_eq_true.mp ok s (mem_terminals s))
  have checks (s : Terminal n m) := Bool.and_eq_true_iff.mp (h s)
  have hn : (0 : ℝ) < den := by exact_mod_cast hden
  apply admissible_of_potentials _ (fun e => by positivity)
    (fun s v => ((d s)[v] : ℝ) / den)
  · intro s e u v joined
    have H := of_decide_eq_true (List.all_eq_true.mp (checks s).1 e (List.mem_finRange e))
    change (d s)[(G.edge e).2] ≤ (d s)[(G.edge e).1] + lengths e ∧
      (d s)[(G.edge e).1] ≤ (d s)[(G.edge e).2] + lengths e at H
    have le : (d s)[v] ≤ (d s)[u] + lengths e := by
      rcases joined with hj | hj
      · simpa only [hj] using H.1
      · simpa only [hj] using H.2
    rw [← sub_div, div_le_div_iff_of_pos_right hn]
    have cast : (((d s)[v] : ℕ) : ℝ) ≤ ((d s)[u] : ℝ) + lengths e := by exact_mod_cast le
    linarith
  · intro s t
    have le := of_decide_eq_true (List.all_eq_true.mp (checks s).2 t (mem_terminals t))
    change (d s)[G.terminal s] + den*dist s t ≤ (d s)[G.terminal t] at le
    rw [← sub_div, le_div_iff₀ hn]
    have cast : ((d s)[G.terminal s] : ℝ) + (den : ℝ) * dist s t ≤ (d s)[G.terminal t] := by
      exact_mod_cast le
    linarith [mul_comm (den:ℝ) (dist s t:ℝ)]

end Multiflow.DoubleClique.OutputCheck
