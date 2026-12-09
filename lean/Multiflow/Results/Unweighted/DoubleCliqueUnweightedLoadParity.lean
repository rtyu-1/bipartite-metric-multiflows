import Multiflow.Results.Unweighted.DoubleCliqueUnweightedPacking
import Multiflow.Model.Duality.DoubleCliquePrice

/-! An integer packing defines integral capacities by its actual edge loads.
At vertices that are not path endpoints the used degree is even. -/
namespace Multiflow.DoubleClique.SameColourPacking

variable {n m : ℕ} {G : Network n m}

def natEdgeLoad (F : List (Path G × ℕ)) (e : Fin G.nE) : ℕ :=
  (F.map fun a => if a.1.uses e then a.2 else 0).sum

def natRows (F : List (Path G × ℕ)) : Packing G :=
  F.map fun a => (a.1, (a.2 : ℝ))

theorem edgeLoad_natRows (F : List (Path G × ℕ)) (e : Fin G.nE) :
    edgeLoad (natRows F) e = (natEdgeLoad F e : ℝ) := by
  induction F with
  | nil => simp [edgeLoad,natEdgeLoad,natRows]
  | cons a F ih =>
    change (if a.1.uses e then (a.2 : ℝ) else 0) + edgeLoad (natRows F) e =
      (↑((if a.1.uses e then a.2 else 0) + natEdgeLoad F e) : ℝ)
    rw [ih,Nat.cast_add]
    split <;> simp

private def flag (w v : Fin G.nV) : ℕ := if w = v then 1 else 0

private def incidence (G : Network n m) (v : Fin G.nV) (e : Fin G.nE) : ℕ :=
  flag (G := G) (G.edge e).1 v + flag (G := G) (G.edge e).2 v

/-- Each interior occurrence contributes twice, and the two endpoints once. -/
private theorem walk_incidence (xs : List (Fin G.nE × Fin G.nV)) {s t : Fin G.nV}
    (walk : G.WalksTo s xs t) (v : Fin G.nV) :
    (xs.map fun z => incidence G v z.1).sum + flag (G := G) t v =
      flag (G := G) s v + 2 * (xs.map fun z => flag (G := G) z.2 v).sum := by
  induction xs generalizing s with
  | nil => cases walk; simp
  | cons z xs ih =>
    obtain ⟨join,tail⟩ := walk
    have ends : incidence G v z.1 = flag (G := G) s v + flag (G := G) z.2 v := by
      rcases join with h | h <;> simp [incidence,h,Nat.add_comm]
    simp only [List.map_cons,List.sum_cons,ends]
    have h := ih tail
    omega

private theorem degree_row (p : Path G) (k : ℕ) (v : Fin G.nV) :
    degree G (fun e => if p.uses e then k else 0) v =
      (p.steps.map fun z => incidence G v z.1).sum * k := by
  have support : Finset.univ.filter (fun e => p.uses e = true) = (p.steps.map Prod.fst).toFinset := by
    ext e
    simp [Path.uses,List.contains_iff_mem]
  rw [show degree G (fun e => if p.uses e then k else 0) v =
      (∑ e, if p.uses e then incidence G v e else 0) * k by
    unfold degree
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases use : p.uses e = true <;> by_cases a : (G.edge e).1 = v <;>
      by_cases b : (G.edge e).2 = v <;> simp [incidence,flag,use,a,b,two_mul]]
  rw [← Finset.sum_filter,support,List.sum_toFinset _ (edges_nodup _ p.walksTo p.simple)]
  simp [List.map_map,Function.comp_def]

private theorem degree_sum (c d : Fin G.nE → ℕ) (v : Fin G.nV) :
    degree G (fun e => c e + d e) v = degree G c v + degree G d v := by
  unfold degree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : (G.edge e).1 = v <;> by_cases b : (G.edge e).2 = v <;> simp [a,b]
  omega

theorem even_degree_natEdgeLoad (F : List (Path G × ℕ)) (v : Fin G.nV)
    (off : ∀ a ∈ F, G.terminal a.1.src ≠ v ∧ G.terminal a.1.dst ≠ v) :
    Even (degree G (natEdgeLoad F) v) := by
  induction F with
  | nil => simp [natEdgeLoad,degree]
  | cons a F ih =>
    obtain ⟨s,t⟩ := off a List.mem_cons_self
    have tail := ih (fun b hb => off b (List.mem_cons_of_mem _ hb))
    change Even (degree G (fun e => (if a.1.uses e then a.2 else 0) + natEdgeLoad F e) v)
    rw [degree_sum,degree_row]
    have walk := walk_incidence a.1.steps a.1.walksTo v
    simp only [flag,t,s,if_false,Nat.add_zero,Nat.zero_add] at walk
    rw [walk]
    exact (even_two.mul_right _ |>.mul_right _).add tail

theorem innerEuler_natEdgeLoad (F : List (Path G × ℕ)) :
    InnerEuler G (natEdgeLoad F) := by
  intro v outside
  exact even_degree_natEdgeLoad F v (fun a _ => ⟨(outside a.1.src).symm, (outside a.1.dst).symm⟩)

end Multiflow.DoubleClique.SameColourPacking
