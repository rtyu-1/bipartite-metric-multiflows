import Multiflow.Algorithm.Certificates.DoubleCliqueLengthCheck
import Multiflow.Model.TerminalMetrics.DoubleCliqueTerminalDistances

/-! Completeness of the capped integer length checker. After one physical
edge sweep for every vertex, each entry attains the minimum capped walk
length, even in a disconnected graph or in the presence of zero lengths. -/
namespace Multiflow.DoubleClique.OutputCheck
open private terminals relax checkFrom from Multiflow.Algorithm.Certificates.DoubleCliqueLengthCheck
variable {n m : ℕ} {G : Network n m}
private abbrev V (G : Network n m) := Fin G.nV
private abbrev E (G : Network n m) := Fin G.nE
private abbrev Steps (G : Network n m) := List (E G × V G)

private def cost (L : E G → ℕ) (xs : Steps G) := (xs.map fun x => L x.1).sum

private def candidate (L : E G → ℕ) (cap : ℕ) (r u : V G) (d : ℕ) : Prop :=
  d = cap ∨ ∃ xs : Steps G, G.WalksTo u xs r ∧ d = cost L xs

private theorem exists_candidate (L : E G → ℕ) (cap : ℕ) (r u : V G) :
    ∃ d, candidate L cap r u d := ⟨cap,Or.inl rfl⟩

private noncomputable def floorDist (L : E G → ℕ) (cap : ℕ) (r u : V G) : ℕ := by
  classical
  exact Nat.find (exists_candidate L cap r u)

private theorem floor_le (L : E G → ℕ) (cap : ℕ) (r u : V G) {d : ℕ}
    (h : candidate L cap r u d) : floorDist L cap r u ≤ d := by
  classical
  exact Nat.find_min' (exists_candidate L cap r u) h

private theorem floor_spec (L : E G → ℕ) (cap : ℕ) (r u : V G) :
    candidate L cap r u (floorDist L cap r u) := by
  classical
  exact Nat.find_spec (exists_candidate L cap r u)

private theorem floor_root (L : E G → ℕ) (cap : ℕ) (r : V G) : floorDist L cap r r = 0 :=
  Nat.eq_zero_of_le_zero (floor_le L cap r r (Or.inr ⟨[],rfl,rfl⟩))

private theorem floor_edge (L : E G → ℕ) (cap : ℕ) (r : V G) {e : E G} {u v : V G}
    (h : G.Joins e u v) : floorDist L cap r u ≤ floorDist L cap r v + L e := by
  rcases floor_spec L cap r v with eq | ⟨xs,w,eq⟩
  · exact (floor_le L cap r u (Or.inl rfl)).trans (by omega)
  · rw [eq,Nat.add_comm]
    exact floor_le L cap r u (Or.inr ⟨(e,v)::xs,⟨h,w⟩,rfl⟩)

private theorem update (L : E G → ℕ) (d : Vector ℕ G.nV) (e : E G) (x : V G) :
    (relax G L d e)[x] =
      if x = (G.edge e).2 then min d[(G.edge e).2] (d[(G.edge e).1]+L e)
      else if x = (G.edge e).1 then min d[(G.edge e).1] (d[(G.edge e).2]+L e)
      else d[x] := by
  simp [relax,Vector.getElem_set,Fin.val_eq_val,eq_comm]

private theorem relax_le (L : E G → ℕ) (d : Vector ℕ G.nV) (e : E G) (x : V G) :
    (relax G L d e)[x] ≤ d[x] := by
  rw [update]
  split_ifs with h h <;> simp_all

private theorem relax_edge (L : E G → ℕ) (d : Vector ℕ G.nV) {e : E G} {u v : V G}
    (h : G.Joins e u v) : (relax G L d e)[u] ≤ d[v] + L e := by
  rw [update]
  rcases h with h|h
  all_goals
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only at h₁ h₂
    simp [h₁,h₂] <;> (split_ifs <;> simp_all)

private def sweep (L : E G → ℕ) (es : List (E G)) (d : Vector ℕ G.nV) :=
  es.foldl (relax G L) d

private theorem sweep_le (L : E G → ℕ) (es : List (E G)) (d : Vector ℕ G.nV) (x : V G) :
    (sweep L es d)[x] ≤ d[x] := by
  induction es generalizing d with
  | nil => exact le_rfl
  | cons e es ih => exact (ih _).trans (relax_le L d e x)

private theorem sweep_edge (L : E G → ℕ) (es : List (E G)) (d : Vector ℕ G.nV)
    {e : E G} {u v : V G} (mem : e ∈ es) (h : G.Joins e u v) :
    (sweep L es d)[u] ≤ d[v]+L e := by
  induction es generalizing d with
  | nil => simp at mem
  | cons j es ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact (sweep_le L es _ u).trans (relax_edge L d h)
    · exact (ih _ tail).trans (Nat.add_le_add_right (relax_le L d j v) _)

private theorem sweep_floor (L : E G → ℕ) (cap : ℕ) (r : V G) (es : List (E G))
    (d : Vector ℕ G.nV) (h : ∀ x : V G, floorDist L cap r x ≤ d[x]) :
    ∀ x : V G, floorDist L cap r x ≤ (sweep L es d)[x] := by
  induction es generalizing d with
  | nil => exact h
  | cons e es ih =>
    apply ih _
    intro x
    rw [update]
    have j : G.Joins e (G.edge e).1 (G.edge e).2 := Or.inl rfl
    split_ifs with a b
    · subst x
      exact Nat.le_min.mpr ⟨h _,(floor_edge L cap r j.symm).trans (Nat.add_le_add_right (h _) _)⟩
    · subst x
      exact Nat.le_min.mpr ⟨h _,(floor_edge L cap r j).trans (Nat.add_le_add_right (h _) _)⟩
    · exact h _

private def iter (L : E G → ℕ) (cap : ℕ) (r : V G) (k : ℕ) :=
  Nat.repeat (sweep L (List.finRange G.nE)) k (Vector.ofFn fun x => if x = r then 0 else cap)

private theorem iter_range (L : E G → ℕ) (cap : ℕ) (r : V G) (k : ℕ) (x : V G) :
    floorDist L cap r x ≤ (iter L cap r k)[x] ∧ (iter L cap r k)[x] ≤ cap := by
  induction k generalizing x with
  | zero =>
    rw [show (iter L cap r 0)[x] = (if x = r then 0 else cap) from Vector.getElem_ofFn x.isLt]
    split_ifs with eq
    · subst x; simp [floor_root]
    · exact ⟨floor_le _ _ _ _ (Or.inl rfl),le_rfl⟩
  | succ k ih =>
    exact ⟨sweep_floor L cap r _ _ (fun v => (ih v).1) x,(sweep_le L _ _ x).trans (ih x).2⟩

private theorem iter_walk (L : E G → ℕ) (cap : ℕ) (r : V G) (k : ℕ) {x : V G}
    (xs : Steps G) (w : G.WalksTo x xs r) (len : xs.length ≤ k) :
    (iter L cap r k)[x] ≤ cost L xs := by
  induction k generalizing x xs with
  | zero =>
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst xs
    change x = r at w
    subst x
    simp [iter,Nat.repeat,cost,Vector.getElem_ofFn]
  | succ k ih =>
    cases xs with
    | nil =>
      exact (sweep_le L _ _ x).trans (ih [] w (Nat.zero_le _))
    | cons z xs =>
      obtain ⟨e,y⟩ := z
      exact (sweep_edge L _ _ (List.mem_finRange e) w.1).trans
        (by simpa [cost,Nat.add_comm] using Nat.add_le_add_right (ih xs w.2 (by simpa using len)) (L e))

private theorem distances_eq (L : E G → ℕ) (den : ℕ) (s : Terminal n m) (x : V G) :
    (distances G den L s)[x] = floorDist L (2*den) (G.terminal s) x := by
  let cap := 2*den
  let r := G.terminal s
  change (iter L cap r G.nV)[x] = floorDist L cap r x
  apply le_antisymm _ (iter_range L cap r _ x).1
  rcases floor_spec L cap r x with eq|⟨xs,w,eq⟩
  · exact (iter_range L cap r _ x).2.trans_eq eq.symm
  · obtain ⟨ys,walk,simple,sub⟩ := Sewing.erase_walk xs w
    have len := simple.length_le_card
    simp only [List.length_cons,List.length_map,Fintype.card_fin] at len
    exact (iter_walk L cap r G.nV ys walk (by omega)).trans
      (((sub.map (fun z : E G × V G => L z.1)).sum_le_sum (fun _ _ => Nat.zero_le _)).trans_eq eq.symm)

/-- Every admissible rational length with the supplied common denominator
passes the physical checker on the original graph. -/
theorem checkLengths_complete (den : ℕ) (pos : 0 < den) (L : Fin G.nE → ℕ)
    (adm : Admissible G (fun e => (L e : ℝ)/den)) : checkLengths G den L = true := by
  apply List.all_eq_true.mpr
  intro s _
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro e _
    apply decide_eq_true
    simp only [distances_eq]
    have joins : G.Joins e (G.edge e).1 (G.edge e).2 := Or.inl rfl
    exact ⟨floor_edge L _ _ joins.symm,floor_edge L _ _ joins⟩
  · apply List.all_eq_true.mpr
    intro t _
    apply decide_eq_true
    simp only [distances_eq,floor_root,zero_add]
    rcases floor_spec L (2*den) (G.terminal s) (G.terminal t) with eq|⟨xs,w,eq⟩
    · rw [eq,Nat.mul_comm]
      apply Nat.mul_le_mul_right
      cases s <;> cases t <;> simp only [dist] <;> (try split_ifs) <;> decide
    · rw [eq]
      have h := admissible_walk_bound adm t s xs w
      have sym : dist t s = dist s t := by cases t <;> cases s <;> simp [dist,eq_comm]
      have sum : (xs.map (fun z => (L z.1 : ℝ)/den)).sum = (cost L xs : ℝ)/den := by
        clear h eq w
        induction xs with
        | nil => simp [cost]
        | cons z xs ih => simp only [List.map_cons,List.sum_cons,cost,Nat.cast_add,add_div] at ih ⊢; rw [ih]
      rw [sym,sum,le_div_iff₀ (by exact_mod_cast pos : 0 < (den : ℝ))] at h
      rw [Nat.mul_comm]
      exact_mod_cast h

end Multiflow.DoubleClique.OutputCheck
