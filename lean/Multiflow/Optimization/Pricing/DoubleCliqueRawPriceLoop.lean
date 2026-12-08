import Multiflow.Optimization.Pricing.DoubleCliqueRawPriceProgress
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Original-price search. Every call is made on graph-bounded capacities.
A positive residual adds a physical column; a zero residual returns the
bounded oracle's labeling on the sum of the old columns. -/
namespace Multiflow.DoubleClique.RawPriceLoop
open Island Island.EdgePriceQuery GeneratorAssembly CapacityRays RawPriceProgress
variable {n m : ℕ} {G : Network n m}

def space (rs : List (Ray G)) : Submodule ℚ (Fin G.nE → ℚ) :=
  Submodule.span ℚ {x | ∃ r ∈ rs, x = column r}

private theorem old_space (old : Pool G) : oldSpan old = space (old.map Prod.fst) := by
  unfold oldSpan space
  congr 1
  ext x
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z.1,List.mem_map_of_mem hz,h⟩
  · rintro ⟨r,hr,h⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact ⟨z,hz,h⟩

private theorem space_lt (rs : List (Ray G)) (r : Ray G) (fresh : column r ∉ space rs) :
    space rs < space (r::rs) := by
  refine lt_of_le_of_ne (Submodule.span_mono ?_) ?_
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,List.mem_cons_of_mem r hy,rfl⟩
  · intro eq
    apply fresh
    rw [eq]
    exact Submodule.subset_span ⟨r,List.mem_cons_self,rfl⟩

private theorem rank_le (rs : List (Ray G)) :
    Module.finrank ℚ (space rs) ≤ G.nE := by
  simpa [Module.finrank_pi] using Submodule.finrank_le (space rs)

/-- A projection computed with signed coefficients of the stored columns.
Only the geometric equalities of the projection are part of this interface. -/
inductive Direction (G : Network n m) (c : Fin G.nE → ℕ) (rs : List (Ray G)) where
  | zero (old : Pool G) (same : old.map Prod.fst = rs)
      (decomp : ∀ e, (c e : ℚ) = represented old e)
  | move (old : Pool G) (same : old.map Prod.fst = rs) (u : Fin G.nE → ℚ) (a : ℚ)
      (pos : 0 < a) (decomp : ∀ e, (c e : ℚ) = a*u e + represented old e)
      (orth : ∀ z ∈ old, projection u z.1 = 0)
      (unit : ∀ e, |u e| ≤ 1) (norm : ∃ e, |u e| = 1)

structure Reply (G : Network n m) (b : Fin G.nE → ℕ) (H : ℕ) where
  den : ℕ
  paths : Counts G
  label : Pinned G
  count : paths.length + G.nE ≤ H
  valid : Feasible G b (interpret den paths)
  gap : (bill b label : ℚ) < 2*(RawPaths.rewardUnits paths : ℚ)/den + 1

theorem Reply.minimizes {b : Fin G.nE → ℕ} {H : ℕ} (a : Reply G b H) :
    a.label ∈ minimizers G b := by
  apply (minimum_iff _ _).2
  intro k
  have gap : (bill b a.label : ℝ) < 2*value (interpret a.den a.paths)+1 := by
    rw [RawPaths.value_interpret,mul_div_assoc']
    exact (Rat.cast_lt (K:=ℝ)).mpr a.gap |> (by simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using ·)
  have dual := Multiflow.DoubleClique.weakDuality (pinned_admissible k.val k.property) a.valid
  have cost := bill_cast b k
  unfold pinnedCost at cost
  have rel : (bill b a.label : ℝ) < ((bill b k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [dual,cost,gap]
  have h : bill b a.label < bill b k + 1 := by exact_mod_cast rel
  omega

/-- Uniform bound on every capacity queried by the driver, including its
last call on the sum of the old columns. -/
def limit (m H : ℕ) := 2*m + radius m H + penalty m H*(2*m)

abbrev Oracle (G : Network n m) (H : ℕ) :=
  (b : Fin G.nE → ℕ) → (∀ e, b e ≤ limit G.nE H) → Reply G b H

/-- Materialize the query before handing it to the bounded LP routine. -/
private def ask {H : ℕ} (bounded : Oracle G H) (b : Fin G.nE → ℕ)
    (legal : ∀ e, b e ≤ limit G.nE H) : Reply G b H :=
  let tab := Vector.ofFn b
  let lookup (i : Fin G.nE) := tab[i]
  have eq : lookup = b := funext (fun i => Vector.getElem_ofFn i.isLt)
  eq ▸ bounded lookup (eq ▸ legal)

private theorem aggregate_size (rs : List (Ray G)) (e : Fin G.nE) :
    aggregate rs e ≤ 2*rs.length := by
  induction rs with
  | nil => simp [aggregate]
  | cons r rs ih =>
    have h : r.column e ≤ 2 := by cases r <;> simp [Ray.column] <;> split <;> decide
    change r.column e + aggregate rs e ≤ 2*(rs.length+1)
    omega

def Kept (c : Fin G.nE → ℕ) (rs : List (Ray G)) : Prop :=
  ∀ f ∈ minimizers G c, ∀ r ∈ rs, r.Tight (lengthOf (G:=G) f.val)

private inductive Outcome (c : Fin G.nE → ℕ) (rs : List (Ray G)) where
  | done (g : Pinned G) (opt : g ∈ minimizers G c)
  | add (r : Ray G) (fresh : column r ∉ space rs) (inv : Kept c (r::rs))

private def step (c : Fin G.nE → ℕ) (H : ℕ) (rs : List (Ray G)) (kept : Kept c rs)
    (dim : rs.length ≤ G.nE) (dir : Direction G c rs) (bounded : Oracle G H) : Outcome c rs :=
  match dir with
  | .zero old same decomp =>
    let b := aggregate rs
    let ans := ask bounded b (fun e => by
      have le := (aggregate_size rs e).trans (Nat.mul_le_mul_left 2 dim)
      unfold b limit
      omega)
    let win := zero_projection_minimizes c old decomp
      (fun f hf z hz => kept f hf z.1 (same ▸ List.mem_map_of_mem hz)) ans.label
      (same ▸ ans.minimizes)
    .done ans.label win
  | .move old same u a pos decomp orth unit norm =>
    let b := fun e => (query old u H e).1
    let ans := ask bounded b (fun e => by
      have len : old.length ≤ G.nE := by simpa [←same] using dim
      have bound := (query_spec c old u H a pos decomp unit e).2.1
      have mul := Nat.mul_le_mul_left (penalty G.nE H) (Nat.mul_le_mul_left 2 len)
      unfold b limit
      omega)
    let rows := pool b ans.den ans.paths
    have progress := physical_progress c old H ans.den u a pos decomp orth unit norm
      (fun f hf z hz => kept f hf z.1 (same ▸ List.mem_map_of_mem hz))
      ans.paths ans.count ans.valid ⟨ans.label,ans.gap⟩
    match found : select u (threshold G.nE) rows with
    | none => False.elim (by obtain ⟨z,_,hz,_⟩ := progress; exact Option.noConfusion (found.symm.trans hz))
    | some z =>
      have info : column z.1 ∉ space rs ∧
          ∀ f ∈ minimizers G c, z.1.Tight (lengthOf (G:=G) f.val) := by
        obtain ⟨y,_,hy,fresh,tight⟩ := progress
        have : z = y := Option.some.inj (found.symm.trans hy)
        subst y
        exact ⟨by simpa [old_space,same] using fresh,tight⟩
      .add z.1 info.1 (by
        intro f hf r hr
        rcases List.mem_cons.mp hr with rfl|tail
        · exact info.2 f hf
        · exact kept f hf r tail)

private def run (c : Fin G.nE → ℕ) (H : ℕ)
    (project : ∀ rs, Direction G c rs × ℕ) (bounded : Oracle G H) :
    (fuel : ℕ) → (rs : List (Ray G)) → Kept c rs →
    rs.length + fuel ≤ G.nE → G.nE ≤ Module.finrank ℚ (space rs) + fuel →
    {g : Pinned G // g ∈ minimizers G c} × ℕ × ℕ
  | 0, rs, kept, len, budget =>
    let p := project rs
    match step c H rs kept (by omega) p.1 bounded with
    | .done g opt => (⟨g,opt⟩,1,p.2)
    | .add r fresh _ => False.elim (by
        have increase := Submodule.finrank_lt_finrank_of_lt (space_lt rs r fresh)
        have cap := rank_le (r::rs)
        omega)
  | fuel+1, rs, kept, len, budget =>
    let p := project rs
    match step c H rs kept (by omega) p.1 bounded with
    | .done g opt => (⟨g,opt⟩,1,p.2)
    | .add r fresh next =>
      let recAns := run c H project bounded fuel (r::rs) next (by simp; omega) (by
        have increase := Submodule.finrank_lt_finrank_of_lt (space_lt rs r fresh)
        omega)
      (recAns.1,recAns.2.1+1,p.2+recAns.2.2)

private theorem run_calls (c : Fin G.nE → ℕ) (H : ℕ) (project : ∀ rs, Direction G c rs × ℕ)
    (bounded : Oracle G H) (fuel : ℕ) (rs : List (Ray G)) (keep : Kept c rs)
    (len : rs.length+fuel ≤ G.nE) (budget : G.nE ≤ Module.finrank ℚ (space rs)+fuel) :
    (run c H project bounded fuel rs keep len budget).2.1 ≤ fuel+1 := by
  induction fuel generalizing rs with
  | zero => unfold run; dsimp only; split <;> first | exact le_rfl | contradiction
  | succ fuel ih =>
    unfold run
    dsimp only
    split
    · simp
    · dsimp only
      exact Nat.add_le_add_right (ih _ _ _ _) 1

private theorem run_projectionWork (c : Fin G.nE → ℕ) (H : ℕ)
    (project : ∀ rs, Direction G c rs × ℕ) (bounded : Oracle G H)
    (K : ℕ) (cost : ∀ rs, rs.length ≤ G.nE → (project rs).2 ≤ K)
    (fuel : ℕ) (rs : List (Ray G)) (keep : Kept c rs)
    (len : rs.length+fuel ≤ G.nE) (budget : G.nE ≤ Module.finrank ℚ (space rs)+fuel) :
    (run c H project bounded fuel rs keep len budget).2.2 ≤ (fuel+1)*K := by
  have here := cost rs (by omega)
  induction fuel generalizing rs with
  | zero =>
    unfold run
    dsimp only
    split <;> first | simpa using here | contradiction
  | succ fuel ih =>
    unfold run
    dsimp only
    split
    · exact here.trans (Nat.le_mul_of_pos_left _ (by omega))
    · dsimp only
      rw [Nat.succ_mul]
      exact (Nat.add_le_add here (ih _ _ _ _ (cost _ (by simp; omega)))).trans_eq (Nat.add_comm ..)

/-- Measured original-price search. The first count records bounded LP calls;
the second accumulates the work reported by the direction computations. -/
def solveMeasured (c : Fin G.nE → ℕ) (H : ℕ) (project : ∀ rs, Direction G c rs × ℕ)
    (bounded : Oracle G H) : {g : Pinned G // g ∈ minimizers G c} × ℕ × ℕ :=
  run c H project bounded G.nE [] (by simp [Kept]) (by simp) (by omega)

theorem solveMeasured_calls (c : Fin G.nE → ℕ) (H : ℕ) (project : ∀ rs, Direction G c rs × ℕ)
    (bounded : Oracle G H) : (solveMeasured c H project bounded).2.1 ≤ G.nE+1 :=
  run_calls _ _ _ _ _ _ _ _ _

theorem solveMeasured_projectionWork (c : Fin G.nE → ℕ) (H : ℕ)
    (project : ∀ rs, Direction G c rs × ℕ) (bounded : Oracle G H)
    (K : ℕ) (cost : ∀ rs, rs.length ≤ G.nE → (project rs).2 ≤ K) :
    (solveMeasured c H project bounded).2.2 ≤ (G.nE+1)*K :=
  run_projectionWork _ _ _ _ _ cost _ _ _ _ _

/-- From the empty set of prices, return an original minimizing label and
the count of bounded LP replies. This includes the final zero-projection call. -/
def solve (c : Fin G.nE → ℕ) (H : ℕ) (project : ∀ rs, Direction G c rs)
    (bounded : Oracle G H) : {g : Pinned G // g ∈ minimizers G c} × ℕ :=
  let ans := solveMeasured c H (fun rs => (project rs,0)) bounded
  (ans.1,ans.2.1)

theorem solve_calls (c : Fin G.nE → ℕ) (H : ℕ) (project : ∀ rs, Direction G c rs)
    (bounded : Oracle G H) : (solve c H project bounded).2 ≤ G.nE+1 :=
  solveMeasured_calls .. 

end Multiflow.DoubleClique.RawPriceLoop
