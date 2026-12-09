import Multiflow.Optimization.Rounding.DoubleCliqueGridReweight

/-! Replay the arithmetic of the grid conversion on its parsed integer table.
The common multiplier is tested first. On failure the per-row scan stops at
the first rejected row. Each operation carries its inputs, including failed
comparisons. Erasing the record gives the production result and its charge. -/
namespace Multiflow.DoubleClique.GridAttemptExecution

open GeneratorAssembly
open Multiflow.AlgorithmArithmeticCG (Work)
open private GridReweight.scale multiple boundedRows parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight

variable {n m : ℕ} {G : Network n m}

inductive Op
  | successor (a : ℕ)
  | multiply (a b : ℕ)
  | compareEq (a b : ℕ)

/-- Include both operands, the product or successor, and the Boolean as a bit. -/
def Op.within (W : ℕ) : Op → Prop
  | .successor a => a ≤ W ∧ a+1 ≤ W
  | .multiply a b => a ≤ W ∧ b ≤ W ∧ a*b ≤ W
  | .compareEq a b => a ≤ W ∧ b ≤ W ∧ 1 ≤ W

def Op.registers : Op → List ℕ
  | .successor a => [a,a+1]
  | .multiply a b => [a,b,a*b]
  | .compareEq a b => [a,b,if a=b then 1 else 0]

theorem Op.register_le {op : Op} {W : ℕ} (fit : op.within W) :
    ∀ z∈op.registers, z≤W := by
  cases op with
  | successor a => simpa [registers,within] using fit
  | multiply a b => simpa [registers,within] using fit
  | compareEq a b =>
    by_cases e : a=b <;> simp_all [registers,within]

private def Within (W : ℕ) (xs : List Op) := ∀ e∈xs, e.within W

private theorem within_append {W : ℕ} {xs ys : List Op} (hx : Within W xs) (hy : Within W ys) :
    Within W (xs ++ ys) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (hx e) (hy e)

private def trials (d x : ℕ) : ℕ → List Op
  | 0 => [.compareEq x 0]
  | b+1 =>
    [.successor b, .multiply (b+1) d, .compareEq ((b+1)*d) x] ++
      if (b+1)*d = x then [] else trials d x b

private theorem trials_charge (d x k : ℕ) : (trials d x k).length = (multiple d x k).ops := by
  induction k with
  | zero => simp [trials,multiple]
  | succ b ih =>
    by_cases eq : (b+1)*d=x <;> simp [trials,multiple,eq,ih]

/-- Read the first successful equality; reaching the last zero trial
after any rejected comparison resets the candidate to zero. -/
private def readTrials (candidate : ℕ) : List Op → Option ℕ
  | [] => none
  | .successor a :: rest => readTrials (a+1) rest
  | .multiply _ _ :: rest => readTrials candidate rest
  | .compareEq x y :: rest => if x=y then some candidate else readTrials 0 rest

private theorem read_trials (d x k : ℕ) :
    readTrials 0 (trials d x k) = (multiple d x k).value := by
  induction k with
  | zero => simp [trials,readTrials,multiple]
  | succ b ih =>
    by_cases eq : (b+1)*d=x <;> simp [trials,readTrials,multiple,eq,ih]

private theorem trials_within {d x k W : ℕ}
    (den : d≤W) (target : x≤W) (range : k≤W) (products : k*d≤W) (one : 1≤W) :
    Within W (trials d x k) := by
  induction k with
  | zero => simp [Within,trials,Op.within,target,one]
  | succ b ih =>
    have next : b≤W := Nat.le_trans (Nat.le_succ b) range
    have lower : b*d≤W := Nat.le_trans (Nat.mul_le_mul_right d (Nat.le_succ b)) products
    have tail := ih next lower
    unfold Within at tail ⊢
    by_cases eq : (b+1)*d=x
    · simp [trials,eq,Op.within,next,range,den,target,one,eq ▸ products]
    · simpa [trials,eq,Op.within,next,range,den,target,products,one] using tail

private def scales (q : ℕ) : Counts G → List Op
  | [] => []
  | a::as => scales q as ++ [.multiply q a.2]

private theorem scales_charge (q : ℕ) (ps : Counts G) :
    (scales q ps).length = (GridReweight.scale q ps).ops := by
  induction ps with
  | nil => rfl
  | cons a as ih => simp [scales,GridReweight.scale,ih]

private theorem scales_within {q W : ℕ} (ps : Counts G) (factor : q≤W)
    (rows : ∀ z∈ps,z.2≤W ∧ q*z.2≤W) : Within W (scales q ps) := by
  induction ps with
  | nil => simp [Within,scales]
  | cons a as ih =>
    have here := rows a List.mem_cons_self
    have tail := ih (fun z mem => rows z (List.mem_cons_of_mem a mem))
    exact within_append tail (by simpa [Within,Op.within] using And.intro factor here)

private def rowTests (d k : ℕ) : Counts G → List Op
  | [] => []
  | a::as =>
    .multiply k a.2 :: (trials d (k*a.2) k ++
      match (multiple d (k*a.2) k).value with
      | none => []
      | some _ => rowTests d k as)

private theorem rowTests_charge (d k : ℕ) (ps : Counts G) :
    (rowTests d k ps).length = (boundedRows d k ps).ops := by
  induction ps with
  | nil => rfl
  | cons a as ih =>
    cases h : (multiple d (k*a.2) k).value <;>
      simp [rowTests,boundedRows,h,trials_charge,ih] <;> omega

private theorem rowTests_within {d k W : ℕ} (ps : Counts G) (den : d≤W) (range : k≤W)
    (products : k*d≤W) (one : 1≤W) (rows : ∀ z∈ps,z.2≤W ∧ k*z.2≤W) :
    Within W (rowTests d k ps) := by
  induction ps with
  | nil => simp [Within,rowTests]
  | cons a as ih =>
    have here := rows a List.mem_cons_self
    have tests := trials_within den here.2 range products one
    have tail := ih (fun z mem => rows z (List.mem_cons_of_mem a mem))
    have head : Within W [.multiply k a.2] := by
      simpa [Within,Op.within] using And.intro range here
    cases h : (multiple d (k*a.2) k).value with
    | none => simpa [rowTests,h] using within_append head tests
    | some q => simpa [rowTests,h] using within_append head (within_append tests tail)

/-- The arithmetic after path parsing, on both exits of the grid converter. -/
def events (d k : ℕ) (ps : Counts G) : List Op :=
  trials d k k ++ match (multiple d k k).value with
  | some q => scales q ps
  | none => rowTests d k ps

theorem charge (d k : ℕ) (ps : Counts G) :
    (events d k ps).length = (GridReweight.rows d k ps).ops := by
  cases h : (multiple d k k).value <;>
    simp [events,GridReweight.rows,h,trials_charge,scales_charge,rowTests_charge]

private def recoverRows (d k : ℕ) : Counts G → Option (Counts G)
  | [] => some []
  | a :: as => do
    let weight ← readTrials 0 (trials d (k*a.2) k)
    let rest ← recoverRows d k as
    return (a.1,weight) :: rest

private theorem recover_rows (d k : ℕ) (ps : Counts G) :
    recoverRows d k ps = (boundedRows d k ps).value := by
  induction ps with
  | nil => rfl
  | cons a as ih =>
    cases h : (multiple d (k*a.2) k).value with
    | none => simp [recoverRows,read_trials,boundedRows,h]
    | some w =>
      simp only [recoverRows,read_trials,boundedRows,h,Option.bind_some,ih]
      cases (boundedRows d k as).value <;> rfl

private theorem returned_scales (q : ℕ) (ps : Counts G) :
    ps.map (fun a => (a.1,q*a.2)) = (GridReweight.scale q ps).value := by
  induction ps with
  | nil => rfl
  | cons a as ih => simp [GridReweight.scale,ih]

/-- Reconstruct the table using the recorded comparisons, including the
possibility that the grid conversion fails before reaching the last row. -/
def replay (d k : ℕ) (ps : Counts G) : Option (Counts G) :=
  match readTrials 0 (trials d k k) with
  | some q => some (ps.map (fun a => (a.1,q*a.2)))
  | none => recoverRows d k ps

theorem replay_rows (d k : ℕ) (ps : Counts G) :
    replay d k ps = (GridReweight.rows d k ps).value := by
  simp only [replay,read_trials,GridReweight.rows]
  cases (multiple d k k).value with
  | none => exact recover_rows _ _ _
  | some q => exact congrArg some (returned_scales q ps)

/-- The production solver parses the certificate once before trying the
grid. The arithmetic records account for exactly the remaining conversion
charge and recover the same result after forgetting its proof fields. -/
theorem attempt_spec {k : ℕ} (hk : 0<k) (c : Fin G.nE → ℕ) (a : Island.EdgePriceQuery.Answer G)
    (ok : a.check c=true) :
    let ps := (parsed c a ok).value.val
    (GridReweight.attempt hk c a ok).value.map Subtype.val = replay a.pathDen k ps ∧
      (GridReweight.attempt hk c a ok).ops = (parsed c a ok).ops + (events a.pathDen k ps).length := by
  dsimp only
  rw [replay_rows,charge]
  simp only [GridReweight.attempt]
  split <;> rename_i h <;> simp [h]

private theorem accepted_le {d x k q : ℕ} (found : (multiple d x k).value=some q) : q≤k := by
  induction k with
  | zero =>
    simp only [multiple] at found
    split at found <;> simp_all
  | succ i ih =>
    simp only [multiple] at found
    split at found
    · exact (Option.some.inj found) ▸ le_rfl
    · exact (ih found).trans (Nat.le_succ i)

/-- Each comparison (including its operands), each tested multiple and each
product in the final table fits the same budget on the actual execution. -/
theorem events_within {d k K : ℕ} (ps : Counts G) (grid : 0<k) (positive : 0<K)
    (den : d≤K) (weights : ∀ z∈ps, z.2≤K) : ∀ op∈events d k ps, op.within (k*K) := by
  let W := k*K
  have hK : K≤W := Nat.le_mul_of_pos_left K grid
  have hk : k≤W := Nat.le_mul_of_pos_right k positive
  have hd := den.trans hK
  have prod := Nat.mul_le_mul_left k den
  have one : 1≤W := grid.trans_le hk
  have front := trials_within hd hk hk prod one
  have rows (q : ℕ) (le : q≤k) (z : Route G × ℕ) (hz : z∈ps) :
      z.2≤W ∧ q*z.2≤W := ⟨(weights z hz).trans hK,Nat.mul_le_mul le (weights z hz)⟩
  cases h : (multiple d k k).value with
  | none =>
    have back := rowTests_within ps hd hk prod one (rows k le_rfl)
    change Within W (events d k ps)
    simpa only [events,h] using within_append front back
  | some q =>
    have le := accepted_le h
    have back := scales_within ps (le.trans hk) (rows q le)
    change Within W (events d k ps)
    simpa only [events,h] using within_append front back

end Multiflow.DoubleClique.GridAttemptExecution
