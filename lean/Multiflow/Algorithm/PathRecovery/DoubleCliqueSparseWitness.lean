import Multiflow.Model.TerminalMetrics.DoubleCliqueCoordinateDistances
import Multiflow.Optimization.Pricing.DoubleCliqueContinuousStar
import Multiflow.Complexity.Pricing.DoubleCliqueThresholdSearch
import Multiflow.Optimization.Pricing.DoubleCliqueBatchPriceQuery

/-! Recover an optimal integral labeling on the original physical graph from a
single feasible rational point of the compact dual within one doubled unit of
the minimum. All roots use the same coordinate table and all edges use the
same threshold. The executable work after the dual query uses no LP calls. -/
namespace Multiflow.DoubleClique.SparseWitness
open Threshold CoordinateDistances OptimizedPricing Island Island.EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

private def leastFrom {k : ℕ} (d : Fin k → ℚ) : List (Fin k) → Fin k → Fin k
  | [], b => b
  | a :: rest, b => leastFrom d rest (if d a < d b then a else b)

private theorem leastFrom_spec {k : ℕ} (d : Fin k → ℚ) (xs : List (Fin k)) (b : Fin k) :
    d (leastFrom d xs b) ≤ d b ∧ ∀ a ∈ xs, d (leastFrom d xs b) ≤ d a := by
  induction xs generalizing b with
  | nil => simp [leastFrom]
  | cons a rest ih =>
    let u := if d a < d b then a else b
    have ha : d u ≤ d a := by dsimp [u]; split <;> linarith
    have hb : d u ≤ d b := by dsimp [u]; split <;> linarith
    obtain ⟨first, tail⟩ := ih u
    refine ⟨first.trans hb, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact first.trans ha
    · exact tail j hj

/-- The distance table is already indexed by root name. -/
private def nearest {k : ℕ} (pos : 0 < k) (d : Fin k → ℚ) : Fin k :=
  leastFrom d (List.finRange k) ⟨0,pos⟩

private theorem nearest_spec {k : ℕ} (pos : 0 < k) (d : Fin k → ℚ) (a : Fin k) :
    d (nearest pos d) ≤ d a := by
  exact (leastFrom_spec d (List.finRange k) ⟨0,pos⟩).2 a (List.mem_finRange a)

private def point (hn : 0<n) (hm : 0<m) (d : Terminal n m → Fin G.nV → ℚ)
    (l : Fin G.nE → ℚ) (h : RootDistances G l d) (v : Fin G.nV) : RatPoint n m :=
  let i := nearest hn (fun a => d (.inl a) v)
  let j := nearest hm (fun b => d (.inr b) v)
  let x := d (.inl i) v
  let y := d (.inr j) v
  ⟨i, j, max 0 (1-x), max 0 (1-y), le_max_left .., le_max_left .., by
    have h₁ : 0 ≤ x := h.1 _ _
    have h₂ : 0 ≤ y := h.1 _ _
    have h₃ : 1 ≤ x+y := by simpa [x,y,dist] using h.2.2.2.1 (.inl i) (.inr j) v
    rcases le_total (1-x) 0 with a|a <;> rcases le_total (1-y) 0 with b|b <;>
      simp only [max_eq_left a,max_eq_right a,max_eq_left b,max_eq_right b] <;> linarith⟩

private theorem point_spec (hn : 0<n) (hm : 0<m) (d : Terminal n m → Fin G.nV → ℚ)
    (l : Fin G.nE → ℚ) (nn : ∀ e, 0 ≤ l e) (h : RootDistances G l d) :
    let P := point hn hm d l h
    (∀ e, (P (G.edge e).1).real.gap (P (G.edge e).2).real ≤ (l e : ℝ)) ∧
    ∀ t θ, 0<θ → θ≤1 → (P (G.terminal t)).real.round θ = natural t := by
  let D (t) (v) : ℝ := d t v
  let i v := nearest hn (fun a => d (.inl a) v)
  let j v := nearest hm (fun b => d (.inr b) v)
  have nonneg (t v) : 0 ≤ D t v := by dsimp [D]; exact_mod_cast h.1 t v
  have sep (s t v) : (dist s t : ℝ) ≤ D s v + D t v := by
    dsimp [D]; exact_mod_cast h.2.2.2.1 s t v
  have asReal (v) : (point hn hm d l h v).real = distancePoint D nonneg sep i j v := by
    unfold point RatPoint.real distancePoint
    congr 1 <;> push_cast <;> rfl
  have spec := distancePoint_spec (G:=G) (fun e => (l e : ℝ))
    (fun e => by dsimp only; exact_mod_cast nn e) D nonneg (fun t => by dsimp [D]; exact_mod_cast h.2.1 t)
    (fun t e => by dsimp [D]; exact_mod_cast h.2.2.1 t e) sep
    (fun s t e => by dsimp [D]; exact_mod_cast h.2.2.2.2 s t e) i j
    (fun v a => by dsimp [D,i]; exact_mod_cast nearest_spec hn (fun a => d (.inl a) v) a)
    (fun v b => by dsimp [D,j]; exact_mod_cast nearest_spec hm (fun b => d (.inr b) v) b)
  obtain ⟨red,blue,short⟩ := spec
  dsimp only
  refine ⟨fun e => by rw [asReal,asReal]; exact short e,?_⟩
  intro t θ pos hi
  rw [asReal]
  cases t with
  | inl a =>
    obtain ⟨name,x,y⟩ := red a
    simpa only [name,natural] using Point.round_left _ x y hi
  | inr b =>
    obtain ⟨name,x,y⟩ := blue b
    simpa only [name,natural] using Point.round_right _ x y pos hi

/-- A bounded sparse query returns edge lengths and vertex coordinates. -/
structure Prices (G : Network n m) where
  lengths : Fin G.nE → ℚ
  coordinates : Coordinate n m → Fin G.nV → ℚ
  feasible : FeasiblePrices G (fun e => (lengths e : ℝ)) (fun i v => (coordinates i v : ℝ))

namespace Prices
variable (p : Prices G)

private theorem table_ok : RootDistances G p.lengths (sparseTableDistance (sparseTable G p.coordinates)) := by
  rw [sparseTableDistance_eq]
  exact sparseFromRoot_spec G p.lengths p.coordinates p.feasible

/-- Build the root-distance and star tables once, before scoring any thresholds. -/
def points (hn : 0<n) (hm : 0<m) : Vector (RatPoint n m) G.nV :=
  let table := sparseTable G p.coordinates
  Vector.ofFn (point hn hm (sparseTableDistance table) p.lengths p.table_ok)

theorem points_spec (hn : 0<n) (hm : 0<m) :
    let P := fun v : Fin G.nV => (p.points hn hm)[v]
    (∀ e, (P (G.edge e).1).real.gap (P (G.edge e).2).real ≤ (p.lengths e : ℝ)) ∧
    ∀ t θ, 0<θ → θ≤1 → (P (G.terminal t)).real.round θ = natural t := by
  simpa only [points, Fin.getElem_fin, Vector.getElem_ofFn] using point_spec hn hm _ p.lengths
    (fun e => by exact_mod_cast (show (0:ℝ) ≤ (p.lengths e : ℝ) from p.feasible.1 e))
    p.table_ok

/-- Cache the winning threshold and the final labels as well as the star points. -/
def witness (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : Pinned G :=
  let tab := p.points hn hm
  let P := fun v : Fin G.nV => tab[v]
  let θ := search G P c
  let labels := Vector.ofFn (fun v => (P v).round θ)
  ⟨fun v => labels[v], by
    intro t
    simp only [labels,Fin.getElem_fin, Vector.getElem_ofFn]
    exact (search_spec G P c _ (p.points_spec hn hm).1 (p.points_spec hn hm).2).2.2.1 t⟩

theorem bill_witness_le (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (bill c (p.witness hn hm c) : ℝ) ≤ 2 * ∑ e, (p.lengths e : ℝ) * c e := by
  let P := fun v : Fin G.nV => (p.points hn hm)[v]
  have h := (search_spec G P c _ (p.points_spec hn hm).1 (p.points_spec hn hm).2).2.2.2
  rw [bill_cast]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [witness, pinnedCost, dualCost, Fin.getElem_fin, Vector.getElem_ofFn, mul_comm] using h

/-- Additive error strictly below one in doubled units suffices. -/
theorem witness_minimizes (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (gap : ∀ f : Pinned G, 2 * ∑ e, (p.lengths e : ℝ) * c e < (bill c f : ℝ) + 1) :
    p.witness hn hm c ∈ minimizers G c := by
  apply (minimum_iff _ _).2
  intro f
  have lt := (p.bill_witness_le hn hm c).trans_lt (gap f)
  apply Nat.lt_succ_iff.mp
  exact_mod_cast (show (bill c (p.witness hn hm c) : ℝ) < ((bill c f + 1 : ℕ) : ℝ) by
    simpa using lt)

/-- A primal lower certificate makes the additive gap test independent of
any previously known exact optimum or minimizing labeling. -/
theorem witness_of_primal (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (F : Stock G) (feas : Feasible G c F)
    (gap : 2 * (dualCost G c (fun e => (p.lengths e : ℝ)) - value F) < 1) :
    p.witness hn hm c ∈ minimizers G c := by
  apply p.witness_minimizes hn hm c
  intro f
  have lower := weakDuality (pinned_admissible f.val f.property) feas
  change value F ≤ pinnedCost c f at lower
  rw [bill_cast]
  unfold dualCost at gap
  linarith

/-- Scalar field operations and comparisons after the sparse query. Filling
the star table takes one comparison per candidate name and four operations
for its two truncated heights. Materializing the winning labels uses at most
six further operations per vertex. Indexed reads and writes are separate. -/
def witnessOps (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) : ℕ :=
  let tab := sparseTable G p.coordinates
  let P := fun v : Fin G.nV => (p.points hn hm)[v]
  let θ := search G P c
  (∑ t : Terminal n m, ∑ v, (tab.entry t v).2) + G.nV * (n+m+4) +
    searchOps G P + ∑ v, (P v).roundOps θ

theorem witnessOps_le (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    p.witnessOps hn hm c ≤
      (n+m) * G.nV * (4 * (1 + (n.log2+1) + (m.log2+1))) +
      G.nV * (n+m+10) + 6*G.nV + (2*G.nV+1)*(16*G.nE+1) := by
  let P := fun v : Fin G.nV => (p.points hn hm)[v]
  have write : (∑ v, (P v).roundOps (search G P c)) ≤ G.nV*6 := by
    calc
      _ ≤ ∑ _ : Fin G.nV, 6 := Finset.sum_le_sum (fun v _ => RatPoint.roundOps_le ..)
      _ = _ := by simp
  unfold witnessOps
  have all := Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (sparseTable_work G p.coordinates) (G.nV*(n+m+4)))
      (searchOps_le G P)) write
  exact all.trans_eq (by ring)

end Prices

/-- One bounded query may carry its near-optimal primal witness in a proof.
Only its physical rational dual is needed at runtime for batch discovery. -/
structure NearPrices (G : Network n m) (c : Fin G.nE → ℕ) extends Prices G where
  smallGap : ∃ F : Stock G, Feasible G c F ∧
    2 * (dualCost G c (fun e => (lengths e : ℝ)) - value F) < 1

section Batch
variable (hn : 0<n) (hm : 0<m) (query : (c : Fin G.nE → ℕ) → NearPrices G c)

def labels (c : Fin G.nE → ℕ) : Pinned G := (query c).toPrices.witness hn hm c

theorem labels_minimize (c : Fin G.nE → ℕ) : labels hn hm query c ∈ minimizers G c := by
  obtain ⟨F,feas,gap⟩ := (query c).smallGap
  exact (query c).toPrices.witness_of_primal hn hm c F feas gap

theorem exact_value : ExactValue G (fun c => bill c (labels hn hm query c)) :=
  fun c => ⟨_, labels_minimize hn hm query c, rfl⟩

/-- One sparse bounded query per visited batch, on the same physical graph. -/
def scan (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE)) :=
  BatchPriceQuery.scan (labels hn hm query) c U

theorem scan_correct (c : Fin G.nE → ℕ) (U : Finset (Fin G.nE))
    (live : ∀ e ∈ U, 0<c e) :
    (scan hn hm query c U).1 = BatchPriceQuery.support c U ∧
    (scan hn hm query c U).2 ≤ (BatchPriceQuery.support c U).card + 1 :=
  BatchPriceQuery.scan_correct _ (exact_value hn hm query) _ (labels_minimize hn hm query) c U live

end Batch
end Multiflow.DoubleClique.SparseWitness
