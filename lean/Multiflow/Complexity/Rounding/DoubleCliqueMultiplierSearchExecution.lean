import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueFastFloorBits

/-! The multiplier search stores the actual origin of each dyadic interval.
It asks for both estimates and follows the left child on a tie. -/
namespace Multiflow.DoubleClique.MultiplierSearchExecution

open Multiflow.Algorithm.ArithmeticDivision
open Multiflow.Algorithm.ArithmeticDivision.DyadicCache
open Multiflow.AlgorithmArithmeticCG (Work Fits)
open private DyadicCache.ladder DyadicCache.descend from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDyadicBlocks
open private FastMultiplier.depth FastMultiplier.depth_at FastMultiplier.estimate
  FastMultiplier.cached FastMultiplier.run_eq from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastMultiplier

variable {p q : ℕ} {a : Fin p → ℕ}

abbrev Cursor (a : Fin p → ℕ) (q : ℕ) := (lo : ℕ) × Origin a q lo

structure Visit (a : Fin p → ℕ) (q : ℕ) where
  block : Block a q
  start : Cursor a q
  left : Work ℚ
  right : Work ℚ

def Visit.rightOrigin (v : Visit a q) : Origin a q (v.start.1+v.block.len) :=
  shift v.start.2 v.block.products

def Visit.next (v : Visit a q) : Cursor a q :=
  if v.left.value ≤ v.right.value then v.start else ⟨v.start.1+v.block.len,v.rightOrigin⟩

def Visit.estimateOps (v : Visit a q) := v.left.ops+v.right.ops

private def query (est : Estimate a q) (b : Block a q) (s : Cursor a q) : Visit a q :=
  ⟨b,s,est b s.1 s.2,est b (s.1+b.len) (shift s.2 b.products)⟩

def replay (est : Estimate a q) : List (Block a q) → Cursor a q → Cursor a q × List (Visit a q)
  | [],s => (s,[])
  | b::bs,s =>
    let here := query est b s
    let tail := replay est bs here.next
    (tail.1,here::tail.2)

/-- Every visit starts at the exact cursor chosen by its predecessor.
Each comparison retains both actual estimator reports and both origins. -/
inductive Follows (est : Estimate a q) : Cursor a q → List (Visit a q) → Cursor a q → Prop where
  | stop (s) : Follows est s [] s
  | step (s b vs last) : Follows est (query est b s).next vs last →
      Follows est s (query est b s :: vs) last

theorem follows (est : Estimate a q) (bs : List (Block a q)) (s : Cursor a q) :
    Follows est s (replay est bs s).2 (replay est bs s).1 := by
  induction bs generalizing s with
  | nil => exact .stop s
  | cons b bs ih => exact .step s b _ _ (ih _)

theorem Follows.reports {est : Estimate a q} {s last vs} (h : Follows est s vs last)
    (v : Visit a q) (mem : v ∈ vs) :
    v.left=est v.block v.start.1 v.start.2 ∧
    v.right=est v.block (v.start.1+v.block.len) v.rightOrigin := by
  induction h with
  | stop => contradiction
  | step s b vs last later ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨rfl,rfl⟩
    · exact ih tail

theorem blocks (est : Estimate a q) (bs : List (Block a q)) (s : Cursor a q) :
    (replay est bs s).2.map Visit.block = bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => exact congrArg (List.cons b) (ih _)

theorem charge (est : Estimate a q) (bs : List (Block a q)) (s : Cursor a q) :
    let r := replay est bs s
    (DyadicCache.descend est bs s.1 s.2).value = r.1.1 ∧
      (DyadicCache.descend est bs s.1 s.2).ops =
        (r.2.map Visit.estimateOps).sum + bs.length*(3*p+3) := by
  induction bs generalizing s with
  | nil => simp [DyadicCache.descend,replay]
  | cons b bs ih =>
    let mid : Cursor a q := ⟨s.1+b.len,shift s.2 b.products⟩
    by_cases h : (est b s.1 s.2).value ≤ (est b mid.1 mid.2).value
    · obtain ⟨val,work⟩ := ih s
      dsimp only [mid] at h
      simp only [DyadicCache.descend,replay,query,Visit.next,Visit.rightOrigin,if_pos h,
        Visit.estimateOps,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact ⟨val,by rw [work]; ring⟩
    · obtain ⟨val,work⟩ := ih mid
      dsimp only [mid] at h val work
      simp only [DyadicCache.descend,replay,query,Visit.next,Visit.rightOrigin,if_neg h,
        Visit.estimateOps,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact ⟨val,by rw [work]; ring⟩

abbrev depthRun (q : ℕ) := FastMultiplier.depth (q-1) 1 (by decide)
def cutoff (q p : ℕ) := q-(natural (q-1) (4*p)).quot
def estimator (a : Fin p → ℕ) (small : ∀i,a i<q) : Estimate a q :=
  FastMultiplier.estimate small (cutoff q p) (FastMultiplier.precision p (depthRun q).value) (Nat.sub_le ..)

def actual (a : Fin p → ℕ) (small : ∀i,a i<q) :=
  replay (estimator a small) (DyadicCache.ladder a small (depthRun q).value).2 ⟨1,initial a small⟩

theorem actual_follows (a : Fin p → ℕ) (small : ∀i,a i<q) :
    Follows (estimator a small) ⟨1,initial a small⟩ (actual a small).2 (actual a small).1 := follows ..

theorem actual_reports (a : Fin p → ℕ) (small : ∀i,a i<q) (v : Visit a q)
    (mem : v ∈ (actual a small).2) :
    v.left=estimator a small v.block v.start.1 v.start.2 ∧
    v.right=estimator a small v.block (v.start.1+v.block.len) v.rightOrigin :=
  (actual_follows a small).reports v mem

theorem actual_block (a : Fin p → ℕ) (small : ∀i,a i<q) (v : Visit a q)
    (mem : v ∈ (actual a small).2) :
    v.block ∈ (DyadicCache.ladder a small (depthRun q).value).2 := by
  rw [←blocks (estimator a small) (DyadicCache.ladder a small (depthRun q).value).2 ⟨1,initial a small⟩]
  exact List.mem_map.mpr ⟨v,mem,rfl⟩

/-- The complete production charge, including the depth, threshold division
and dyadic ladder setup. Each comparison pays both estimator reports. -/
theorem actual_run (a : Fin p → ℕ) (small : ∀i,a i<q) (hq : 2≤q) :
    let d := depthRun q
    let visits := (actual a small).2
    let out := FastMultiplier.run q hq a small
    out.value=(actual a small).1.1 ∧ visits.length=(q-1).log2 ∧
    out.ops = d.ops+(natural (q-1) (4*p)).work+7 +
      (d.value*(6*p+1) + ((visits.map Visit.estimateOps).sum + d.value*(3*p+3))) := by
  let d := depthRun q
  let est := estimator a small
  let bs := (DyadicCache.ladder a small d.value).2
  let s : Cursor a q := ⟨1,initial a small⟩
  have size (k : ℕ) : (DyadicCache.ladder a small k).2.length=k := by
    induction k with | zero => rfl | succ k ih => simp [DyadicCache.ladder,ih]
  have len : (actual a small).2.length = d.value := by
    have eqn := congrArg List.length (blocks est bs s)
    simpa only [List.length_map,bs,size] using eqn
  obtain ⟨val,work⟩ := charge est bs s
  have count := (FastMultiplier.depth_at q hq).2.2.1
  dsimp only
  rw [FastMultiplier.run_eq]
  refine ⟨val,len.trans count,?_⟩
  change d.ops+(natural (q-1) (4*p)).work+7+
    (d.value*(6*p+1)+(DyadicCache.descend est bs s.1 s.2).ops) = _
  rw [work,show bs.length=d.value from size _]
  rfl

/-- Supply both estimator reports in their production order, including the
one whose half is discarded. -/
def estimateCalls (a : Fin p → ℕ) (small : ∀ i,a i<q) : List (Work ℚ) :=
  (actual a small).2.flatMap (fun v => [v.left,v.right])

theorem call_count (a : Fin p → ℕ) (small : ∀ i,a i<q) (hq : 2≤q) :
    (estimateCalls a small).length = 2*(q-1).log2 := by
  have len (vs : List (Visit a q)) :
      (vs.flatMap fun v => [v.left,v.right]).length = 2*vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  exact (len _).trans (congrArg (2*·) (actual_run a small hq).2.1)

theorem comparison_observed (a : Fin p → ℕ) (small : ∀i,a i<q) (v : Visit a q)
    (mem : v ∈ (actual a small).2) :
    FastFloorBits.AtMultiplier q a small v.left.value ∧
      FastFloorBits.AtMultiplier q a small v.right.value := by
  obtain ⟨left,right⟩ := actual_reports a small v mem
  rw [left,right]
  exact FastFloorBits.comparison_observed a small v.block (actual_block a small v mem) v.start.1 v.start.2

theorem comparison_bits (a : Fin p → ℕ) (small : ∀i,a i<q) (hq : 2≤q) {H : ℕ}
    (modulus : q≤2^H) (v : Visit a q) (mem : v ∈ (actual a small).2) :
    Fits (FastFloorBits.width p H) v.left.value ∧ Fits (FastFloorBits.width p H) v.right.value := by
  have obs := comparison_observed a small v mem
  exact ⟨FastFloorBits.multiplier_bits a small hq modulus obs.1,
    FastFloorBits.multiplier_bits a small hq modulus obs.2⟩

end Multiflow.DoubleClique.MultiplierSearchExecution
