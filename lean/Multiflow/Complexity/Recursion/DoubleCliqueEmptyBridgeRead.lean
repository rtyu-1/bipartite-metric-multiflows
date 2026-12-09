import Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
import Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork
import Multiflow.Optimization.Pricing.DoubleCliqueBoundedGridSearch

/-! Read an empty bridge between two star shores on the supported graph.
A three-arm shore uses the half triangle. Repeated outer terminals give
a zero-length pair and are skipped. A two-arm shore uses the full pair.
All physical edge IDs, including dead parallel records, are preserved. -/
namespace Multiflow.DoubleClique.Island.EmptyBridgeRead
open GeneratorAssembly RawPaths
open Multiflow.AlgorithmArithmeticCG (Work)
variable {n m k : ℕ} {G : Network n m}

private structure Arm (G : Network n m) where
  center : Fin G.nV
  root : Fin G.nV
  edge : Fin G.nE

private structure Parts (G : Network n m) where
  interior : List (Fin G.nE)
  arms : List (Arm G)
  direct : List Record

private abbrev Roots (G : Network n m) := Vector (Option (Terminal n m)) G.nV

private def classify (c : Fin G.nE → ℕ) (k : ℕ) (roots : Roots G) :
    List (Fin G.nE) → Parts G
  | [] => ⟨[],[],[]⟩
  | e::es =>
    let tail := classify c k roots es
    let (u,v) := G.edge e
    if c e=0 || u=v then tail else
      match roots[u.val],roots[v.val] with
      | none,none => {tail with interior := e::tail.interior}
      | none,some _ => {tail with arms := ⟨u,v,e⟩::tail.arms}
      | some _,none => {tail with arms := ⟨v,u,e⟩::tail.arms}
      | some _,some _ => {tail with direct := ⟨u.val,v.val,k*c e,[e.val]⟩::tail.direct}

private def pair (z : ℕ) (a b : Arm G) : List Record :=
  if z=0 || a.root=b.root then [] else [⟨a.root.val,b.root.val,z,[a.edge.val,b.edge.val]⟩]

private def shore (k : ℕ) : List (Arm G) → Option (List Record)
  | [] | [_] => some []
  | [a,b] => some (pair k a b)
  | [a,b,c] => some (pair (k/2) a b ++ pair (k/2) b c ++ pair (k/2) c a)
  | _ => none

private def prepare (k : ℕ) (p : Parts G) : Option (Fin G.nE × List Record) := do
  let [bridge] := p.interior | none
  let left ← shore k (p.arms.filter fun a => a.center==(G.edge bridge).1)
  let right ← shore k (p.arms.filter fun a => a.center==(G.edge bridge).2)
  return (bridge,p.direct++left++right)

def candidates (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) : Option (Fin G.nE × List Record) :=
  let roots := OptimizedPricing.SparseNewton.Prepared.owners G
  prepare k (classify c k roots (List.finRange G.nE))

private abbrev Short (xs : List Record) := ∀ r∈xs, r.edges.length≤2

private theorem appendShort {xs ys : List Record} (a : Short xs) (b : Short ys) : Short (xs++ys) := by
  intro r h
  exact (List.mem_append.mp h).elim (a r) (b r)

private theorem classify_bound (c : Fin G.nE → ℕ) (k : ℕ) (roots : Roots G) (es : List (Fin G.nE)) :
    let d := (classify c k roots es).direct
    d.length ≤ es.length ∧ Short d := by
  induction es with
  | nil => exact ⟨le_rfl,by simp [classify,Short]⟩
  | cons e es ih =>
    have step := ih.1.trans (Nat.le_succ _)
    simp only [classify,List.length_cons]
    split
    · exact ⟨step,ih.2⟩
    · cases roots[(G.edge e).1.val] <;> cases roots[(G.edge e).2.val] <;>
        try exact ⟨step,ih.2⟩
      exact ⟨Nat.succ_le_succ ih.1,fun r mem => (List.mem_cons.mp mem).elim
        (fun eq => eq ▸ (show 1≤2 by decide)) (ih.2 r)⟩

private theorem pair_bound (z : ℕ) (a b : Arm G) :
    (pair z a b).length≤1 ∧ Short (pair z a b) := by
  unfold pair
  split <;> simp [Short]

private theorem shore_bound (k : ℕ) (xs : List (Arm G)) {rs : List Record}
    (eq : shore k xs=some rs) : rs.length≤3 ∧ Short rs := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨u,us⟩⟩⟩⟩
  · cases eq; exact ⟨by decide,by simp [Short]⟩
  · cases eq; exact ⟨by decide,by simp [Short]⟩
  · cases eq; exact ⟨(pair_bound k a b).1.trans (by decide),(pair_bound k a b).2⟩
  · cases eq
    have h := pair_bound (k/2) a b
    have i := pair_bound (k/2) b c
    have j := pair_bound (k/2) c a
    exact ⟨by simp only [List.length_append];omega,appendShort (appendShort h.2 i.2) j.2⟩
  · cases eq

theorem candidates_bound (c : Fin G.nE → ℕ) (k : ℕ) {e : Fin G.nE} {rs : List Record}
    (found : candidates G c k=some (e,rs)) : rs.length≤G.nE+6 ∧ Short rs := by
  let p := classify c k (OptimizedPricing.SparseNewton.Prepared.owners G) (List.finRange G.nE)
  have bounds := classify_bound c k (OptimizedPricing.SparseNewton.Prepared.owners G) (List.finRange G.nE)
  change p.direct.length ≤ (List.finRange G.nE).length ∧ Short p.direct at bounds
  rw [List.length_finRange] at bounds
  change prepare k p=some (e,rs) at found
  unfold prepare at found
  split at found <;> try contradiction
  next bridge _ =>
    let l := p.arms.filter (fun a => a.center==(G.edge bridge).1)
    let r := p.arms.filter (fun a => a.center==(G.edge bridge).2)
    change ((shore k l).bind fun a => (shore k r).bind fun b => some (bridge,p.direct++a++b))=some (e,rs) at found
    cases a : shore k l <;> simp only [a,Option.bind_none,Option.bind_some,reduceCtorEq] at found
    next => contradiction
    next left =>
      cases b : shore k r <;> simp only [b,Option.bind_none,Option.bind_some,reduceCtorEq] at found
      next => contradiction
      next right =>
        cases found
        obtain ⟨al,as⟩ := shore_bound k _ a
        obtain ⟨bl,bs⟩ := shore_bound k _ b
        exact ⟨by simp only [List.length_append]; omega,appendShort (appendShort bounds.2 as) bs⟩

/-- Real triangle inequality gives the optimum of the three-arm shore LP
in closed form, even when some outer terminals are equal. The quantities
x,y,z are the loads routed between successive pairs of arms. -/
theorem three_arm_bound (a b c x y z : ℝ) (ab : a ≤ b+c) (bc : b ≤ a+c) (ca : c ≤ a+b)
    (first : x+z≤1) (second : x+y≤1) (third : y+z≤1) :
    2*(a*x+b*y+c*z) ≤ a+b+c := by
  have h₁ := mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr first)
  have h₂ := mul_nonneg (sub_nonneg.mpr ca) (sub_nonneg.mpr second)
  have h₃ := mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr third)
  nlinarith

private def erased (c : Fin G.nE → ℕ) (e : Fin G.nE) (j : Fin G.nE) :=
  if j=e then 0 else c j

structure Solution (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) where
  bridge : Fin G.nE
  rows : Counts G
  optimal : Optimal G c (interpret k rows)
  empty : loadUnits rows bridge=0

private def certify (hk : 0<k) (c : Fin G.nE → ℕ) (base : ℕ)
    (existsOpt : ∃ J,Optimal G c J)
    (attained : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (e : Fin G.nE) (ps : Counts G) : Option (Solution G c k) := by
  if ok : checkCapacity (erased c e) k ps=true then
    if eq : 2*rewardUnits ps=base*k then
      have fit := (checkCapacity_sound (erased c e) k ps ok).1
      have fe : Feasible G c (interpret k ps) := ⟨fit.1,fun j =>
        (fit.2 j).trans (Nat.cast_le.mpr (by by_cases h : j=e <;> simp [erased,h]))⟩
      have empty : loadUnits ps e=0 := by
        have b := ((of_decide_eq_true ok).2 e)
        simpa [erased] using b
      refine some ⟨e,ps,⟨fe,fun F f => ?_⟩,empty⟩
      obtain ⟨J,best⟩ := existsOpt
      apply (best.2 F f).trans_eq
      rw [value_interpret,eq_div_iff (by exact_mod_cast hk.ne' : (k:ℝ)≠0)]
      have h : (2:ℝ)*(rewardUnits ps:ℝ)=(base:ℝ)*k := by exact_mod_cast eq
      rw [attained J best] at h
      nlinarith
    else exact none
  else exact none

/-- The parser's live counter is combined with the owner table, supported
edge classification, shore filters and the per-physical-edge load test.
Each decoded row has at most two edges. -/
def attemptWithWork (hk : 0<k) (c : Fin G.nE → ℕ) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (attained : ∀ J,Optimal G c J → (base:ℝ)=2*value J) : Work (Option (Solution G c k)) :=
  let roots := OptimizedPricing.SparseNewton.Prepared.ownerTable G
  let start := roots.ops+12*G.nE+16
  match prepare k (classify c k roots.value (List.finRange G.nE)) with
  | none => ⟨none,start⟩
  | some (e,rs) =>
    let parse := RawParseWork.parseWithWork G rs
    match parse.value with
    | none => ⟨none,start+parse.ops⟩
    | some ps => ⟨certify hk c base existsOpt attained e ps,
        start+parse.ops+(6*G.nE+4)*(rs.length+1)⟩

def attempt (hk : 0<k) (c : Fin G.nE → ℕ) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (attained : ∀ J,Optimal G c J → (base:ℝ)=2*value J) : Option (Solution G c k) :=
  (attemptWithWork hk c base existsOpt attained).value

open private checksBound sum_le from Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork

theorem attempt_work (hk : 0<k) (c : Fin G.nE → ℕ) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (attained : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :
    (attemptWithWork hk c base existsOpt attained).ops ≤
      G.nV*(n+m)+12*G.nE+16+(n+m+(G.nE+6)*(40+8*(n+m)))+(6*G.nE+4)*(G.nE+7) := by
  let roots := OptimizedPricing.SparseNewton.Prepared.ownerTable G
  have start := OptimizedPricing.SparseNewton.Prepared.owner_table_ops G
  change roots.ops≤G.nV*(n+m) at start
  unfold attemptWithWork
  dsimp only
  split
  · change roots.ops+12*G.nE+16≤_
    omega
  · next e rs hit =>
    have ⟨len,short⟩ := candidates_bound c k (show candidates G c k=some (e,rs) from hit)
    have parsed : (RawParseWork.parseWithWork G rs).ops ≤ n+m+(G.nE+6)*(40+8*(n+m)) := by
      apply (RawParseWork.parse_spec G rs).2.trans (Nat.add_le_add_left _ _)
      apply (sum_le _ (40+8*(n+m)) rs ?_).trans (Nat.mul_le_mul_right _ len)
      intro r h
      have small := short r h
      have ds : r.edges.length=0 ∨ r.edges.length=1 ∨ r.edges.length=2 := by omega
      rcases ds with sz|sz|sz <;> simp [RawParseWork.rowBound,checksBound,sz] <;> omega
    have cert := Nat.mul_le_mul_left (6*G.nE+4) (by omega : rs.length+1≤G.nE+7)
    split
    · change roots.ops+12*G.nE+16+(RawParseWork.parseWithWork G rs).ops≤_
      omega
    · change roots.ops+12*G.nE+16+(RawParseWork.parseWithWork G rs).ops+(6*G.nE+4)*(rs.length+1)≤_
      omega

/-- Call the expensive fallback only when the two local shore tables do
not certify the cached optimum. -/
def orElse (hk : 0<k) (c : Fin G.nE → ℕ) (base : ℕ) (existsOpt : ∃ J,Optimal G c J)
    (attained : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (fallback : Unit → {ps : Counts G // Optimal G c (interpret k ps)}) :
    {ps : Counts G // Optimal G c (interpret k ps)} :=
  match attempt hk c base existsOpt attained with
  | some hit => ⟨hit.rows,hit.optimal⟩
  | none => fallback ()

end Multiflow.DoubleClique.Island.EmptyBridgeRead
