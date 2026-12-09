import Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalQueryBudget

/-! Arithmetic performed by the physical query and column-selection stages
of one original-price iteration. All edge-indexed tables store their entries
before either their values or their charges are read. -/
namespace Multiflow.DoubleClique.RawStepWork
open Island Island.EdgePriceQuery GeneratorAssembly CapacityRays RawPriceProgress RawPriceLoop
open private scan scan_spec entry entry_spec from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
variable {n m : ℕ} {G : Network n m}

private theorem getTab {k : ℕ} {α : Type*} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f)[i] = f i := Vector.getElem_ofFn i.isLt

private theorem sumBound {k C : ℕ} (f : Fin k → ℕ) (h : ∀ i, f i ≤ C) :
    ∑ i, f i ≤ k*C := by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

private def cell (r : Ray G) (e : Fin G.nE) : ℕ × ℕ :=
  match r with
  | .slack j => (if j=e then 2 else 0,1)
  | .path p =>
    let hit := scan e p.steps
    (if hit.1 then 1 else 0,hit.2)

private theorem cell_spec (r : Ray G) (e : Fin G.nE) :
    (cell r e).1 = r.column e ∧ (cell r e).2 ≤ G.nE+1 := by
  cases r with
  | slack j => by_cases h : j=e <;> simp [cell,Ray.column,h]
  | path p =>
    exact ⟨by simp [cell,Ray.column,Route.uses,(scan_spec e p.steps).1],
      (entry_spec (.path p) e).2⟩

private def totals (e : Fin G.nE) : List (Ray G) → ℕ × ℕ
  | [] => (0,0)
  | r::rs =>
    let a := cell r e
    let b := totals e rs
    (a.1+b.1,a.2+b.2+1)

private theorem totals_spec (e : Fin G.nE) (rs : List (Ray G)) :
    (totals e rs).1 = aggregate rs e ∧ (totals e rs).2 ≤ rs.length*(G.nE+2) := by
  induction rs with
  | nil => simp [totals,aggregate]
  | cons r rs ih =>
    constructor
    · change _+_ = _+_
      rw [(cell_spec r e).1,ih.1]
      rfl
    · simp only [totals,List.length_cons,Nat.succ_mul]
      have := (cell_spec r e).2
      omega

private def mass (e : Fin G.nE) : Counts G → ℕ × ℕ
  | [] => (0,0)
  | (p,z)::ps =>
    let hit := scan e p.steps
    let tail := mass e ps
    ((if hit.1 then z else 0)+tail.1,hit.2+tail.2+1)

private theorem mass_spec (e : Fin G.nE) (ps : Counts G) :
    (mass e ps).1 = RawPaths.loadUnits ps e ∧ (mass e ps).2 ≤ ps.length*(G.nE+2) := by
  induction ps with
  | nil => simp [mass,RawPaths.loadUnits]
  | cons z ps ih =>
    rcases z with ⟨p,z⟩
    constructor
    · simp [mass,RawPaths.loadUnits,ih.1,Route.uses,(scan_spec e p.steps).1]
    · have bound := (cell_spec (.path p) e).2
      change (scan e p.steps).2 ≤ G.nE+1 at bound
      simp only [mass,List.length_cons,Nat.succ_mul]
      omega

private def rowsWithWork (b : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) : Pool G × ℕ :=
  let tab := Vector.ofFn (fun e => mass e ps)
  let rows := (List.finRange G.nE).map (fun e =>
      (Ray.slack e, ((b e : ℚ)-(tab[e].1 : ℚ)/den)/2))
  (pathRows den ps ++ rows, ps.length + ∑ e : Fin G.nE, (tab[e].2+3))

private theorem rows_spec (b : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) :
    (rowsWithWork b den ps).1 = pool b den ps ∧
    (rowsWithWork b den ps).2 ≤ ps.length+G.nE*(ps.length*(G.nE+2)+3) := by
  constructor
  · simp [rowsWithWork,pool,slackAmount,getTab,(mass_spec _ _).1]
  · change ps.length + _ ≤ _
    apply Nat.add_le_add_left
    apply sumBound
    intro e
    simp only [getTab]
    exact Nat.add_le_add_right (mass_spec e ps).2 3

private def dotWithWork (u : Fin G.nE → ℚ) (r : Ray G) : ℚ × ℕ :=
  let tab := Vector.ofFn (fun e => entry r e)
  (∑ e : Fin G.nE, u e * tab[e].1, ∑ e : Fin G.nE, (tab[e].2+2))

private theorem dot_spec (u : Fin G.nE → ℚ) (r : Ray G) :
    (dotWithWork u r).1 = projection u r ∧ (dotWithWork u r).2 ≤ G.nE*(G.nE+3) := by
  constructor
  · simp [dotWithWork,getTab,(entry_spec _ _).1,projection,column]
  · apply sumBound
    intro i
    simpa only [getTab,Nat.add_assoc] using Nat.add_le_add_right (entry_spec r i).2 2

private def findWithWork (u : Fin G.nE → ℚ) (T : ℚ) :
    Pool G → Option (Ray G × ℚ) × ℕ
  | [] => (none,0)
  | z::zs =>
    let p := dotWithWork u z.1
    if T < z.2 ∧ 0 < p.1 then (some z,p.2+2)
    else
      let tail := findWithWork u T zs
      (tail.1,p.2+2+tail.2)

private theorem find_spec (u : Fin G.nE → ℚ) (T : ℚ) (rows : Pool G) :
    (findWithWork u T rows).1 = select u T rows ∧
      (findWithWork u T rows).2 ≤ rows.length*(G.nE*(G.nE+3)+2) := by
  induction rows with
  | nil => simp [findWithWork,select]
  | cons z zs ih =>
    have val := (dot_spec u z.1).1
    have bound := (dot_spec u z.1).2
    by_cases pass : T < z.2 ∧ 0 < projection u z.1
    · simp [findWithWork,val,pass,select,List.find?_cons,Nat.succ_mul]
      omega
    · simpa [findWithWork,val,pass,select,List.find?_cons,Nat.succ_mul,ih.1] using
        (show (findWithWork u T zs).1 = select u T zs ∧
          (dotWithWork u z.1).2+2+(findWithWork u T zs).2 ≤
          zs.length*(G.nE*(G.nE+3)+2)+(G.nE*(G.nE+3)+2) from ⟨ih.1,by omega⟩)

/-- The physical pool and the first qualifying ray, including route scans,
slack loads, divisions, dot products and threshold comparisons. -/
def choose (b : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) (u : Fin G.nE → ℚ)
    (T : ℚ) : Option (Ray G × ℚ) × ℕ :=
  let p := rowsWithWork b den ps
  let ans := findWithWork u T p.1
  (ans.1,p.2 + ans.2)

theorem choose_spec (b : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) (u : Fin G.nE → ℚ)
    (T : ℚ) :
    (choose b den ps u T).1 = select u T (pool b den ps) ∧
    (choose b den ps u T).2 ≤ ps.length+G.nE*(ps.length*(G.nE+2)+3)+
      (ps.length+G.nE)*(G.nE*(G.nE+3)+2) := by
  have hp := rows_spec b den ps
  have hf := find_spec u T (rowsWithWork b den ps).1
  exact ⟨hf.1.trans (congrArg (select u T) hp.1), Nat.add_le_add hp.2
    (hf.2.trans_eq (by rw [hp.1]; simp [pool,pathRows]))⟩


open private logCost logCost_value logFrom_ops from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

/-- First component is the next power; the list stores all smaller powers in
descending order. One doubling per entry constructs the whole table. -/
private def powers : ℕ → ℕ × List ℕ
  | 0 => (1,[])
  | k+1 => let p := powers k; (p.1+p.1,p.1::p.2)

private theorem powers_val (k : ℕ) : (powers k).1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powers,ih,pow_succ,Nat.mul_two]

private def descend : List ℕ → ℚ → ℕ × ℕ
  | [], _ => (0,0)
  | t::ts, x =>
    if (t:ℚ) ≤ x then let q := descend ts (x-t); (t+q.1,q.2+3)
    else let q := descend ts x; (q.1,q.2+1)

private theorem descend_spec (k : ℕ) (x : ℚ) :
    (descend (powers k).2 x).1 = (floorBits k x).1 ∧
    (descend (powers k).2 x).2 ≤ 3*k := by
  induction k generalizing x with
  | zero => simp [powers,descend,floorBits]
  | succ k ih =>
    by_cases h : (↑(2^k : ℕ) : ℚ) ≤ x
    · simp only [powers,descend,powers_val,if_pos h,floorBits,Nat.mul_succ]
      exact ⟨congrArg _ (ih _).1,Nat.add_le_add_right (ih _).2 3⟩
    · simp only [powers,descend,powers_val,if_neg h,floorBits,Nat.mul_succ]
      exact ⟨(ih _).1,by have := (ih x).2; omega⟩

private theorem width_eq (x : ℕ) (p : 0<x) : Nat.clog 2 (x+1) = x.log2+1 := by
  rw [Nat.log2_eq_log_two]
  apply Nat.le_antisymm
  · exact (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (Nat.lt_pow_succ_log_self (by decide) x)
  · exact (Nat.pow_lt_iff_lt_clog (by decide : 1<2)).mp
      (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 p.ne'))

def queryLimit (E H r : ℕ) := radius E H + penalty E H*(2*r)

/-- The entire capacity vector on a nonzero residual. All coordinates reuse
one table of dyadic thresholds and one list of old physical rays. -/
def moving (old : Pool G) (u : Fin G.nE → ℚ) (H : ℕ) : Vector ℕ G.nE × ℕ :=
  let rs := old.map Prod.fst
  let M := radius G.nE H
  let B := penalty G.nE H
  let top := M+B*(2*old.length)
  let bits := logCost (top+1)
  let mids := powers bits.value
  let tab := Vector.ofFn fun e =>
    let v := totals e rs
    let f := descend mids.2 (M*u e + B*(v.1:ℕ))
    (f.1,v.2+f.2+3)
  (Vector.ofFn (fun e => tab[e].1), 22+old.length+bits.ops+bits.value+∑ e : Fin G.nE, tab[e].2)

theorem moving_spec (old : Pool G) (u : Fin G.nE → ℚ) (H : ℕ) :
    (∀ e : Fin G.nE, (moving old u H).1[e] = (query old u H e).1) ∧
    (moving old u H).2 ≤
      let w := Nat.clog 2 (queryLimit G.nE H old.length+1)
      23+old.length+4*w+G.nE*(old.length*(G.nE+2)+3*w+3) := by
  let top := queryLimit G.nE H old.length
  have pos : 0 < top := by dsimp [top,queryLimit,radius]; positivity
  have bits := logCost_value (top+1)
  have ops : (logCost (top+1)).ops = 1+3*Nat.clog 2 (top+1) := by
    rw [←bits]; exact logFrom_ops _ 1 _
  constructor
  · intro e
    simp only [moving,getTab]
    rw [(descend_spec ..).1,(totals_spec ..).1]
    unfold query
    change (floorBits (logCost (top+1)).value _).1 = (floorBits (top.log2+1) _).1
    rw [bits,width_eq top pos]
  · unfold moving
    simp only [getTab]
    change 22+old.length+(logCost (top+1)).ops+(logCost (top+1)).value+_ ≤ _
    rw [ops,bits]
    apply Nat.add_le_add (by dsimp only [top]; omega)
    apply sumBound
    intro e
    have t := (totals_spec e (old.map Prod.fst)).2
    simp only [List.length_map] at t
    apply Nat.add_le_add_right
    apply Nat.add_le_add t
    exact (descend_spec ..).2.trans_eq (congrArg (3*·) bits)

def stationary (rs : List (Ray G)) : Vector ℕ G.nE × ℕ :=
  let tab := Vector.ofFn (fun e => totals e rs)
  (Vector.ofFn (fun e => tab[e].1), ∑ e : Fin G.nE, tab[e].2)

theorem stationary_spec (rs : List (Ray G)) :
    (∀ e : Fin G.nE, (stationary rs).1[e] = aggregate rs e) ∧
    (stationary rs).2 ≤ G.nE*(rs.length*(G.nE+2)) := by
  simp only [stationary,getTab]
  exact ⟨fun e => (totals_spec e rs).1,sumBound _ fun e => (totals_spec e rs).2⟩


open private old_space aggregate_size space_lt rank_le from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop

abbrev MeteredOracle (G : Network n m) (H : ℕ) :=
  (b : Fin G.nE → ℕ) → (∀ e, b e ≤ limit G.nE H) → Reply G b H × ℕ

/-- A uniform per-call allowance for all non-oracle, non-projection arithmetic. -/
def stepAllowance (E H : ℕ) :=
  let w := Nat.clog 2 (limit E H + 1)
  25+E+4*w+E*(E*(E+2)+3*w+3)+H+E*(H*(E+2)+3)+H*(E*(E+3)+2)

private theorem query_le_limit (E H r : ℕ) (le : r ≤ E) : queryLimit E H r ≤ limit E H := by
  have t := Nat.mul_le_mul_left (penalty E H) (Nat.mul_le_mul_left 2 le)
  unfold queryLimit limit
  omega

/-- Signed representation returned by the terminating projection. -/
structure TerminalSupport (c : Fin G.nE → ℕ) where
  rows : Pool G
  length_le : rows.length ≤ G.nE
  coeff : ∀ e, (c e : ℚ) = represented rows e
  tight : ∀ f ∈ minimizers G c, ∀ z ∈ rows, z.1.Tight (lengthOf (G:=G) f.val)

private inductive Action (c : Fin G.nE → ℕ) (rs : List (Ray G)) where
  | done (g : Pinned G) (opt : g ∈ minimizers G c) (terminal : TerminalSupport c)
  | add (r : Ray G) (fresh : column r ∉ space rs) (inv : Kept c (r::rs))

private structure Round (c : Fin G.nE → ℕ) (rs : List (Ray G)) (H : ℕ)
    (bounded : MeteredOracle G H) where
  action : Action c rs
  stepOps : ℕ
  oracleOps : ℕ
  step_le : stepOps ≤ stepAllowance G.nE H
  oracle_le : ∀ K, (∀ b h, (bounded b h).2 ≤ K) → oracleOps ≤ K

private def round (c : Fin G.nE → ℕ) (H : ℕ) (rs : List (Ray G)) (kept : Kept c rs)
    (dim : rs.length ≤ G.nE) (dir : Direction G c rs) (bounded : MeteredOracle G H) :
    Round c rs H bounded :=
  match dir with
  | .zero old same decomp =>
    let q := stationary rs
    let b (e : Fin G.nE) := q.1[e]
    have eq : b = aggregate rs := funext (stationary_spec rs).1
    have legal (e) : b e ≤ limit G.nE H := by
      have size := (aggregate_size rs e).trans (Nat.mul_le_mul_left 2 dim)
      rw [eq]; unfold limit; omega
    let ans := bounded b legal
    let win := zero_projection_minimizes c old decomp
      (fun f hf z hz => kept f hf z.1 (same ▸ List.mem_map_of_mem hz)) ans.1.label
      (by rw [same,←eq]; exact ans.1.minimizes)
    ⟨.done ans.1.label win ⟨old,by simpa [←same] using dim,decomp,
        fun f hf z hz => kept f hf z.1 (same ▸ List.mem_map_of_mem hz)⟩,q.2,ans.2,by
      have h := (stationary_spec rs).2.trans
        (Nat.mul_le_mul_left G.nE (Nat.mul_le_mul_right _ dim))
      unfold stepAllowance
      exact h.trans (by dsimp only; ring_nf; omega),
      fun _ bound => bound b legal⟩
  | .move old same u a pos decomp orth unit norm =>
    let q := moving old u H
    let b (e : Fin G.nE) := q.1[e]
    have eq : ∀ e, b e = (query old u H e).1 := (moving_spec old u H).1
    have len : old.length ≤ G.nE := by simpa [←same] using dim
    have upper := query_le_limit G.nE H old.length len
    have legal (e) : b e ≤ limit G.nE H := (eq e).le.trans
      ((query_spec c old u H a pos decomp unit e).2.1.trans upper)
    let ans := bounded b legal
    let row := choose b ans.1.den ans.1.paths u (threshold G.nE)
    have found := (choose_spec b ans.1.den ans.1.paths u (threshold G.nE)).1
    have eql : b = fun e => (query old u H e).1 := funext eq
    have progress := physical_progress c old H ans.1.den u a pos decomp orth unit norm
      (fun f hf z hz => kept f hf z.1 (same ▸ List.mem_map_of_mem hz))
      ans.1.paths ans.1.count (eql ▸ ans.1.valid) ⟨ans.1.label,eql ▸ ans.1.gap⟩
    have physical : q.2 + row.2 + 2 ≤ stepAllowance G.nE H := by
      have w := Nat.clog_mono_right 2 (Nat.add_le_add_right upper 1)
      have fit := (moving_spec old u H).2
      have pick := (choose_spec b ans.1.den ans.1.paths u (threshold G.nE)).2
      have rows := ans.1.count
      have paths : ans.1.paths.length ≤ H := by omega
      change (moving old u H).2 + (choose b ans.1.den ans.1.paths u (threshold G.nE)).2 + 2 ≤ _
      unfold stepAllowance
      dsimp only at fit ⊢
      calc
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add fit pick) 2
        _ ≤ _ := by
          have hq := Nat.mul_le_mul_left G.nE
            (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right (G.nE+2) len)
              (Nat.mul_le_mul_left 3 w)) 3)
          have hs := Nat.mul_le_mul_left G.nE (Nat.add_le_add_right (Nat.mul_le_mul_right (G.nE+2) paths) 3)
          have hf := Nat.mul_le_mul_right (G.nE*(G.nE+3)+2) rows
          omega
    match h : row.1 with
    | none => False.elim (by
        obtain ⟨z,_,hz,_⟩ := progress
        rw [←eql] at hz
        exact Option.noConfusion (h.symm.trans (found.trans hz)))
    | some z =>
      have info : column z.1 ∉ space rs ∧
          ∀ f ∈ minimizers G c, z.1.Tight (lengthOf (G:=G) f.val) := by
        obtain ⟨y,_,hy,fresh,tight⟩ := progress
        rw [←eql] at hy
        have : z = y := Option.some.inj (h.symm.trans (found.trans hy))
        subst y
        exact ⟨by simpa [old_space,same] using fresh,tight⟩
      ⟨.add z.1 info.1 (by
        intro f hf r hr
        rcases List.mem_cons.mp hr with rfl|tail
        · exact info.2 f hf
        · exact kept f hf r tail),q.2+row.2+2,ans.2,physical,fun _ bound => bound b legal⟩

/-- Arithmetic on the actual rank-increasing path. The bounded backend
returns its reply and charge together on each visited capacity vector. -/
structure Report (c : Fin G.nE → ℕ) (H : ℕ) (bounded : MeteredOracle G H) (fuel : ℕ) where
  label : {g : Pinned G // g ∈ minimizers G c}
  terminal : TerminalSupport c
  calls : ℕ
  projectionOps : ℕ
  stepOps : ℕ
  oracleOps : ℕ
  calls_le : calls ≤ fuel+1
  projection_le : projectionOps ≤ calls*(32*(G.nE+1)^3)
  step_le : stepOps ≤ calls*stepAllowance G.nE H
  oracle_le : ∀ K, (∀ b h, (bounded b h).2 ≤ K) → oracleOps ≤ calls*K

private def run (c : Fin G.nE → ℕ) (H : ℕ) (bounded : MeteredOracle G H) :
    (fuel : ℕ) → (rs : List (Ray G)) → Kept c rs → rs.length+fuel ≤ G.nE →
    G.nE ≤ Module.finrank ℚ (space rs)+fuel → Report c H bounded fuel
  | fuel, rs, kept, dim, budget =>
    let p := RawPriceProjection.directionWithWork c rs
    let t := round c H rs kept (by omega) p.1 bounded
    have proj := RawPriceProjection.direction_work c rs (by omega)
    match t.action with
    | .done g opt term => ⟨⟨g,opt⟩,term,1,p.2,t.stepOps,t.oracleOps,by omega,by simpa using proj,
        by simpa using t.step_le,fun K bound => by simpa using t.oracle_le K bound⟩
    | .add r fresh next =>
      have inc := Submodule.finrank_lt_finrank_of_lt (space_lt rs r fresh)
      match fuel with
      | 0 => False.elim (by have := rank_le (r::rs); omega)
      | fuel+1 =>
        let z := run c H bounded fuel (r::rs) next (by simp; omega) (by omega)
        ⟨z.label,z.terminal,z.calls+1,z.projectionOps+p.2,z.stepOps+t.stepOps,z.oracleOps+t.oracleOps,
          Nat.add_le_add_right z.calls_le 1,
          by rw [Nat.succ_mul]; exact Nat.add_le_add z.projection_le proj,
          by rw [Nat.succ_mul]; exact Nat.add_le_add z.step_le t.step_le,
          fun K bound => by rw [Nat.succ_mul]; exact Nat.add_le_add (z.oracle_le K bound) (t.oracle_le K bound)⟩

def solve (c : Fin G.nE → ℕ) (H : ℕ) (bounded : MeteredOracle G H) : Report c H bounded G.nE :=
  run c H bounded G.nE [] (by simp [Kept]) (by simp) (by omega)


open OptimizedPricing SparseNewton QueryBudget
open private log_monomial from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

theorem stepAllowance_bound (G : Network n m) :
    let s := 1+G.nV+G.nE
    stepAllowance G.nE (OriginalQueryBudget.rowBudget G) ≤
      500*s^3*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let H := OriginalQueryBudget.rowBudget G
  let D := graphSize G
  have es : G.nE ≤ s := by dsimp [s]; omega
  have term := terminal_count G
  have ns : n ≤ s := by dsimp [s]; omega
  have ms : m ≤ s := by dsimp [s]; omega
  have lg {u : ℕ} (h : u ≤ s) : u.log2 ≤ Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right h).trans (Nat.log_le_clog 2 s)
  have kl : 1+k n m ≤ 4*L := by
    have := lg ns; have := lg ms
    dsimp [k,L]; omega
  have ks : 1+k n m ≤ 8*s := by
    have := Nat.log2_le_self n; have := Nat.log2_le_self m
    dsimp [k,s] at *; omega
  have Hle : H ≤ 4*L*s := (OriginalQueryBudget.rowBudget_le G).trans (Nat.mul_le_mul_right s kl)
  have dlog := log_monomial D s 1 3 2 0
    ((Nat.mul_le_mul_right s ks).trans_eq (by ring))
  have wlog := OriginalQueryBudget.original_log G (OriginalQueryBudget.rowBudget_le G)
    (le_refl (limit G.nE H))
  change 1+Nat.clog 2 D+Nat.clog 2 (limit G.nE H+1) ≤ 10*(1+Nat.clog 2 D) at wlog
  have wle : Nat.clog 2 (limit G.nE H+1) ≤ 40*L := by dsimp [L]; omega
  change stepAllowance G.nE H ≤ 500*s^3*L
  unfold stepAllowance
  dsimp only
  calc
    _ ≤ 25+s+4*(40*L)+s*(s*(s+2)+3*(40*L)+3)+4*L*s+
        s*(4*L*s*(s+2)+3)+(4*L*s)*(s*(s+3)+2) := by gcongr
    _ ≤ _ := by
      have sp : s ≠ 0 := by dsimp [s]; omega
      have lp : L ≠ 0 := by dsimp [L]; omega
      obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero sp
      obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero lp
      rw [hx,hy]
      simp only [Nat.succ_eq_add_one]
      ring_nf
      omega

/-- Sum of real query construction and physical selection charges on the
actual rank path, with the row allowance of the bounded pricing oracle. -/
theorem solve_step_bound (c : Fin G.nE → ℕ)
    (bounded : MeteredOracle G (OriginalQueryBudget.rowBudget G)) :
    let s := 1+G.nV+G.nE
    (solve c _ bounded).stepOps ≤ 500*s^4*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  have count := (solve c _ bounded).calls_le
  have fit : (solve c _ bounded).calls ≤ s := by dsimp [s]; omega
  exact (solve c _ bounded).step_le.trans ((Nat.mul_le_mul fit (stepAllowance_bound G)).trans_eq (by ring))

end Multiflow.DoubleClique.RawStepWork
