import Multiflow.Algorithm.LineMetrics.DoubleCliqueSharpLineRegisters
import Multiflow.Optimization.FlowRecovery.DoubleCliqueGridPeelWork

/-! Count the signed incidence accumulations, orient the odd physical edges,
and remove whole bottlenecks with the measured reverse support search. The
opposite orientation occurs only in the optimality proof. -/
namespace Multiflow.DoubleClique.LineFlow
open GeneratorAssembly RawPaths
open Multiflow.AlgorithmArithmeticSparse (Work)
open private LineFlow.signs from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineNumerator
open private LineFlow.endpoint_le from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow
open private LineFlow.minimum from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
open private GridPeelWork.traceOps_bound from Multiflow.Optimization.FlowRecovery.DoubleCliqueGridPeelWork
variable {n m : ℕ} {G : Network n m}

private def incidence (e : E G) : List (E G × V G) → Work ℤ
  | [] => ⟨0,1⟩
  | (f,w)::tail =>
    let rest := incidence e tail
    if e=f then ⟨(if w=(G.edge f).2 then 1 else -1)+rest.value,rest.ops+5⟩
    else ⟨0+rest.value,rest.ops+2⟩

private theorem incidence_value (e : E G) (xs : List (E G × V G)) :
    (incidence e xs).value = LineFlow.signs G e xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨f,w⟩
    by_cases eq : e=f
    · subst f; simp [incidence,LineFlow.signs,ih]
    · simp [incidence,LineFlow.signs,eq,ih]

private theorem incidence_ops (e : E G) (xs : List (E G × V G)) :
    (incidence e xs).ops ≤ 5*xs.length+1 := by
  induction xs with
  | nil => simp [incidence]
  | cons x xs ih =>
    rcases x with ⟨f,w⟩
    by_cases eq : e=f
    · simp only [incidence,if_pos eq,List.length_cons];omega
    · simp only [incidence,if_neg eq,List.length_cons];omega

private def numeratorRead (e : E G) : Counts G → Work ℤ
  | [] => ⟨0,1⟩
  | (r,w)::tail =>
    let a := incidence e r.steps
    let rest := numeratorRead e tail
    ⟨a.value*(if shortScore r.src ≤ shortScore r.dst then (w:ℤ) else -(w:ℤ))+rest.value,
      a.ops+rest.ops+10⟩

private theorem numerator_value (e : E G) (ps : Counts G) :
    (numeratorRead e ps).value=numerator shortScore ps e := by
  induction ps with
  | nil => rfl
  | cons z ps ih => rcases z with ⟨r,w⟩;simp only [numeratorRead,numerator,incidence_value,ih]

private theorem numerator_ops (e : E G) (ps : Counts G) :
    (numeratorRead e ps).ops ≤ ps.length*(5*G.nE+11)+1 := by
  induction ps with
  | nil => simp [numeratorRead]
  | cons z ps ih =>
    rcases z with ⟨r,w⟩
    have len : r.steps.length≤G.nE := by simpa using (Multiflow.DoubleClique.edges_nodup _ r.walksTo r.simple).length_le_card
    have one := incidence_ops e r.steps
    change _+_+10 ≤ (ps.length+1)*(5*G.nE+11)+1
    rw [Nat.add_mul,one_mul]
    omega

private abbrev Integral (G : Network n m) (c : E G→ℕ) :=
  {rows : Counts G // Optimal G c (interpret 1 rows) ∧ OnGrid 1 (interpret 1 rows)}

private def lineBudget (G : Network n m) (rows : ℕ) :=
  G.nE*(rows*(5*G.nE+11)+1) + 96*(1+G.nV+G.nE)^3

/-- Signed physical edge values after the odd-edge orientation and division by two. -/
def lineRoundedArcs (ps : Counts G) (c : E G→ℕ) (top : Optimal G c (interpret 2 ps)) : E G→ℤ :=
  let x := numerator shortScore ps
  roundArc x (oddOrientation G x (numerator_valid shortScore ps c top.1).1).val

private theorem sign_transport (x y : E G → ℤ) (eqn : x=y) (balanced other) :
    (oddOrientationWithWork G x balanced).val=(oddOrientation G y other).val := by
  subst y
  rfl

private theorem peel_transport (a b : E G→ℤ) (eqn : a=b) (balanced) :
    ∃ h,(ReverseSupport.decompose G a balanced).val=(ReverseSupport.decompose G b h).val := by
  subst b
  exact ⟨balanced,rfl⟩

private def measured (hn : 0<n) (hm : 0<m) (line : n+m≤3) (ps : Counts G) (c : E G→ℕ)
    (top : Optimal G c (interpret 2 ps)) :
    {w : Work (Integral G c) // w.value.val.length≤G.nE ∧ w.ops≤lineBudget G ps.length ∧
      ∃ h,w.value.val=(ReverseSupport.decompose G (lineRoundedArcs ps c top) h).val} := by
  let vals := Vector.ofFn fun e : E G => numeratorRead e ps
  let x (e : E G) := vals[e].value
  have same : x=numerator shortScore ps := funext fun e => by simp [x,vals,numerator_value]
  have valid := numerator_valid shortScore ps c top.1
  rw [← same] at valid
  let orientation := oddOrientationWithWork G x valid.1
  let z : E G→ℤ := orientation.val
  let j := roundArc x z
  have jf := roundArc_valid orientation.property.1 valid.2 valid.1 orientation.property.2
  let peel := ReverseSupport.decompose G j jf.1
  have loads := peel.property.1
  have gain (p : V G→ℝ) (met : MetricPotential G p) :=
    (peel.property.2.1 p).le.trans (LineFlow.endpoint_le p met _ (nonneg_interpret 1 _))
  have odd := orientation.property.1
  change ∀ e, if x e%2=0 then z e=0 else z e=1 ∨ z e= -1 at odd
  rw [same] at odd
  have stated := rounded_optimal shortScore (shortScore_metric hn hm line) ps c top z odd
    orientation.property.2 peel.val (by simpa only [j,same] using loads) (by simpa only [j,same] using gain)
  let table := (∑ e : E G, vals[e].ops)
  let owner := (OptimizedPricing.SparseNewton.Prepared.ownerTable G).ops
  let ops := table + orientation.ops + peel.searchOps + GridPeelWork.traceOps peel.val + owner +
    12*(G.nE+1) + peel.val.length*(10*G.nV+4*G.nE+16)
  have physical : j=lineRoundedArcs ps c top := congrArg₂ roundArc same
    (sign_transport x _ same valid.1 (numerator_valid shortScore ps c top.1).1)
  refine ⟨⟨⟨peel.val,stated⟩,ops⟩,peel.property.2.2.1,?_,peel_transport j _ physical jf.1⟩
  have tableCost : table≤G.nE*(ps.length*(5*G.nE+11)+1) := by
    simpa only [table,vals,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => numerator_ops e ps)
  have o := orientation.bound
  have reach := ReverseSupport.decompose_search_cost G j jf.1
  change peel.searchOps≤_ at reach
  have finish := (GridPeelWork.traceOps_bound peel.val).trans (Nat.mul_le_mul_right _ peel.property.2.2.1)
  have ow := (OptimizedPricing.SparseNewton.Prepared.owner_table_ops G).trans (Nat.mul_le_mul_left G.nV line)
  change owner≤_ at ow
  have proj := Nat.mul_le_mul_right (10*G.nV+4*G.nE+16) peel.property.2.2.1
  dsimp only [ops,lineBudget]
  nlinarith only [tableCost,o,reach,finish,ow,proj,Nat.zero_le (G.nE^2*G.nV),Nat.zero_le (G.nE*G.nV^2),
    Nat.zero_le (G.nV^3),Nat.zero_le (G.nE^3),Nat.zero_le (G.nE^2),Nat.zero_le (G.nV^2),Nat.zero_le (G.nE*G.nV)]

/-- Integral paths and the arithmetic work of the same physical conversion. -/
def roundCountsWithWork (hn : 0<n) (hm : 0<m) (line : n+m≤3) (ps : Counts G) (c : E G→ℕ)
    (top : Optimal G c (interpret 2 ps)) : Work (Integral G c) := (measured hn hm line ps c top).val

theorem roundCountsWithWork_length (hn : 0<n) (hm : 0<m) (line : n+m≤3) (ps : Counts G) (c : E G→ℕ)
    (top : Optimal G c (interpret 2 ps)) : (roundCountsWithWork hn hm line ps c top).value.val.length≤G.nE :=
  (measured hn hm line ps c top).property.1

theorem roundCountsWithWork_physical (hn : 0<n) (hm : 0<m) (line : n+m≤3) (ps : Counts G) (c : E G→ℕ)
    (top : Optimal G c (interpret 2 ps)) : ∃ h,(roundCountsWithWork hn hm line ps c top).value.val=
      (ReverseSupport.decompose G (lineRoundedArcs ps c top) h).val :=
  (measured hn hm line ps c top).property.2.2

/-- Bounds on the signed numerator, the chosen orientation, and every
residual reached after a prefix of the physical rows actually returned. -/
def LineRegisters (ps rows : Counts G) (c : E G→ℕ) (top : Optimal G c (interpret 2 ps)) : Prop :=
  let x := numerator shortScore ps
  let o := oddOrientationWithWork G x (numerator_valid shortScore ps c top.1).1
  let j := roundArc x o.val
  let steps := rows.map fun row => (row.1.steps.map Prod.fst,row.2)
  (∀ part,part.Sublist ps → ∀ e,(numerator shortScore part e).natAbs.size≤(c e).size+2) ∧
  (∀ e,(o.val e).natAbs≤1 ∧ (x e+o.val e).natAbs.size≤(c e).size+2 ∧
    (j e).natAbs≤c e ∧ (j e).natAbs.size≤(c e).size) ∧
  (∀ (r : Route G) (walk : List (E G × V G)),walk.Sublist r.steps → ∀ e, |LineFlow.signs G e walk|≤1) ∧
  ∀ used,used <+: steps →
    let residual := used.foldl (fun d item => (ReverseSupport.finder G).subtract d item.1 item.2)
      (fun e => (j e).natAbs)
    (∀ e,residual e≤c e ∧ (residual e).size≤(c e).size) ∧
    ∀ (es : List (E G)) (ne : es≠[]) (e : E G),e∈es → (LineFlow.minimum residual es ne).val.size≤(c e).size

theorem roundCountsWithWork_registers (hn : 0<n) (hm : 0<m) (line : n+m≤3) (ps : Counts G) (c : E G→ℕ)
    (top : Optimal G c (interpret 2 ps)) : LineRegisters ps (roundCountsWithWork hn hm line ps c top).value.val c top := by
  refine ⟨numerator_part_bits shortScore ps c top.1,rounding_registers shortScore ps c top,signs_part,?_⟩
  intro used _
  exact peeling_registers (ReverseSupport.finder G) _ c
    (fun e => (rounding_registers shortScore ps c top e).2.2.1) used

theorem roundCountsWithWork_bound (hn : 0<n) (hm : 0<m) (line : n+m≤3) (ps : Counts G) (c : E G→ℕ)
    (top : Optimal G c (interpret 2 ps)) (count : ps.length≤5*G.nE^2) :
    (roundCountsWithWork hn hm line ps c top).ops≤180*(1+G.nV+G.nE)^4 := by
  apply (measured hn hm line ps c top).property.2.1.trans
  let s := 1+G.nV+G.nE
  have e : G.nE≤s := by dsimp [s];omega
  have square := Nat.pow_le_pow_left e 2
  have rows : ps.length≤5*s^2 := count.trans (Nat.mul_le_mul_left _ square)
  have factor : 5*G.nE+11≤16*s := by dsimp [s];omega
  have num := Nat.mul_le_mul e (Nat.add_le_add_right (Nat.mul_le_mul rows factor) 1)
  change G.nE*(ps.length*(5*G.nE+11)+1)+96*s^3≤180*s^4
  have pos : 0<s := by dsimp [s];omega
  have p3 := Nat.pow_le_pow_right pos (by decide : 3≤4)
  have p1 : s≤s^4 := by simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1≤4)
  nlinarith only [num,p3,p1]

end Multiflow.DoubleClique.LineFlow
