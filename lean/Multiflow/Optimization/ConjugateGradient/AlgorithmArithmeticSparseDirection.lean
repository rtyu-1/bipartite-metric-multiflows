import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticSparseNewton

/-! A complete exact Newton direction at a fixed strictly feasible point.
Rows use the convention aᵢ x ≥ bᵢ, so the negative barrier gradient with
objective q is −q + Σᵢ aᵢ/sᵢ. The slacks are shared by the gradient and CG. -/
namespace Multiflow.AlgorithmArithmeticSparse.Newton
open AlgorithmArithmeticCG (coordinates)

private def negateAt (q : Vec d) (xs : List (Fin d)) (acc : Vec d) : Work (Vec d) :=
  match xs with
  | [] => ⟨acc,0⟩
  | i::is => (minus 0 q[i.val]).bind fun val => negateAt q is (acc.set i.val val)

private theorem negateAt_spec (q : Vec d) (xs : List (Fin d)) (acc : Vec d) :
    (∀ i : Fin d,(negateAt q xs acc).value[i.val]=if i∈xs then -q[i.val] else acc[i.val]) ∧
    (negateAt q xs acc).ops=xs.length := by
  induction xs generalizing acc with
  | nil => simp [negateAt]
  | cons j js ih =>
    let next := acc.set j.val (0-q[j.val])
    obtain ⟨vals,count⟩ := ih next
    refine ⟨?_,by change 1+(negateAt q js next).ops=_;rw [count,List.length_cons]; omega⟩
    intro i
    change (negateAt q js next).value[i.val]=_
    rw [vals]
    by_cases old : i∈js
    · simp [old]
    · by_cases eq : i=j
      · subst i;simp [next,old]
      · have ne : j.val ≠ i.val := fun h=>eq (Fin.ext h.symm)
        simp [next,old,eq,ne]

private def gradientSum (rows : List (WeightedRow d)) (y : Vec d) : Work (Vec d) :=
  match rows with
  | [] => ⟨y,0⟩
  | r::rs =>
    (quotient 1 r.slack).bind fun w =>
    (scatter w r.terms y).bind fun next => gradientSum rs next

private theorem gradientSum_spec (rows : List (WeightedRow d)) (y : Vec d) :
    (∀ i : Fin d,(gradientSum rows y).value[i.val] =
      y[i.val]+(rows.map (fun r=>coefficient r.terms i/r.slack)).sum) ∧
    (gradientSum rows y).ops=entries rows+rows.length := by
  induction rows generalizing y with
  | nil => simp [gradientSum,entries]
  | cons r rs ih =>
    have s := scatter_spec (1/r.slack) r.terms y
    have h := ih (scatter (1/r.slack) r.terms y).value
    constructor
    · intro i
      change (gradientSum rs (scatter (1/r.slack) r.terms y).value).value[i.val]=_
      rw [h.1,s.1]
      simp only [List.map_cons,List.sum_cons,div_eq_mul_inv,one_mul,add_assoc]
    · simp only [gradientSum,Work.bind,quotient,s.2,h.2,entries,List.map_cons,List.sum_cons,List.length_cons]
      omega

def rhs (rows : List (WeightedRow d)) (q : Vec d) : Work (Vec d) :=
  (negateAt q (List.finRange d) (Vector.replicate d 0)).bind (gradientSum rows)

theorem rhs_value (rows : List (WeightedRow d)) (q : Vec d) (i : Fin d) :
    (rhs rows q).value[i.val] = -q[i.val]+(rows.map (fun r=>coefficient r.terms i/r.slack)).sum := by
  let n := negateAt q (List.finRange d) (Vector.replicate d 0)
  change (gradientSum rows n.value).value[i.val]=_
  rw [(gradientSum_spec rows _).1]
  simp [n,(negateAt_spec ..).1]

theorem rhs_ops (rows : List (WeightedRow d)) (q : Vec d) :
    (rhs rows q).ops=d+entries rows+rows.length := by
  simp [rhs,Work.bind,(gradientSum_spec ..).2,(negateAt_spec ..).2,Nat.add_assoc]

def direction (G : Instance) (x q : Vec (dimension G)) : Work (Vec (dimension G)) :=
  (prepare x (constraints G)).bind fun rows =>
    (rhs rows q).bind fun b =>
      let out := AlgorithmArithmeticCG.solve (realize rows) b
      ⟨out.value,out.ops⟩

/-- In every physical coordinate the returned vector solves H(x)y=−g(x). -/
theorem direction_correct (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    (q : Vec (dimension G)) (i : Fin (dimension G)) :
    (operator (pricingRows G x) (coordinates (direction G x q).value)) i =
      -q[i.val]+((pricingRows G x).map (fun r=>coefficient r.terms i/r.slack)).sum := by
  let rs := pricingRows G x
  have exactDir := AlgorithmArithmeticCG.solve_exact (realize rs) _ (realizes _) (spd G inter) (rhs rs q).value
  have h := congrFun exactDir i
  simp only [direction,Work.bind,(prepare_spec x _).1]
  exact h.trans (rhs_value rs q i)

theorem direction_ops (G : Instance) (x q : Vec (dimension G)) :
    (direction G x q).ops ≤ 2*(45+124*G.nE+60*G.nV)+3*dimension G +
      dimension G*(90+248*G.nE+120*G.nV+10*dimension G+3) := by
  let rows := pricingRows G x
  have grad := rhs_ops rows q
  have es : entries rows=30+90*G.nE+2*dimension G := by
    simpa only [rows,pricingRows,entries,List.map_map,Function.comp_def,weighted] using entries_count G
  have len : rows.length=15+30*G.nE+2*dimension G := by simp [rows,pricingRows]
  rw [es,len] at grad
  have cost (v : Vec (dimension G)) : (realize rows v).ops≤90+248*G.nE+120*G.nV := (pricing_ops G x v).le
  have bound := AlgorithmArithmeticCG.solve_within _ cost (rhs rows q).value
  simp only [direction,Work.bind,prepare_pricing_ops,(prepare_spec x _).1]
  change _ + ((rhs rows q).ops + (AlgorithmArithmeticCG.solve _ _).ops) ≤ _
  rw [grad]
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left bound _) _)
  unfold dimension
  omega

theorem direction_quadratic (G : Instance) (x q : Vec (dimension G)) :
    (direction G x q).ops ≤ 6400*(1+G.nV+G.nE)^2 := by
  apply (direction_ops G x q).trans
  unfold dimension
  nlinarith [Nat.zero_le G.nV,Nat.zero_le G.nE,Nat.zero_le (G.nV*G.nE),
    Nat.zero_le (G.nV^2),Nat.zero_le (G.nE^2)]

end Multiflow.AlgorithmArithmeticSparse.Newton
