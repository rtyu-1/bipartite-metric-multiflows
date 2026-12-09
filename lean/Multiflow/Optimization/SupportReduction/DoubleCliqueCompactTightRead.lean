import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightSystem
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseLaneStock
import Multiflow.Optimization.SupportReduction.DoubleCliqueBasisAnswer

/-! Read integer numerators of a feasible compact tight system as a
checked path packing on the original network. -/
namespace Multiflow.DoubleClique.CompactTightRead
open Finset CompactTightSystem Island Island.EdgePriceQuery GeneratorAssembly
open private incidence ordinary from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightSystem
variable {n m : ℕ} {G : Network n m}

def rhs (G : Network n m) (c : E G → ℕ) (i : Fin (rowCount G)) : ℕ :=
  ((rowNumber G).symm i).elim c (fun _ => 0)

theorem rhs_cast (G : Network n m) (c : E G → ℕ) (i : Fin (rowCount G)) :
    (rhs G c i : ℚ) = target G c i := by
  unfold rhs target
  cases (rowNumber G).symm i <;> rfl

def Scaled (hn : 0<n) (f : Pinned G) (c : E G → ℕ) (D : ℕ)
    (x : Fin (colCount G) → ℕ) : Prop :=
  (matrix hn f).mulVec (fun j => (x j : ℤ)) = fun i => (D:ℤ)*rhs G c i

private def units (x : Fin (colCount G) → ℕ) (j : Col G) : ℤ := x (colNumber G j)

private def arcUnits (hn : 0<n) (f : Pinned G) (x : Fin (colCount G) → ℕ)
    (k : Axis n m) (a : Arc G) : ℤ :=
  if allowed hn f k a then units x (.inr (k,a)) else 0

private def slack (f : Pinned G) (x : Fin (colCount G) → ℕ) (e : E G) : ℤ :=
  if edgeLength f e=0 then units x (.inl e) else 0

def net (hn : 0<n) (f : Pinned G) (x : Fin (colCount G) → ℕ)
    (k : Axis n m) (e : E G) : ℤ :=
  arcUnits hn f x k (.inl e) - arcUnits hn f x k (.inr e)

private theorem expanded (t : Col G → ℤ) : (∑ j,t j) = (∑e,t (.inl e)) +
    ∑k,∑e,(t (.inr (k,.inl e))+t (.inr (k,.inr e))) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_sum_type,Finset.sum_add_distrib]

private theorem row_eq {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) (i : Row G) :
    (∑ j,entry hn f i j * units x j) = (D:ℤ)*(i.elim c (fun _ => 0):ℕ) := by
  have eq := congrFun h ((rowNumber G) i)
  rw [Matrix.mulVec, dotProduct, ←(colNumber G).sum_comp] at eq
  simpa only [matrix,rhs,units,Equiv.symm_apply_apply] using eq

theorem capacity_coeff (hn : 0<n) (f : Pinned G) (x : Fin (colCount G) → ℕ) (i : Axis n m)
    (a : Arc G) : matrix hn f (rowNumber G (.inl (edge a))) (colNumber G (.inr (i,a))) *
      (x (colNumber G (.inr (i,a))):ℤ) = arcUnits hn f x i a := by
  cases ok : allowed hn f i a <;> simp [matrix,entry,arcUnits,units,ok]

private theorem capacity {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) (e : E G) :
    slack f x e + ∑k,(arcUnits hn f x k (.inl e)+arcUnits hn f x k (.inr e)) = (D:ℤ)*c e := by
  have eq := row_eq h (.inl e)
  rw [expanded] at eq
  have s (j : E G) : entry hn f (.inl e) (.inl j) * units x (.inl j) =
      if e=j then slack f x j else 0 := by
    by_cases a : e=j <;> by_cases b : edgeLength f j=0 <;> simp [entry,slack,a,b]
  have a (k : Axis n m) (v : Arc G) : entry hn f (.inl e) (.inr (k,v))*units x (.inr (k,v)) =
      if e=edge v then arcUnits hn f x k v else 0 := by
    by_cases hit : e=edge v <;> cases ok : allowed hn f k v <;> simp [entry,arcUnits,hit,ok]
  simpa only [s,a,edge,Sum.elim_inl,Sum.elim_inr,id_eq,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] using eq

private def sign (e : E G) (v : V G) : ℤ :=
  (if (G.edge e).2=v then 1 else 0) - (if (G.edge e).1=v then 1 else 0)

private theorem balance {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) (k : Axis n m) (v : V G)
    (hv : ∀t,v ≠ G.terminal t) : ∑e,sign e v * net hn f x k e = 0 := by
  have eq := row_eq h (.inr (k,v))
  rw [expanded] at eq
  have ov : ordinary v = true := decide_eq_true (fun t => (hv t).symm)
  have a (i : Axis n m) (w : Arc G) :
      entry hn f (.inr (k,v)) (.inr (i,w))*units x (.inr (i,w)) =
        if k=i then incidence w v * arcUnits hn f x i w else 0 := by
    by_cases hit : k=i <;> cases ok : allowed hn f i w <;> simp [entry,arcUnits,hit,ok,ov]
  have pair (i : Axis n m) (e : E G) :
      entry hn f (.inr (k,v)) (.inr (i,.inl e))*units x (.inr (i,.inl e)) +
      entry hn f (.inr (k,v)) (.inr (i,.inr e))*units x (.inr (i,.inr e)) =
        if k=i then sign e v * net hn f x i e else 0 := by
    rw [a,a]
    by_cases hit : k=i
    · simp [hit,sign,net,incidence,tail,head]; ring
    · simp [hit]
  simp only [pair] at eq
  simpa only [entry,zero_mul,sum_const_zero,zero_add,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Sum.elim_inr,
    Nat.cast_zero,mul_zero] using eq

theorem conserved {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) (k : Axis n m) :
    LineFlow.Conserved G (fun e => (net hn f x k e:ℝ)) := by
  intro v hv
  change (∑e, ((if (G.edge e).2=v then (1:ℝ) else 0)-(if (G.edge e).1=v then 1 else 0)) * _) = 0
  have eq := congrArg (fun z : ℤ => (z:ℝ)) (balance h k v hv)
  simpa [sign,Int.cast_sum,Int.cast_ite] using eq

theorem load {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) (e : E G) :
    (∑k,|net hn f x k e|) ≤ (D:ℤ)*c e := by
  have nn (k : Axis n m) (a : Arc G) : 0≤arcUnits hn f x k a := by
    unfold arcUnits units
    split <;> positivity
  have ss : 0≤slack f x e := by unfold slack units; split <;> positivity
  rw [←capacity h e]
  apply (Finset.sum_le_sum (g := fun k => arcUnits hn f x k (.inl e)+arcUnits hn f x k (.inr e)) _).trans
  · omega
  · intro k _
    apply abs_le.mpr
    dsimp only [net]
    constructor <;> linarith [nn k (.inl e),nn k (.inr e)]

private def delta (hn : 0<n) (f : Pinned G) (k : Axis n m) (e : E G) : ℤ :=
  potential hn k (f.val (G.edge e).2)-potential hn k (f.val (G.edge e).1)

private theorem tight_edge (hn : 0<n) (f : Pinned G) (x : Fin (colCount G) → ℕ)
    (k : Axis n m) (e : E G) :
    delta hn f k e * net hn f x k e = (edgeLength f e:ℤ) *
      (arcUnits hn f x k (.inl e)+arcUnits hn f x k (.inr e)) := by
  have fw : delta hn f k e * arcUnits hn f x k (.inl e) =
      (edgeLength f e:ℤ)*arcUnits hn f x k (.inl e) := by
    cases ok : allowed hn f k (.inl e) with
    | false => simp [arcUnits,ok]
    | true =>
      have diff : delta hn f k e = edgeLength f e := of_decide_eq_true ok
      rw [diff]
  have rv : -delta hn f k e * arcUnits hn f x k (.inr e) =
      (edgeLength f e:ℤ)*arcUnits hn f x k (.inr e) := by
    cases ok : allowed hn f k (.inr e) with
    | false => simp [arcUnits,ok]
    | true =>
      have diff : potential hn k (f.val (G.edge e).1) - potential hn k (f.val (G.edge e).2) =
          edgeLength f e := of_decide_eq_true ok
      rw [show -delta hn f k e = edgeLength f e by unfold delta; omega]
  unfold net
  rw [mul_sub,mul_add,←fw,←rv,neg_mul]
  ring

private theorem cost_units {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) :
    (∑k,∑e,delta hn f k e * net hn f x k e) = (D:ℤ)*bill c f := by
  rw [Finset.sum_comm]
  simp only [tight_edge,bill,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hz : (edgeLength f e:ℤ)*slack f x e = 0 := by
    by_cases zero : edgeLength f e=0 <;> simp [slack,zero]
  have eq := congrArg (fun z : ℤ => (edgeLength f e:ℤ)*z) (capacity h e)
  dsimp only at eq
  rw [mul_add,hz,zero_add] at eq
  rw [←Finset.mul_sum,eq]
  ring

private noncomputable def score (hn : 0<n) (f : Pinned G) (k : Axis n m) (v : V G) : ℝ :=
  (potential hn k (f.val v):ℝ)/2

private theorem terminal_lip (hn : 0<n) (f : Pinned G) (k : Axis n m) (s t : Terminal n m) :
    score hn f k (G.terminal t) - score hn f k (G.terminal s) ≤ (dist s t:ℝ) := by
  have le : (LaneClass.score k t:ℝ) - (LaneClass.score k s:ℝ) ≤ (dist s t:ℝ) := by
    exact_mod_cast LaneClass.score_lipschitz k s t
  simpa [score,f.property,potential_pin] using le

private theorem work_eq {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) (pos : 0<D) :
    (∑k,∑e,LineFlow.gradient G (score hn f k) e * (net hn f x k e:ℝ)) / D =
    dualCost G c (lengthOf (G := G) f.val) := by
  have linear (k : Axis n m) (e : E G) : LineFlow.gradient G (score hn f k) e *
      (net hn f x k e:ℝ) = ((delta hn f k e * net hn f x k e:ℤ):ℝ)/2 := by
    simp [LineFlow.gradient,score,delta]
    ring
  have en := congrArg (fun z : ℤ => (z:ℝ)) (cost_units h)
  push_cast at en
  rw [bill_cast] at en
  change _ = pinnedCost c f
  simp only [linear,←Finset.sum_div,Int.cast_mul]
  rw [en]
  field_simp [show (D:ℝ)≠0 by exact_mod_cast pos.ne']; ring

/-- Store each signed class edge once before walking the path decompositions. -/
def table (hn : 0<n) (f : Pinned G) (x : Fin (colCount G) → ℕ) :
    Vector (Vector ℤ G.nE) (LaneClass.count n m) :=
  Vector.ofFn fun k => Vector.ofFn (net hn f x k)

/-- Pack on the original graph and count the decomposition searches. -/
def recover {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) :
    SparseLaneStock.Assembly G (net hn f x) := by
  let t := table hn f x
  let j := fun (k : Axis n m) (e : E G) => t[k.val][e.val]
  have eq : j = net hn f x := by
    funext k e
    simp [j,t,table]
  let out := SparseLaneStock.assemble G j (eq ▸ conserved h)
  exact eq ▸ out

theorem assembly_spec {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) (pos : 0<D) :
    ∀ a : SparseLaneStock.Assembly G (net hn f x), Feasible G c (interpret D a.rows) ∧
      value (interpret D a.rows) = dualCost G c (lengthOf (G := G) f.val) := by
  intro a
  obtain ⟨feas,_,low⟩ := SparseLaneStock.stock_spec a D pos c (load h)
    (score hn f) (terminal_lip hn f)
  rw [work_eq h pos] at low
  exact ⟨feas,(weakDuality (pinned_admissible f.val f.property) feas).antisymm low⟩

theorem recovered {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) (pos : 0<D) :
    Feasible G c (interpret D (recover h).rows) ∧
    value (interpret D (recover h).rows) = dualCost G c (lengthOf (G := G) f.val) :=
  assembly_spec h pos (recover h)

def answer {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) : Answer G :=
  BasisAnswer.ofCounts c f D (recover h).rows

theorem answer_check {hn : 0<n} {f : Pinned G} {c : E G → ℕ} {D : ℕ}
    {x : Fin (colCount G) → ℕ} (h : Scaled hn f c D x) (pos : 0<D) :
    (answer h).check c = true :=
  BasisAnswer.ofCounts_check c f D (recover h).rows pos (recovered h pos).1 (recovered h pos).2

end Multiflow.DoubleClique.CompactTightRead
