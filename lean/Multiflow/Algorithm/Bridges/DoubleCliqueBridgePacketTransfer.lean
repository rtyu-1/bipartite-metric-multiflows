import Multiflow.Algorithm.Bridges.DoubleCliqueBridgePacketRead

/-! A saturated pair of shore packets can be evaluated on any graph
carrying those physical paths and edge budgets. All geometric data used
to find the tag can stay on the original graph. -/
namespace Multiflow.DoubleClique.Island.BridgePacketTransfer
open CornerPackets Sewing BridgeSew BridgeRouting BridgePacketRead GeneratorAssembly
open private cross from Multiflow.Algorithm.Bridges.DoubleCliqueBridgePacketRead
open private toll from Multiflow.Center.Matchings.DoubleCliqueCenterRepairSwitch

variable {n m : ℕ} {G : Network n m}
abbrev Full (G : Network n m) (c : Fin G.nE→ℕ) :=
  {ps : Counts G // Feasible G c (interpret 2 ps) ∧ value (interpret 2 ps)=terminalCeiling G c}

def fullTable {c : Fin G.nE→ℕ} (p : Full G c) : Table G c :=
  ⟨p.val,p.property.1,fun _ h => (value_le_ceiling h).trans_eq p.property.2.symm⟩

private def ofPackets (c : Fin G.nE→ℕ) (P : List (Route G)) (cap : ∀ e,bill P e≤2*c e)
    (scoreBound : (2:ℝ)*terminalCeiling G c ≤ ((P.map score).sum : ℕ)) : Full G c := by
  let ps := P.map fun p => (p,1)
  have eq : interpret 2 ps=unitStock 2 P := by simp [interpret,ps,unitStock,List.map_map,Function.comp_def]
  have fit : Feasible G c (unitStock 2 P) := by
    constructor
    · intro x hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      norm_num
    · intro e
      apply (unitStock_load 2 P e).trans
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<(2:ℕ))]
      exact_mod_cast (cap e).trans_eq (Nat.mul_comm _ _)
  refine ⟨ps,eq.symm ▸ fit,?_⟩
  rw [eq]
  refine (value_le_ceiling fit).antisymm ?_
  rw [unitStock_value,le_div_iff₀ (by norm_num : (0:ℝ)<(2:ℕ)),mul_comm]
  exact scoreBound

/-- Closing a pair of distinct ends attains the full terminal ceiling on its own shore. -/
def close {c : Fin G.nE→ℕ} {v tag} (S : ShoreData G c v tag) (ne : S.root false≠S.root true) : Full G c := by
  have far : dist (S.root false) (S.root true)=2 := by
    have a := S.far false
    have b := S.far true
    generalize S.root false=x at ne a ⊢
    generalize S.root true=y at ne b ⊢
    cases tag <;> cases x <;> cases y <;> simp_all [dist]
  let w := (S.arm false).append (S.arm true).reverse
  let r := CornerWalkRead.packet w
  apply ofPackets c (S.plain++r.val)
  · intro e
    rw [show bill (S.plain++r.val) e=bill S.plain e+bill r.val e by simp [bill,List.count_append]]
    exact (Nat.add_le_add_left (r.property.1 e) _).trans
      (by simpa [w,Walk.price_append,Walk.price_reverse,Nat.add_assoc] using S.budget e)
  · have gain : (2:ℝ)≤((r.val.map score).sum : ℕ) := by exact_mod_cast far.symm.trans_le r.property.2
    simp only [List.map_append,List.sum_append,Nat.cast_add]
    linarith [S.reward]

/-- Concatenate independent saturated counts under their actual edge budgets. -/
def both {c a b : Fin G.nE→ℕ} (room : ∀ j,a j+b j≤c j)
    (ceiling : terminalCeiling G c≤terminalCeiling G a+terminalCeiling G b)
    (L : Full G a) (R : Full G b) : Full G c := by
  let F := interpret 2 L.val
  let J := interpret 2 R.val
  have fit : Feasible G c (F++J) := by
    constructor
    · intro x hx
      exact (List.mem_append.mp hx).elim (L.property.1.1 x) (R.property.1.1 x)
    · intro e
      have h := add_le_add (L.property.1.2 e) (R.property.1.2 e)
      have raw : load (F++J) e=load F e+load J e := by simp [load]
      rw [raw]
      exact h.trans (by exact_mod_cast room e)
  have val : value (F++J)=value F+value J := by simp [value]
  have both : interpret 2 (L.val++R.val)=F++J := by simp [interpret,F,J]
  refine ⟨L.val++R.val,both.symm ▸ fit,?_⟩
  rw [both]
  exact (value_le_ceiling fit).antisymm (ceiling.trans_eq (by rw [val]; exact (congrArg₂ (·+·) L.property.2 R.property.2).symm))

/-- Link two arbitrary tagged solutions across a real edge. The caller can
assign new edges to either shore when moving packets through a distant edit. -/
def link {c a b : Fin G.nE→ℕ} {v w : Fin G.nV} {l r : Terminal n m}
    (e : Fin G.nE) (edge : G.Joins e v w)
    (room : ∀ j,a j+b j+(if j=e then 1 else 0)≤c j)
    (ceiling : terminalCeiling G c≤terminalCeiling G a+terminalCeiling G b)
    (L : ShoreData G a v l) (R : ShoreData G b w r)
    (far : ∀ i,dist (L.root i) (R.root i)=2) : Full G c := by
  let x := cross e edge _ _ L.arm R.arm far
  apply ofPackets c ((L.plain++R.plain)++x.val)
  · intro j
    have hl := L.budget j
    have hr := R.budget j
    have hx := x.property.2 j
    change bill x.val j ≤ (L.arm false).price (fun i => if i=j then 1 else 0) +
      (L.arm true).price (fun i => if i=j then 1 else 0) +
      (R.arm false).price (fun i => if i=j then 1 else 0) +
      (R.arm true).price (fun i => if i=j then 1 else 0) + (if j=e then 2 else 0) at hx
    have hc := room j
    simp only [bill,List.flatMap_append,List.map_append,List.count_append] at *
    by_cases eq : j=e
    · subst j; simp only [if_true] at *; omega
    · simp only [if_neg eq] at hx hc; omega
  · have gain : (4:ℝ)≤((x.val.map score).sum : ℕ) := by exact_mod_cast x.property.1
    simp only [List.map_append,List.sum_append,Nat.cast_add]
    linarith [L.reward,R.reward]

end Multiflow.DoubleClique.Island.BridgePacketTransfer
