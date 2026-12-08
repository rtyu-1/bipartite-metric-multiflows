import Multiflow.Algorithm.UnitReduction.DoubleCliqueDirectPeel
import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweep

/-! Carry physical optimal stocks, the cached doubled value, every ordinary
degree, and the full frozen boundary across direct-terminal peeling. -/
namespace Multiflow.DoubleClique.Island.DirectPeel.Data
open GeneratorAssembly RawPaths OptimizedPricing
open private mem_direct from Multiflow.Existence.InternalEdges.DoubleCliqueDirectTerminalEdges
open private total from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} (a : Data G c k)

theorem le (j : Fin G.nE) : a.capacity j≤c j := by
  rw [a.residual]
  unfold NoSleeves.residual
  split <;> simp

theorem unit (old : ∀j,c j≤1) : ∀j,a.capacity j≤1 := fun j => (a.le j).trans (old j)

theorem noDirect : NoSleeves.NoDirect a.capacity := a.residual ▸ NoSleeves.residual_noDirect G c

theorem degrees (v : Fin G.nV) (ord : CutParity.Ordinary G v) : degree G a.capacity v=degree G c v := by
  rw [a.residual,NoSleeves.residual_degree G c ord]

theorem euler (old : InnerEuler G c) : InnerEuler G a.capacity := fun v ord => (a.degrees v ord).symm ▸ old v ord

theorem minimizers_eq : minimizers G a.capacity=minimizers G c := by
  rw [a.residual,NoSleeves.residual_minimizers]

theorem ordinary (j : Fin G.nE) (ord : IsOrdinaryEdge G j) : a.capacity j=c j := by
  have off : j∉NoSleeves.directEdges G := by
    intro mem
    obtain ⟨s,t,h⟩ := (mem_direct G j).mp mem
    exact ord.1 s (congrArg Prod.fst h)
  rw [a.residual]
  simp [NoSleeves.residual,off]

private theorem load_bound (hk : 0<k) (j : Fin G.nE) :
    load (interpret k a.rows) j ≤ (c j:ℝ)-(a.capacity j:ℝ) := by
  rw [load_interpret,div_le_iff₀ (Nat.cast_pos.mpr hk)]
  have h : ((loadUnits a.rows j:ℕ):ℝ) ≤ (k:ℝ)*((c j-a.capacity j:ℕ):ℝ) := by exact_mod_cast a.charge j
  simpa only [Nat.cast_sub (a.le j),mul_comm] using h

theorem gain_eq (hk : 0<k) : value (interpret k a.rows)=(a.gain:ℝ) := by
  rw [value_interpret,a.score,Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr hk.ne']

theorem optimal (hn : 0<n) (hm : 0<m) (hk : 0<k) {F : Stock G} (best : Optimal G a.capacity F) :
    Optimal G c (F++interpret k a.rows) := by
  let pin := BoundedQuery.labels (G:=G) hn hm a.capacity
  have cost := tight_at_minimizer a.capacity (pinned_minmax G hn hm) best (BoundedQuery.labels_minimize hn hm a.capacity)
  change value F=pinnedCost a.capacity pin at cost
  refine ⟨⟨fun z mem => (List.mem_append.mp mem).elim (best.1.1 z) (nonneg_interpret k a.rows z),fun j => ?_⟩,?_⟩
  · have direct := a.load_bound hk j
    have child := best.1.2 j
    have add : load (F++interpret k a.rows) j=load F j+load (interpret k a.rows) j := by simp [load]
    rw [add]; linarith
  · intro X fit
    have max := weakDuality (pinned_admissible _ pin.property) fit
    change value X≤pinnedCost c pin at max
    rw [a.offset pin,←cost,←a.gain_eq hk] at max
    simpa [value] using max

theorem cost (hn : 0<n) (hm : 0<m) (hk : 0<k) {base : ℕ}
    (original : ∀ J,Optimal G c J → (base:ℝ)=2*value J) :
    ∀ J,Optimal G a.capacity J → ((base-2*a.gain:ℕ):ℝ)=2*value J := by
  intro J best
  have sum := original _ (a.optimal hn hm hk best)
  have plus : value (J++interpret k a.rows)=value J+value (interpret k a.rows) := by simp [value]
  rw [plus,a.gain_eq hk] at sum
  have none := best.2 [] (show Feasible G a.capacity [] from ⟨by simp,fun _ => by simp [load]⟩)
  have nn : 0≤value J := by simpa [value] using none
  have bound : 2*a.gain≤base := by exact_mod_cast (by linarith : 2*(a.gain:ℝ)≤base)
  rw [Nat.cast_sub bound,Nat.cast_mul,Nat.cast_ofNat]
  linarith

/-- The residual uses the same graph, so restoration is a single append of
direct rows with the parent physical IDs. -/
def recover (hn : 0<n) (hm : 0<m) (hk : 0<k) (answer : ForkGridPhase.Answer G a.capacity k) :
    ForkGridPhase.Answer G c k :=
  ⟨answer.val++a.rows,by simpa [interpret] using a.optimal hn hm hk answer.property⟩

theorem frozen (hn : 0<n) (hm : 0<m) (hk : 0<k) {cut : List (Fin G.nE)}
    (before : PositiveSweep.Correct c (.frozen cut)) :
    PositiveSweep.Correct a.capacity (.frozen cut) := by
  have price (j : Fin G.nE) : cutLength a.capacity j=cutLength c j := by simp only [cutLength,a.minimizers_eq]
  have mem (j) : j∈cut ↔ IsOrdinaryEdge G j ∧ 0<a.capacity j ∧ 0<cutLength a.capacity j := by
    rw [before.1 j,price]
    exact and_congr_right fun ord => by rw [a.ordinary j ord]
  have half (J : Stock G) (best : Optimal G a.capacity J) : PositiveSweep.HalfOn J cut := by
    intro j hj
    have A := before.2.1 _ (a.optimal hn hm hk best) j hj
    let rows := interpret k a.rows
    let isBlue := fun p : Route G => terminalBlue p.src
    have bound := a.load_bound hk j
    rw [a.ordinary j ((mem j).mp hj).1,sub_self] at bound
    have both := tagColorLoad_add rows j isBlue
    have red := tagColorLoad_nonneg rows (nonneg_interpret k a.rows) j isBlue false
    have blue := tagColorLoad_nonneg rows (nonneg_interpret k a.rows) j isBlue true
    have zero (b : Bool) : tagColorLoad rows j isBlue b=0 := by
      change load rows j≤0 at bound
      cases b <;> linarith
    have append (b : Bool) : tagColorLoad (J++rows) j isBlue b=tagColorLoad J j isBlue b := by
      calc _ = tagColorLoad J j isBlue b + tagColorLoad rows j isBlue b := by simp [tagColorLoad,total]
           _ = _ := by rw [zero,add_zero]
    exact ⟨(append false).symm.trans A.1,(append true).symm.trans A.2⟩
  obtain ⟨_,_,F,best,_,slack⟩ := all_minimizers_price a.capacity (pinned_minmax G hn hm)
  exact ⟨mem,half,F,best,half F best,slack⟩

end Multiflow.DoubleClique.Island.DirectPeel.Data
