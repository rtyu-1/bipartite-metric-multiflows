import Multiflow.Complexity.Arithmetic.DoubleCliqueSelectorPriceVisits
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameVisits

/-! Integers in the connected leaf's two midpoint comparisons and in its
returned physical path counts. Bounds apply to every recursive frame reached
from an original generator and to the active-terminal projection it uses. -/
namespace Multiflow.DoubleClique.Island.RoundedLeafIntegers
open OptimizedPricing RecursivePriceScope GeneratorRootBits RecursiveInputRegisters GeneratorAssembly
open private InputPolynomial.generator_shape from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private RecursiveInputRegisters.history_frame from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

private theorem degree_le (unit : ∀e,c e≤1) (v : Fin G.nV) : degree G c v≤2*G.nE := by
  unfold degree
  have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun e =>
    (if (G.edge e).1=v then c e else 0)+(if (G.edge e).2=v then c e else 0)) (g:=fun _ => 2)
    (fun e _ => by have := unit e;dsimp only;split_ifs <;> omega)
  simpa [Nat.mul_comm] using h

structure LeafValues (G : Network n m) (c : Fin G.nE→ℕ) (base bound : ℕ) : Prop where
  vertex : ∀v, degree G c v ≤ bound
  midpoint : ∀a b, base+2*(MidpointQuery.red G c a+MidpointQuery.blue G c b)≤bound
  partialArms : ∀ (R : Finset (Fin n)) (B : Finset (Fin m)),
    3*((∑i∈R,MidpointQuery.red G c i)+∑j∈B,MidpointQuery.blue G c j)≤bound
  bank : ∀ (d : Fin G.nE→ℕ), (∀e,d e≤c e) →
    (BridgeBankLedger.measure G d).value.1+2≤bound ∧
      ∀ (f : Pinned G) (E : Finset (Fin G.nE)), 2+(∑e∈E,d e*EdgePriceQuery.edgeLength f e)≤bound
  weight : ∀ (rows : Counts G), Feasible G c (interpret 2 rows) →
    ∀ r∈rows, r.2.size≤3 ∧ ((r.2:ℚ)/2).num.natAbs.size≤3 ∧ ((r.2:ℚ)/2).den.size≤3
  totals : ∀ (rows part : Counts G), Feasible G c (interpret 2 rows) → part.Sublist rows →
    (∀e,(RawPaths.loadUnits part e).size≤3) ∧ (RawPaths.rewardUnits part).size≤bound

private theorem local_values (hn : 0<n) (hm : 0<m) (base : ℕ) (unit : ∀e,c e≤1)
    (attained : ∀F,Optimal G c F → (base:ℝ)=2*value F) {s : ℕ} (room : physical G≤s) :
    LeafValues G c base (16*s^2) := by
  have terms := SparseNewton.QueryBudget.terminal_count G
  have e : G.nE≤s := by unfold physical at room;omega
  have vs : G.nV≤s := by unfold physical at room;omega
  have pos : 0<s := by unfold physical at room;omega
  have lin : s≤s^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right s pos
  have product : (n+m)*G.nE≤s^2 := by simpa [pow_two] using Nat.mul_le_mul (terms.trans vs) e
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => degree_le unit (G.terminal t))
  have cap : (∑ t,degree G c (G.terminal t))≤(n+m)*(2*G.nE) := by simpa [Terminal] using all
  obtain ⟨F,opt,_⟩ := (BoundedQuery.physical_optimum hn hm c).1
  have b : base≤2*(∑ t,degree G c (G.terminal t)) := by
    exact_mod_cast (show (base:ℝ)≤2*(∑t, (degree G c (G.terminal t):ℝ)) from
      (attained F opt).trans_le (mul_le_mul_of_nonneg_left (value_le_ceiling opt.1) (by norm_num)))
  have small (i) : (c i).size≤1 := (Nat.size_le_size (unit i)).trans (Nat.size_le.mpr (by decide))
  have enc : PathBitSize.capacityBits c≤2*G.nE := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Nat.add_le_add_left (small i) 1)
    simpa [PathBitSize.capacityBits,Nat.mul_comm] using h
  refine ⟨fun v => (degree_le unit v).trans (by omega),?_,?_,?_,?_,?_⟩
  · intro a d
    have r := degree_le unit (G.terminal (.inl a))
    have u := degree_le unit (G.terminal (.inr d))
    unfold MidpointQuery.red MidpointQuery.blue
    nlinarith only [r,u,b,cap,product,e,lin]
  · intro R B
    have reds := Finset.sum_le_sum (s:=R) (fun a _ => degree_le unit (G.terminal (.inl a)))
    have blues := Finset.sum_le_sum (s:=B) (fun a _ => degree_le unit (G.terminal (.inr a)))
    have rn : R.card≤n := by simpa using R.card_le_univ
    have bn : B.card≤m := by simpa using B.card_le_univ
    have red := Nat.mul_le_mul_right (2*G.nE) rn
    have blue := Nat.mul_le_mul_right (2*G.nE) bn
    simp only [Finset.sum_const,nsmul_eq_mul] at reds blues
    unfold MidpointQuery.red MidpointQuery.blue
    nlinarith only [reds,blues,red,blue,product]
  · intro d cap
    have any (f : Pinned G) (E : Finset (Fin G.nE)) : 2+(∑e∈E,d e*EdgePriceQuery.edgeLength f e)≤16*s^2 := by
      have h := Finset.sum_le_sum (s:=E) (fun i _ => Nat.mul_le_mul ((cap i).trans (unit i)) (EdgePriceQuery.edgeLength_le_four f i))
      simp only [Finset.sum_const,Nat.one_mul,nsmul_eq_mul] at h
      change (∑i∈E,d i*EdgePriceQuery.edgeLength f i)≤E.card*4 at h
      have count : E.card≤G.nE := by simpa using E.card_le_univ
      omega
    refine ⟨?_,any⟩
    rw [BridgeBankLedger.center_eq]
    unfold BridgeConstantPair.centerBill EdgePriceQuery.bill
    rw [Nat.add_comm]
    exact any _ Finset.univ
  · intro rows fit r h
    obtain ⟨i,_,a,u,d⟩ := PathBitSize.row_bits (by decide : 0<2) (by decide) fit h
    have := small i
    exact ⟨a.trans (by omega),u.trans (by omega),d⟩
  · intro rows part fit sub
    refine ⟨fun i => (PathBitSize.partial_load_bits (by decide : 0<2) (by decide) fit sub i).1.trans (by have := small i;omega),?_⟩
    have h := (PathBitSize.partial_reward_bits (by decide : 0<2) (by decide) fit sub).1
    omega

/-- The physical and actively projected readers share this explicit original-input
bound, including all partial degree sums and feasible output subtotals. -/
theorem original (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (root : RootCall) (visited : root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory root frame) {J : Network frame.red frame.blue}
    {d : Fin J.nE→ℕ} {base : ℕ} (data : LiveCore.FrozenInput J d base)
    (lower : BridgeMassOrder.score J d≤BridgeMassOrder.score frame.graph frame.capacity) :
    let s := 40000000*(InputPolynomial.input G c)^3
    LeafValues J d base (16*s^2) ∧ (data.cut=[] → LeafValues (ActiveTerminals.prepare J 3 3).value.graph d base (16*s^2)) := by
  let s := 40000000*(InputPolynomial.input G c)^3
  have bound : RootBound G root := by
    rcases visited with gen|⟨even,h⟩
    · exact (original_generator_roots hn hm G c).2.1 root gen
    · exact (finish_calls_bound hn hm G c even _).2 root h
  have dim := connected_room (RecursiveInputRegisters.history_frame bound.frame history) frame.normal.1 data lower
  have size := InputPolynomial.generator_shape G c
  have physicalSize : physical J≤s := by dsimp [s]; omega
  have active := active_room (G:=J) 3 3
  have enough : physical (ActiveTerminals.prepare J 3 3).value.graph≤s := by
    unfold physical at dim
    dsimp [s]; omega
  have red := frame.largeRed
  have blue := frame.largeBlue
  refine ⟨local_values (by omega) (by omega) base data.normal.1 data.attained physicalSize,?_⟩
  intro empty
  let T := (ActiveTerminals.prepare J 3 3).value
  have lo : 3≤T.red ∧ 3≤T.blue := by
    simpa only [Nat.min_eq_left red,Nat.min_eq_left blue] using ActiveTerminals.part_bounds J 3 3
  let reduced := T.emptyInput (by omega : 0<frame.red) (by omega : 0<frame.blue) (by omega) (by omega) data empty
  exact local_values (by omega) (by omega) base reduced.normal.1 reduced.attained enough

open RoundedMixed.FrameVisits

/-- Quantify directly over every component dispatched in a reached frame's
actual warm survey, on both the Eulerian and doubled original inputs. -/
theorem reached_components (centers : MixedSharp.Classification) (hn : 0<n) (hm : 0<m)
    (G : Network n m) (c : Fin G.nE→ℕ) (root : RootCall)
    (visited : root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
        root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {N fuel f : ℕ} (start : Invocation root N fuel) (p : Invocation root N (f+1))
    (_reached : Reached (@centers) start p) :
    let s := 40000000*(InputPolynomial.input G c)^3
    ∀ leaf∈components (@centers) p, LeafValues leaf.graph leaf.capacity leaf.price (16*s^2) ∧
      (leaf.cut=[] → LeafValues (ActiveTerminals.prepare leaf.graph 3 3).value.graph leaf.capacity leaf.price (16*s^2)) := by
  dsimp only
  intro leaf mem
  obtain ⟨x,rfl⟩ := component_exists (@centers) p leaf mem
  have bound := original hn hm G c root visited p.history x.data (x.price.trans (endpoint (@centers) p).cheaper)
  exact ⟨bound.1,fun h => bound.2 (x.cut.trans h)⟩

end Multiflow.DoubleClique.Island.RoundedLeafIntegers
