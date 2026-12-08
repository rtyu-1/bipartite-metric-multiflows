import Multiflow.Algorithm.PathRecovery.DoubleCliqueForkCountRead
import Multiflow.Center.TerminalArms.DoubleCliqueTwoArmSmooth
import Multiflow.Algorithm.UnitReduction.DoubleCliqueCleanupMass
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase

/-! Normalize an edited, unit, inner-Eulerian network of ordinary degree at
most four. Strip all positive loops, repeatedly replace a degree-two pair
by its indexed unit chord, then compact the remaining unit-four core.
Each replacement consumes one unit of total capacity. -/
namespace Multiflow.DoubleClique.Island.UnitCleanup
open EdgePriceQuery GeneratorAssembly PairRowsRead OptimizedPricing
open private base_eq attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private stepSum step_volume from Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedReadVolume
variable {n m k D : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

structure Rows (G : Network n m) (c : Fin G.nE→ℕ) (k : ℕ) where
  paths : Counts G
  optimal : Optimal G c (interpret k paths)
  positive : ∀ z∈paths,0<z.2

structure Restore (G : Network n m) (c : Fin G.nE→ℕ) (k B : ℕ) extends Rows G c k where
  ops : ℕ
  paid : ops≤B

/-- The normalized graph, an executable inverse on path counts, and charges
for all scans and saved path reads, including the terminal compaction. -/
structure Result (G : Network n m) (c : Fin G.nE→ℕ) (D : ℕ) where
  graph : Network n m
  capacity : Fin graph.nE→ℕ
  one : ∀ j,capacity j=1
  normal : UnitFour graph capacity
  loopless : PhysicalForks.Loopless graph capacity
  vertices : graph.nV≤G.nV
  edges : graph.nE≤∑ i,c i
  smaller : CleanupMass.Exceptional G c → graph.nE<∑ i,c i
  ordinary : ForkTagPotential.mass graph capacity≤ForkTagPotential.mass G c
  scalar : ∀ (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ), (∀ H, ExactValue H (W H)) → W graph capacity=W G c
  edits : ℕ
  count : edits≤∑ i,c i
  ops : ℕ
  paid : ops≤(edits+1)*(64*D^2)
  restore : ∀ k,0<k → Rows graph capacity k → Restore G c k ((edits+1)*(32*(k+1)*D^2))

private theorem compact_work {n m V E D : ℕ} (room : 1+n+m+V+E≤D) :
    V*(n+m)+2*E+V*(2+2*E)+2*E*(V+1)+(n+m)*(V+1) ≤ 12*D^2 := by
  have a : V≤D := by omega
  have b : E≤D := by omega
  have c : n+m≤D := by omega
  have d : V+1≤D := by omega
  have e : 2+2*E≤2*D := by omega
  have sq : D≤D*D := Nat.le_mul_of_pos_right _ (by omega)
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul a c)
    (Nat.mul_le_mul_left 2 (b.trans sq))) (Nat.mul_le_mul a e)) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 b) d))
    (Nat.mul_le_mul c d)
  exact h.trans (by nlinarith only [Nat.zero_le (D*D)])

private theorem scan_work {n m V E D : ℕ} (room : 1+n+m+V+E≤D) : E+V*(n+m+4*E+8)≤17*D^2 := by
  have v : V≤D := by omega
  have e : E≤D := by omega
  have sq := Nat.le_mul_of_pos_right D (show 0<D by omega)
  have n : n+m+4*E+8≤12*D := by omega
  exact (Nat.add_le_add (e.trans sq) (Nat.mul_le_mul v n)).trans (by nlinarith only [Nat.zero_le (D*D)])

private theorem read_work {n m V E k D : ℕ} (room : 1+n+m+V+E≤D) :
    V*(n+m)+(V+15)*(k*(E+1))≤32*(k+1)*D^2 := by
  have v : V≤D := by omega
  have m : n+m≤D := by omega
  have z : V+15≤16*D := by omega
  have e : E+1≤D := by omega
  exact (Nat.add_le_add (Nat.mul_le_mul v m) (Nat.mul_le_mul z (Nat.mul_le_mul_left k e))).trans
    (by nlinarith only [Nat.zero_le (k*D^2),Nat.zero_le (D^2)])

private def drive (hn : 0<n) (hm : 0<m) (D : ℕ) : (fuel : ℕ) →
    (G : Network n m) → (c : Fin G.nE→ℕ) → (∀ i,c i≤1) → InnerEuler G c →
    (∀ v,CutParity.Ordinary G v → degree G c v≤4) → (∑ i,c i)<fuel →
    1+n+m+G.nV+G.nE+(∑ i,c i)≤D → Result G c D
  | 0,_,_,_,_,_,size,_ => False.elim (by omega)
  | f+1,G,c,unit,eu,bound,fuel,room => by
    let d := TwoArmSmooth.strip G c
    have clip : ∀ i,d i≤c i := TwoArmSmooth.strip_le
    have mass := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => clip i)
    let u := fun i => (clip i).trans (unit i)
    let even := TwoArmSmooth.strip_even eu
    let free : PhysicalForks.Loopless G d := TwoArmSmooth.strip_loopless
    let four := fun v ord => (TwoArmSmooth.strip_degree_le (c:=c) v).trans (bound v ord)
    let t : Terminal n m := .inl ⟨0,hn⟩
    let scan := TwoArmSmooth.inspectWithWork t u free
    have basic : 1+n+m+G.nV+G.nE≤D := by omega
    have billed : G.nE+scan.2 ≤ 17*D^2 :=
      (Nat.add_le_add_left (TwoArmSmooth.inspect_ops t u free) _).trans (scan_work basic)
    match test : scan.1 with
    | none =>
      have miss : TwoArmSmooth.find t u free=none := (TwoArmSmooth.inspect_value t u free).symm.trans test
      have sizes (v : Fin G.nV) (ord : CutParity.Ordinary G v) : degree G d v=0 ∨ degree G d v=4 := by
        have a : degree G d v≤4 := four v ord
        obtain ⟨z,eq⟩ := even v ord
        change degree G d v=z+z at eq
        have no : degree G d v≠2 := TwoArmSmooth.find_stop t u free miss v ord
        omega
      let prep := LiveCore.prepare G d
      let T := prep.value
      let norm := T.normal u sizes
      have cnt : T.graph.nE=∑ j,d j := by
        have all := T.sum_live d (fun e h => h)
        change (∑ j,T.capacity j)=_ at all
        simpa only [norm.2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one] using all
      have vc : T.graph.nV≤G.nV := by simpa using Fintype.card_le_of_injective T.vertex T.vertex.injective
      refine ⟨T.graph,T.capacity,norm.2,norm.1,?_,vc,cnt.le.trans mass,?_,(CleanupMass.compact_mass T).le.trans CleanupMass.strip_mass,?_,0,Nat.zero_le _,G.nE+scan.2+prep.ops,?_,?_⟩
      · intro x j p eq
        exact free _ _ p ((T.endpoints j).symm.trans (congrArg (Prod.map T.vertex T.vertex) eq))
      · exact fun bad => cnt.le.trans_lt (CleanupMass.strip_strict_of_stop t unit miss bad)
      · intro W law
        have old := TwoArmSmooth.strip_scalar (G:=G) (c:=c) W law
        exact (T.scalar_eq W law).symm.trans old
      · have b₁ : prep.ops≤12*D^2 := (LiveCore.prepare_ops G d).trans (compact_work basic)
        omega
      · intro k hk a
        let saved := T.recover hn hm (k:=k) ⟨a.paths,a.optimal⟩
        have pos : ∀ z∈saved.val,0<z.2 := by
          intro z mem
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
          exact a.positive r hr
        have ok := TwoArmSmooth.strip_optimal hn hm saved.property
        have ones : Feasible T.graph (fun _ => 1) (interpret k a.paths) := by rw [←show T.capacity=(fun _ => 1) from funext norm.2]; exact a.optimal.1
        obtain ⟨len,steps⟩ := step_volume hk a.paths a.positive ones
        have ce : T.graph.nE≤D := cnt.le.trans (mass.trans (by omega))
        have d1 : D≤D^2 := by simpa [sq] using Nat.le_mul_of_pos_right D (show 0<D by omega)
        have pc := steps.trans (Nat.mul_le_mul_left k (ce.trans d1))
        exact ⟨⟨saved.val,ok,pos⟩,a.paths.length+stepSum a.paths,by nlinarith only [pc,len,Nat.zero_le (D^2),Nat.zero_le (k*D^2)]⟩
    | some ⟨v,P⟩ =>
      let H := PairRowsRead.graph P
      let z := PairRowsRead.cap P
      have drop : (∑ j : Fin H.nE,z j)+1=∑ j : Fin G.nE,d j := TwoArmSmooth.volume P
      have fall : (∑ j : Fin H.nE,z j)+1≤∑ j : Fin G.nE,c j := drop.le.trans mass
      have smaller : (∑ j : Fin H.nE,z j)<f := by omega
      have fits : 1+n+m+H.nV+H.nE+(∑ i : Fin H.nE,z i)≤D := by
        change 1+n+m+G.nV+(G.nE+1)+(∑ i : Fin H.nE,z i)≤D
        omega
      have bounds (x : Fin H.nV) (ord : CutParity.Ordinary H x) : degree H z x≤4 := by
        rw [show degree H z x=_ from PairRowsRead.degree_at P x]; split <;> first | decide | exact four x ord
      let tail := drive hn hm D f H z (TwoArmSmooth.unit P u) (PairRowsRead.innerEuler P even) bounds smaller fits
      refine ⟨tail.graph,tail.capacity,tail.one,tail.normal,tail.loopless,tail.vertices,tail.edges.trans ((Nat.le_succ _).trans fall),
        (fun _ => tail.edges.trans_lt fall),tail.ordinary.trans ((CleanupMass.pair_le P).trans CleanupMass.strip_mass),?_,
        tail.edits+1,(Nat.add_le_add_right tail.count 1).trans fall,G.nE+scan.2+tail.ops,?_,?_⟩
      · intro W law
        exact (tail.scalar W law).trans ((TwoArmSmooth.scalar P W law).trans (TwoArmSmooth.strip_scalar W law))
      · have sub := tail.paid
        exact (Nat.add_le_add (billed.trans (Nat.mul_le_mul_right _ (by decide : 17≤64))) sub).trans_eq
          ((Nat.add_comm _ _).trans (Nat.succ_mul (tail.edits+1) _).symm)
      · intro k hk a
        let before := tail.restore k hk a
        let physical := PairRowsRead.readWithWork P before.paths
        let good := TwoArmSmooth.recover P hn hm (k:=k) ⟨before.paths,before.optimal⟩
        have b := (PairRowsRead.read_work P hk before.paths before.positive u before.optimal.1).trans (read_work basic)
        exact ⟨⟨physical.1,TwoArmSmooth.strip_optimal hn hm good.property,PairRowsRead.read_positive P _ before.positive⟩,
          before.ops+physical.2,(Nat.add_le_add before.paid b).trans_eq (Nat.succ_mul (tail.edits+1) _).symm⟩

def prepare (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀ i,c i≤1)
    (eu : InnerEuler G c) (four : ∀ v,CutParity.Ordinary G v → degree G c v≤4) :=
  drive hn hm (1+n+m+G.nV+G.nE+(∑ i,c i)) ((∑ i,c i)+1) G c unit eu four (by omega) le_rfl

/-- Every exceptional restart strictly decreases the same physical potential
that bounds all intervening fork and tag steps. -/
theorem Result.potential_drop (r : Result G c D) (unit : ∀ e,c e≤1) (bad : CleanupMass.Exceptional G c) :
    ForkTagPotential.size r.graph r.capacity < ForkTagPotential.size G c := by
  have live : (∑ e,r.capacity e)=r.graph.nE := by simp [r.one]
  have outer : (∑ e,c e)≤G.nE := (Finset.sum_le_sum (fun e (_ : e∈Finset.univ) => unit e)).trans_eq (by simp)
  have vert := r.vertices
  have slot := r.smaller bad
  have mass := r.ordinary
  unfold ForkTagPotential.size ForkPhaseSchedule.size
  rw [live]; omega

/-- Run a normalized solver at the already certified original scalar. The
returned physical paths and the read counter use the same reconstruction. -/
def Result.solveAtValue (r : Result G c D) (hn : 0<n) (hm : 0<m) (hk : 0<k) (base : ℕ)
    (known : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (finish : (∀ J,Optimal r.graph r.capacity J → (base:ℝ)=2*value J) →
      {ps : Counts r.graph // Optimal r.graph r.capacity (interpret k ps)}) :
    Restore G c k ((r.edits+1)*(32*(k+1)*D^2)) := by
  let W := fun H : Network n m => BoundedQuery.value (G:=H) hn hm
  have eq : W r.graph r.capacity=base := (r.scalar W (fun _ => BoundedQuery.exact_value hn hm)).trans
    (base_eq hn hm known)
  let solution := finish (attained hn hm eq)
  exact r.restore k hk ⟨RawPaths.positiveCounts solution.val,RawPaths.positiveCounts_optimal solution.property,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩

/-- Both edits in the mixed driver preserve the zero-or-four invariant on
all ordinary vertex slots. In particular the only degree lost by a fork is
at its discarded center. -/
theorem degrees_of_trace {H : Network n m} {z : Fin H.nE→ℕ} {p q : ℕ}
    (trace : ForkTagPotential.Trace G c H z p q)
    (start : ∀ x,CutParity.Ordinary G x → degree G c x=0 ∨ degree G c x=4) :
    ∀ x,CutParity.Ordinary H x → degree H z x=0 ∨ degree H z x=4 := by
  induction trace with
  | stop => exact start
  | fork P _ ih =>
    apply ih
    intro x ord
    rw [ForkCountRead.degree_at]
    split <;> first | exact .inl rfl | exact start _ ord
  | tag e one _ red blue r _ ih =>
    apply ih
    intro x ord
    rw [corner_degree _ e one red blue r x ord]
    exact start _ ord

end Multiflow.DoubleClique.Island.UnitCleanup
