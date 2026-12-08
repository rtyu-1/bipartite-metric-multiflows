import RoundedFixedTriangleWidths
import RoundedFixedTriangleRational
import Multiflow.Results.FixedDemands.DoubleTriangleRestoreWidths

/-! One polynomial in the unmodified graph, capacities and six demands for
the physical decision, accepted-path recovery, and final rational division. -/
namespace Multiflow.DoubleClique.RoundedFixedTriangleExecution
open Island GeneratorAssembly FixedTriangleDecision RoundedFixedTriangle
open private Multiflow.DoubleClique.FixedTriangleDecision.grid_pos from FixedTriangleDecision
open private Multiflow.DoubleClique.RoundedFixedTriangle.quota_test from RoundedFixedTriangle

private def peak (G : Instance) : ℕ := Finset.univ.sup (Stems.attach G).capacity
private def rowsBound (G : Instance) : ℕ := 5*(G.nE+6)^2
private def recoveryCoefficient : ℕ := 8192*100^4+10

/-- Incoming rows and all downstream reads are those of the selected output of
the metric call. The recovery work takes place only on the accepting branch. -/
def Recovery (G : Instance) (mode : Mode G) (W : ℕ) : Prop :=
  let T := view G
  let r := metric G mode
  let old := (T.restoreWithWork r.rows).value
  ∀ accept : accepted G mode r.rows=true,
    (RoundedFixedTriangle.solveWithWork G mode).answer=some ((RoundedFixedTriangle.recover T
      (capacities_eq G) r (Multiflow.DoubleClique.FixedTriangleDecision.grid_pos mode) accept).routing) ∧
    ∃ (opt : Optimal (stemGraph G) (Stems.attach G).capacity (interpret mode.grid old))
      (hit : Triangle.fixedCheck G mode.grid old=true),
      DoubleTriangleRestoreWidths.Accepted T r.rows (Multiflow.DoubleClique.FixedTriangleDecision.grid_pos mode)
        (peak G) (TriangleWidths.maxDemand G) (rowsBound G) opt hit W

private theorem recovery_bound (G : Instance) (mode : Mode G) :
    DoubleTriangleRestoreWidths.width G.nV G.nE (rowsBound G) mode.grid (peak G)
      (TriangleWidths.maxDemand G) ≤ recoveryCoefficient*(TriangleWidths.input G)^8 := by
  let S := TriangleWidths.input G
  have size : G.nV+G.nE+2≤S := by dsimp [S,TriangleWidths.input];omega
  have pos : 1≤S := by omega
  have peakBits : (peak G).size≤S+3 := (TriangleWidths.stem_max_bits G).trans (by
    dsimp [S,TriangleWidths.input];omega)
  have demandBits : (TriangleWidths.maxDemand G).size≤S := by dsimp [S,TriangleWidths.input];omega
  have grid : mode.grid.size≤4 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by cases mode <;> simp [Mode.grid])
  have z : rowsBound G≤80*S^2 := calc
    _ ≤ 5*(4*S)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : G.nE+6≤4*S) 2)
    _ = _ := by ring
  have ss : S≤S^2 := Nat.le_self_pow (by decide : 2≠0) S
  have shape : G.nV+G.nE+rowsBound G+16≤100*S^2 := by omega
  have fourth : (G.nV+G.nE+rowsBound G+16)^4≤100^4*S^8 :=
    (Nat.pow_le_pow_left shape 4).trans_eq (by ring)
  have eight : S≤S^8 := Nat.le_self_pow (by decide : 8≠0) S
  change 8192*(G.nV+G.nE+rowsBound G+16)^4+mode.grid.size+(peak G).size+
    (TriangleWidths.maxDemand G).size≤(8192*100^4+10)*S^8
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

private theorem recover (G : Instance) (mode : Mode G) {W : ℕ}
    (room : recoveryCoefficient*(TriangleWidths.input G)^8≤W) : Recovery G mode W := by
  let T := view G
  let r := metric G mode
  have eq := (T.restoreWithWork_spec r.rows).1
  dsimp only [Recovery]
  intro accepted
  have opt : Optimal (stemGraph G) (Stems.attach G).capacity (interpret mode.grid (T.restoreWithWork r.rows).value) := by
    rw [eq,←capacities_eq G,T.interpret_eq]
    exact (T.optimal _ _).2 r.optimal
  have hit : Triangle.fixedCheck G mode.grid (T.restoreWithWork r.rows).value = true := by
    rw [eq,←Multiflow.DoubleClique.RoundedFixedTriangle.quota_test]
    exact accepted
  refine ⟨solveWithWork_accept G mode accepted,opt,hit,DoubleTriangleRestoreWidths.accepted T r.rows _ _ _ _
    (fun e => Finset.le_sup (Finset.mem_univ e)) ?_ (TriangleWidths.demand_le G) r.short opt hit
    ((recovery_bound G mode).trans room)⟩
  intro e
  rw [←Stems.cap_old G e]
  exact Finset.le_sup (Finset.mem_univ _)

/-- On the actual returned stock, this covers the casts to rationals,
the normalized quotient and the integer temporaries of inversion and
multiplication. Every suffix includes its measured output-loop counter. -/
def Decoded (G : Instance) (mode : Mode G) (W : ℕ) : Prop :=
  ∀ r : Routing G mode.grid, (RoundedFixedTriangle.solveWithWork G mode).answer=some r →
    (solveRationalWithWork G mode).answer =
      some (RoundedFixedTriangle.decoded (Multiflow.DoubleClique.FixedTriangleDecision.grid_pos mode) r).value ∧
    (∀ row∈r.val, let a : ℚ := row.2; let b : ℚ := mode.grid
      InputPolynomial.numdenWidth a≤W ∧ InputPolynomial.numdenWidth b≤W ∧
      InputPolynomial.numdenWidth (a/b)≤W ∧ (RatPrimitiveBits.inverse b).Small W ∧
      (RatPrimitiveBits.product a b.inv).Small W) ∧
    ∀ qs : NatStock G, qs.Sublist r.val → (decode mode.grid qs).ops.size≤W

private theorem registers_mono {r : RatPrimitiveBits.Registers} {a b : ℕ}
    (small : r.Small a) (le : a≤b) : r.Small b :=
  ⟨small.1.trans le,small.2.1.trans le,fun z hz => (small.2.2 z hz).trans le⟩

/-- The factor of two in the metric allowance pays for temporary integer
cross-products inside rational primitives of that computation. -/
structure Verified (G : Instance) (W : ℕ) : Prop where
  decision : ∃ b, 2*b+1≤W ∧ RoundedFixedTriangleWidths.Bounds G b
  recovery : ∀ mode : Mode G, Recovery G mode W
  rejected : ∀ mode : Mode G, accepted G mode (metric G mode).rows=false →
    (RoundedFixedTriangle.solveWithWork G mode).answer=none ∧ (solveRationalWithWork G mode).answer=none
  decoded : ∀ mode : Mode G, Decoded G mode W
  counter : ∀ mode : Mode G, ∀ z≤(solveRationalWithWork G mode).ops, z.size≤W

theorem Verified.bounds {G : Instance} {W : ℕ} (checked : Verified G W) :
    RoundedFixedTriangleWidths.Bounds G W := by
  obtain ⟨b,room,small⟩ := checked.decision
  exact small.mono (by omega)

theorem original : ∃ A k : ℕ, ∀ G : Instance, Verified G (A*(TriangleWidths.input G)^k) := by
  obtain ⟨a,j,input⟩ := RoundedFixedTriangleWidths.original
  let C := 2*a+1+recoveryCoefficient+40+rationalCoefficient*16^18
  let k := j+18
  refine ⟨C,k,?_⟩
  intro G
  let S := TriangleWidths.input G
  have pos : 1≤S := by dsimp [S,TriangleWidths.input];omega
  have room {b i : ℕ} (coef : b≤C) (exp : i≤k) : b*S^i≤C*S^k :=
    Nat.mul_le_mul coef (Nat.pow_le_pow_right pos exp)
  have oldBudget : 2*(a*S^j)+1≤C*S^k := by
    apply le_trans _ (room (b:=2*a+1) (i:=j) (by dsimp [C];omega) (by dsimp [k];omega))
    rw [Nat.add_mul,one_mul,Nat.mul_assoc]
    have := Nat.one_le_pow j S pos
    omega
  have recBudget : recoveryCoefficient*S^8≤C*S^k := room (by unfold C; omega) (by unfold k; omega)
  have decodeBudget : 40*S≤C*S^k := by
    simpa only [pow_one] using room (b:=40) (i:=1) (by unfold C;omega) (by unfold k;omega)
  refine ⟨⟨_,oldBudget,input G⟩,fun mode => recover G mode recBudget,?_,?_,?_⟩
  · intro mode miss
    have no := solveWithWork_reject G mode miss
    refine ⟨no,?_⟩
    cases eq : (solveRationalWithWork G mode).answer with
    | none => rfl
    | some t =>
      have yes := (rational_iff G mode).1 (by simp [eq])
      have impossible := (RoundedFixedTriangle.solve_iff G mode).2 yes
      simp [no] at impossible
  · intro mode r hit
    refine ⟨rational_some_of_numerators G mode r hit,?_,?_⟩
    · intro row mem
      have d := decode_width mode r row mem
      have less : TriangleWidths.input G+3≤C*S^k := le_trans (by change S+3≤40*S;omega) decodeBudget
      have more : 2*(TriangleWidths.input G+3)≤C*S^k := le_trans (by change 2*(S+3)≤40*S;omega) decodeBudget
      exact ⟨d.1.trans less,d.2.1.trans less,d.2.2.1.trans more,
        registers_mono d.2.2.2.1 less,registers_mono d.2.2.2.2 more⟩
    · intro qs sub
      rw [(decode_data mode.grid qs).2]
      have count := sub.length_le.trans r.property.2.2
      have he : G.nE≤S := by dsimp [S,TriangleWidths.input];omega
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (le_trans (by omega : 3*qs.length≤40*S) decodeBudget)
  · intro mode z hz
    apply ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (hz.trans (rational_cost G mode))).trans
    apply (Nat.mul_le_mul_left _ (RoundedFixedTriangleWidths.rate_input G)).trans
    change rationalCoefficient*(16*S)^18≤C*S^k
    rw [mul_pow,←Nat.mul_assoc]
    exact room (by unfold C;omega) (by unfold k;omega)

end Multiflow.DoubleClique.RoundedFixedTriangleExecution
