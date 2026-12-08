import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
import Multiflow.Complexity.Registers.DoubleCliqueConeSupportStreamBits

/-! After reading the certificate, the solver tests the requested grid and,
when necessary, inserts the paths and unused capacities into an independent
family. The following bounds apply to the actual input row list and every
tail of that list, over the capacities used by either solver. -/
namespace Multiflow.DoubleClique.StreamInputRegisters
open CapacityRays SupportPivot CompactTightSystem GeneratorAssembly RawPaths
open ConeSupportStreamBits ProjectionGramBits ProjectionLayerBits InputPolynomial
open Multiflow.AlgorithmArithmeticCG (Fits)
open private parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
open private positiveRows from Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
open private Position Position.inside Position.outside locate from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private direction objective oriented from Multiflow.Complexity.Registers.DoubleCliqueConeSupportStreamBits
open private frame entry from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private fits_length repair_shape from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private Bounded const add mul from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths
variable {n m : ℕ} {G : Network n m}

private def budget (e rows cols A : ℕ) :=
  let H := CompactRecoveryBits.weightBits rows cols A
  let S := ConeSupportStreamBits.weightBits e A (H+1)+(A+(H+1))
  let L := projectionBits e 1
  H+A+3 + (layerBits e L+1) + (L+3)*(e+1) + 2*S+2*L+3

private theorem numeric :
    ∃ C k : ℕ, ∀ e rows cols A, budget e rows cols A ≤ C*(1+e+rows+cols+A)^k := by
  let e := fun i : ℕ×ℕ×ℕ×ℕ => i.1
  let r := fun i : ℕ×ℕ×ℕ×ℕ => i.2.1
  let d := fun i : ℕ×ℕ×ℕ×ℕ => i.2.2.1
  let a := fun i : ℕ×ℕ×ℕ×ℕ => i.2.2.2
  let s := fun i => 1+e i+r i+d i+a i
  have positive (i) : 0<s i := by dsimp only [s]; omega
  have he : Bounded s e := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have hr : Bounded s r := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have hd : Bounded s d := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have ha : Bounded s a := ⟨1,1,fun i => by simp only [s,pow_one,one_mul]; omega⟩
  have hb : Bounded s (fun i => budget (e i) (r i) (d i) (a i)) := by
    unfold budget ConeSupportStreamBits.weightBits CompactRecoveryBits.weightBits layerBits projectionBits
    repeat' first
      | with_reducible assumption
      | with_reducible apply const
      | with_reducible apply add positive
      | with_reducible apply mul
  obtain ⟨C,k,h⟩ := hb
  exact ⟨C,k,fun e r d a => h (e,r,d,a)⟩

private theorem original_budget :
    ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ) A,
      A ≤ (Finset.univ.sup c).size+1 →
      budget G.nE (rowCount G) (colCount G) A ≤ C*(input G c)^k := by
  obtain ⟨C,k,poly⟩ := numeric
  refine ⟨C*102^k,2*k,?_⟩
  intro n m G c A cap
  have shape := repair_shape G c 0 A (Nat.zero_le _) cap
  let s := input G c
  have edge : G.nE ≤ s := by unfold s input; omega
  have square : s≤s^2 := Nat.le_self_pow (by decide) _
  have bound : 1+G.nE+rowCount G+colCount G+A≤102*s^2 := by change _ ≤ 101*s^2 at shape; omega
  calc
    _ ≤ C*(1+G.nE+rowCount G+colCount G+A)^k := poly .. 
    _ ≤ C*(102*s^2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound k)
    _ = _ := by rw [mul_pow,←pow_mul]; ring

/-- The dependent branch reads the column coefficients and its oriented
direction. It evaluates the change of objective, scans ratios, and updates
all weights with the attained ratio. Every tested divisor is included. -/
def Dependent (B : Basis G) (z : Ray G × ℚ) (W : ℕ) : Prop :=
  match (locate B z.1).1 with
  | .outside _ => True
  | .inside q _ =>
    let r := Fin.cons z.1 B.ray
    let w := Fin.cons z.2 B.weight
    let v := direction q
    (∀ i, numdenWidth (q i)≤W) ∧
      (∀ i, numdenWidth (v i)≤W ∧ numdenWidth (oriented r v i)≤W ∧
        numdenWidth (v i*(2*((r i).reward:ℚ)))≤W) ∧
      (∀ list : List (Fin (B.size+1)), list.length≤B.size+1 →
        numdenWidth ((list.map fun i => v i*(2*((r i).reward:ℚ))).sum)≤W) ∧
      numdenWidth (objective r v)≤W ∧
      ∀ j i, let t := w j/oriented r v j
        numdenWidth t≤W ∧ numdenWidth (t*oriented r v i)≤W ∧ numdenWidth (w i-t*oriented r v i)≤W

/-- Both branches locate the incoming column in the current basis. The last
inequality converts all the layer estimates to binary lengths. -/
def Location (B : Basis G) (r : Ray G) (W : ℕ) : Prop :=
  let rs := List.ofFn B.ray
  let t := layerBits G.nE (projectionBits G.nE 1)
  ConstructionBounds rs t ∧
    ApplicationBounds (frame rs).1 (fun e : Fin G.nE => ((Vector.ofFn (entry r))[e]).1) t ∧ t+1≤W

private theorem dependent {B : Basis G} {z : Ray G × ℚ} {A H rows cols W : ℕ}
    (h : InsertionRegisters B z (ConeSupportStreamBits.weightBits G.nE A (H+1)+(A+(H+1))))
    (height : H = CompactRecoveryBits.weightBits rows cols A)
    (room : budget G.nE rows cols A ≤ W) : Dependent B z W := by
  let L := projectionBits G.nE 1
  let S := ConeSupportStreamBits.weightBits G.nE A (H+1)+(A+(H+1))
  have cap : H+A+3 + (layerBits G.nE L+1) + (L+3)*(G.nE+1) + 2*S+2*L+3 ≤ W := by
    subst H; exact room
  have length : (L+3)*(B.size+1) ≤ (L+3)*(G.nE+1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ B.bound)
  dsimp only [S,L] at cap length
  unfold InsertionRegisters at h
  unfold Dependent
  split
  · trivial
  · rename_i q inside eq
    rw [eq] at h
    obtain ⟨qs,pivot⟩ := h
    refine ⟨fun i => (fits_length (qs i)).trans ?_,fun i => ⟨(fits_length (pivot.directions i).1).trans ?_,
      (fits_length (pivot.directions i).2).trans ?_,(fits_length (pivot.gains i)).trans ?_⟩,
      fun list len => (fits_length (pivot.partialGain list len)).trans ?_,(fits_length pivot.gain).trans ?_,
      fun j i => ⟨(fits_length (pivot.ratios j)).trans ?_,(fits_length (pivot.products j i)).trans ?_,
        (fits_length (pivot.weights j i)).trans ?_⟩⟩ <;> omega

/-- All weights stored by the recursive insertion routine and the temporary
values generated when inserting the head after the tail has been solved. -/
structure Stream (rows : Pool G) (W : ℕ) : Prop where
  states : ∀ part, part <:+ rows → ∀ (nf : ∀ w∈part,0≤w.2) (i : Fin (solve part nf).basis.size),
    numdenWidth ((solve part nf).basis.weight i) ≤ W
  steps : ∀ z zs, (z::zs) <:+ rows → ∀ (nf : ∀ w∈zs,0≤w.2),
    Location (solve zs nf).basis z.1 W ∧ Dependent (solve zs nf).basis z W

def Registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let cert := RoundedOriginalSolver.certificate hn hm c
  let ps := (parsed c cert.val cert.property).value.val
  let rows := pool c cert.val.pathDen ps
  (RawParseWork.parseWithWork G cert.val.paths).value=some ps ∧
  (∃ H, GridReadBits.Registers 2 (2^H) (by decide) c cert.val cert.property ∧ H+2≤W) ∧
  (∀ part : Counts G, part.Sublist ps → ∀ e,
    let load := loadUnits part e
    let flow := (load:ℚ)/cert.val.pathDen
    let unused := (c e:ℚ)-flow
    load.size≤W ∧ numdenWidth flow≤W ∧ numdenWidth unused≤W ∧ numdenWidth (unused/2)≤W) ∧
  (∀ z∈rows, numdenWidth z.2≤W) ∧ Stream (positiveRows rows) W

private theorem registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (A W : ℕ)
    (letH := CompactRecoveryBits.weightBits (rowCount G) (colCount G) A)
    (height : letH = CompactRecoveryBits.weightBits (rowCount G) (colCount G) A)
    (grid : let cert := RoundedOriginalSolver.certificate hn hm c
      GridReadBits.Registers 2 (2^letH) (by decide) c cert.val cert.property)
    (poolRegs : let cert := RoundedOriginalSolver.certificate hn hm c
      let ps := (parsed c cert.val cert.property).value.val
      InitialPoolBits.Registers (letH+A+1) c cert.val.pathDen ps)
    (streamRegs : let cert := RoundedOriginalSolver.certificate hn hm c
      let ps := (parsed c cert.val cert.property).value.val
      let rows := positiveRows (pool c cert.val.pathDen ps)
      StreamRegisters rows (fun _ hz => le_of_lt (of_decide_eq_true (List.mem_filter.mp hz).2)) A (letH+1))
    (room : budget G.nE (rowCount G) (colCount G) A ≤ W) : Registers hn hm c W := by
  let H := letH
  let L := projectionBits G.nE 1
  let S := ConeSupportStreamBits.weightBits G.nE A (H+1)+(A+(H+1))
  have cap : H+A+3 + (layerBits G.nE L+1) + (L+3)*(G.nE+1) + 2*S+2*L+3 ≤ W := by
    dsimp only [H,S,L]; rw [height]; exact room
  have size : letH+A+1+1 ≤ W := by change H+A+1+1 ≤ W; omega
  refine ⟨InitialPoolBits.frame_parse_eq _ _ _,⟨letH,grid,by change H+2≤W; omega⟩,?_,?_,?_⟩
  · intro part sub e
    obtain ⟨n,f,u,h⟩ := poolRegs.1 part sub e
    have sz := (Nat.size_le_size n).trans (by rw [Nat.size_pow] : (2^(letH+A+1)).size≤letH+A+1+1)
    exact ⟨sz.trans size,(fits_length f).trans size,(fits_length u).trans size,(fits_length h).trans size⟩
  · intro z hz
    exact (fits_length (poolRegs.2 z hz).1).trans size
  · constructor
    · intro part suffix nf i
      have hit := fits_length (streamRegs.state part suffix nf i)
      have le : ConeSupportStreamBits.weightBits G.nE A (H+1) ≤ S := Nat.le_add_right .. 
      exact hit.trans (by change ConeSupportStreamBits.weightBits G.nE A (H+1)+1 ≤ W; omega)
    · intro z zs suffix nf
      have loc := locate_layers (solve zs nf).basis z.1
      exact ⟨⟨loc.1,loc.2,by change layerBits G.nE L+1≤W; omega⟩,
        dependent (streamRegs.step z zs suffix nf) height room⟩

/-- One polynomial in the original graph and capacity bit length applies to
both concrete grid tests and their possible subsequent insertion streams. -/
theorem both :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ),
      let W := C*(input G c)^k
      Registers hn hm c W ∧ Registers hn hm (StrongSparseSpectrum.doubledTable (G:=G) c) W := by
  obtain ⟨C,k,h⟩ := original_budget
  refine ⟨C,k,?_⟩
  intro n m hn hm G c
  exact ⟨registers hn hm c _ _ _ rfl (GridReadBits.physical_registers hn hm c 2 (by decide))
    (InitialPoolBits.physical_pool hn hm c) (euler_stream hn hm c) (h G c _ (Nat.le_succ _)),
    registers hn hm _ _ _ _ rfl (GridReadBits.general_registers hn hm c) (InitialPoolBits.general_pool hn hm c)
      (general_stream hn hm c) (h G c _ le_rfl)⟩

end Multiflow.DoubleClique.StreamInputRegisters
