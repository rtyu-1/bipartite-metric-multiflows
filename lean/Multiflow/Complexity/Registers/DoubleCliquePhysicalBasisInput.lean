import Multiflow.Complexity.Registers.DoubleCliquePhysicalBasisExecution

namespace Multiflow.DoubleClique.PhysicalBasisExecution

open CapacityRays GeneratorAssembly ProjectionArithmeticExecution
open StreamingPivotExecution (Bounded)
open private positiveRows from Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing
open private asPhysical Filled.basis appendSlack from Multiflow.Optimization.Pricing.DoubleCliqueMeasuredCapacityBasis
open private paths slacks positives make made axis axes startFrom start_value path_value slack_value PhysicalBasisExecution.outside from Multiflow.Complexity.Registers.DoubleCliquePhysicalBasisExecution
open private StreamingPivotExecution.cat StreamingPivotExecution.allCells StreamingPivotExecution.small
  StreamingPivotExecution.complete from Multiflow.Complexity.Registers.DoubleCliqueStreamingPivotInput
open private ProjectionArithmeticExecution.each from Multiflow.Complexity.Pricing.DoubleCliqueProjectionArithmeticExecution
open private RawProjectionBits.natFits from Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open InputPolynomial (numdenWidth)
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ} {W : ℕ}

private theorem cast_size (z : ℕ) : numdenWidth (z:ℚ)≤z.size+1 :=
  InputPolynomial.fits_length (RawProjectionBits.natFits (Nat.lt_size_self z).le)

private theorem make_width (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G)
    (hs : 3≤W) (hc : ∀ e,numdenWidth (c e:ℚ)≤W) (hd : numdenWidth (d:ℚ)≤W)
    (hz : ∀ z∈ps,numdenWidth (z.2:ℚ)≤W)
    (loads : ∀ e,let n := RawPaths.loadUnits ps e; let f := (n:ℚ)/d; let u := (c e:ℚ)-f
      numdenWidth (n:ℚ)≤W ∧ numdenWidth f≤W ∧ numdenWidth u≤W ∧ numdenWidth (u/2)≤W)
    (weights : ∀ z∈pool c d ps,numdenWidth z.2≤W) :
    Bounded W (make c d ps).2 := by
  have zero : numdenWidth (0:ℚ)≤W := by simpa using StreamingPivotExecution.small 0 (by decide) hs
  have two : numdenWidth (2:ℚ)≤W := by simpa using StreamingPivotExecution.small 2 (by decide) hs
  have pathFits (xs : Counts G) (sub : xs.Sublist ps) : Bounded W (paths d xs).2 := by
    induction xs with
    | nil => simp [paths,Bounded]
    | cons z zs ih =>
      rcases z with ⟨p,z⟩
      have mem := sub.subset List.mem_cons_self
      have wt : numdenWidth ((z:ℚ)/d)≤W := weights _ (List.mem_append_left _
        (List.mem_map.mpr ⟨(p,z),mem,rfl⟩))
      simp only [paths]
      apply StreamingPivotExecution.cat ?_ (ih ((List.Sublist.cons _ (List.Sublist.refl _)).trans sub))
      have n := hz _ mem
      simp [Bounded,Op.registers,n,hd,wt]
  have slackFits (es : List (Fin G.nE)) : Bounded W (slacks c d ps es).2 := by
    induction es with
    | nil => simp [Bounded,slacks]
    | cons e es ih =>
      obtain ⟨n,f,u,a⟩ := loads e
      simp only [slacks]
      apply StreamingPivotExecution.cat ?_ ih
      simp [Bounded,Op.registers,n,f,u,a,hd,hc,two]
  have positive (xs : Pool G) (h : ∀ z∈xs,numdenWidth z.2≤W) : Bounded W (positives xs).2 := by
    induction xs with
    | nil => simp [positives,Bounded]
    | cons z zs ih =>
      have head := h z List.mem_cons_self
      exact StreamingPivotExecution.cat (a:=[.less 0 z.2]) (b:=(positives zs).2)
        (by simp [Bounded,Op.registers,head,zero]) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))
  have poolEq : (paths d ps).1++(slacks c d ps (List.finRange G.nE)).1=pool c d ps := by
    rw [path_value,slack_value]; rfl
  simp only [make,poolEq]
  exact StreamingPivotExecution.cat (StreamingPivotExecution.cat (pathFits ps (.refl _)) (slackFits _)) (positive _ weights)

private theorem axis_width (B : BasisPool G c l) (e : Fin G.nE) (hs : 3≤W)
    (hg : 100*(2+G.nE)^3≤W) (old : ∀ i,numdenWidth (B.weight i)≤W) :
    Bounded W (axis B e).2 ∧ ∀ i,numdenWidth ((axis B e).1.weight i)≤W := by
  have base : Bounded W (BasisProjectionExecution.run (asPhysical B) (.slack e)).2 :=
    fun op ho x hx => (BasisProjectionExecution.registers _ _ op ho x hx).trans hg
  unfold axis
  dsimp only
  split
  · exact ⟨base,old⟩
  · rename_i none
    have write (fresh : vec (.slack e) ∉ B.space) :
        ∀ i, numdenWidth ((Filled.basis (appendSlack B e fresh)).weight i)≤W := by
      intro i
      change numdenWidth ((Vector.ofFn (Fin.cons (0:ℚ) B.weight))[i])≤W
      simp only [Fin.getElem_fin,Vector.getElem_ofFn]
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using (StreamingPivotExecution.small 0 (by decide) hs)
      · simpa only [Fin.cons_succ] using old j
    refine ⟨StreamingPivotExecution.cat base (StreamingPivotExecution.allCells _ (fun i => ?_)),write (PhysicalBasisExecution.outside B e none)⟩
    simp [Bounded,Op.registers,write]

private theorem axes_width (B : BasisPool G c l) (es : List (Fin G.nE)) (hs : 3≤W)
    (hg : 100*(2+G.nE)^3≤W) (old : ∀ i,numdenWidth (B.weight i)≤W) :
    Bounded W (axes B es).2 ∧ ∀ i,numdenWidth ((axes B es).1.weight i)≤W := by
  induction es generalizing B with
  | nil => exact ⟨by simp [axes,Bounded],old⟩
  | cons e es ih =>
    obtain ⟨test,next⟩ := axis_width B e hs hg old
    obtain ⟨tail,final⟩ := ih (axis B e).1 next
    exact ⟨StreamingPivotExecution.cat test tail,final⟩

private theorem joined {M : ℕ} (c : Fin G.nE → ℕ) (d : ℕ) (ps : Counts G) (l : Fin G.nE → ℝ)
    (feas : Feasible G c (interpret d ps)) (adm : Admissible G l) (opt : value (interpret d ps)=dualCost G c l)
    (hm : M≤W) (hs : 3≤W) (hg : 100*(2+G.nE)^3≤W)
    (p : Bounded W (make c d ps).2) (weights : ∀ z∈pool c d ps,numdenWidth z.2≤M)
    (stream : StreamInputRegisters.Stream (positiveRows (pool c d ps)) M) :
    Bounded W (run c d ps l feas adm opt).2 ∧ ∀ i,numdenWidth ((run c d ps l feas adm opt).1.weight i)≤W := by
  let rows := positiveRows (pool c d ps)
  have nn : ∀ z∈rows,0≤z.2 := fun z hz => le_of_lt (of_decide_eq_true (List.mem_filter.mp hz).2)
  have band (ys : Pool G) (same : ys=rows) (ny : ∀ z∈ys,0≤z.2) : Bounded W (StreamingPivotExecution.run ys ny).2 := by
    subst ys
    exact (StreamingPivotExecution.complete _ stream hm hs hg weights ny).2
  let B := BasisCompletionExecution.starting c d ps l feas adm opt
  have old : ∀ i,numdenWidth (B.weight i)≤W :=
    fun i => (stream.states rows (show rows <:+ rows from ⟨[],rfl⟩) nn i).trans hm
  obtain ⟨tail,final⟩ := axes_width B (List.finRange G.nE) hs hg old
  unfold run
  dsimp only
  rw [start_value]
  exact ⟨StreamingPivotExecution.cat (StreamingPivotExecution.cat p (band _ (made c d ps) _)) tail,final⟩

set_option maxHeartbeats 650000 in
private theorem at_certificate {M : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (t : Fin G.nE → ℕ)
    (cap : ∀ e,numdenWidth (t e : ℚ)≤W) (hM : M+1≤W) (hs : 3≤W) (hg : 100*(2+G.nE)^3≤W)
    (h : StreamInputRegisters.Registers hn hm t M) :
    let cert := RoundedOriginalSolver.certificate hn hm t
    let a := initial G cert.val
    let ps := (parsed t cert.val cert.property).value.val
    ∀ (feas : Feasible G t (interpret a.pathDen ps)) (adm : Admissible G a.price)
      (opt : value (interpret a.pathDen ps)=dualCost G t a.price),
      Bounded W (run t a.pathDen ps a.price feas adm opt).2 ∧
        ∀ i,numdenWidth ((run t a.pathDen ps a.price feas adm opt).1.weight i)≤W := by
  obtain ⟨parsedEq,⟨H,grid,room⟩,loads,weights,width⟩ := h
  let cert := RoundedOriginalSolver.certificate hn hm t
  let a := initial G cert.val
  let ps := (parsed t cert.val cert.property).value.val
  have scalar {u : ℕ} (le : u≤2^H) : numdenWidth (u:ℚ)≤W :=
    (InputPolynomial.fits_length (RawProjectionBits.natFits le)).trans (by omega)
  have lift : M≤W := (Nat.le_succ _).trans hM
  have castLim (u : ℕ) (sz : u.size≤M) : numdenWidth (u:ℚ)≤W :=
    (cast_size u).trans ((Nat.succ_le_succ sz).trans hM)
  have setup : Bounded W (make t a.pathDen ps).2 := by
    apply make_width _ _ _ hs cap (scalar grid.1) (fun z hz => scalar (grid.2.1 z hz).1) _ _
    · intro e
      obtain ⟨sz,f,u,q⟩ := loads ps (.refl _) e
      exact ⟨castLim _ sz,f.trans lift,u.trans lift,q.trans lift⟩
    · exact fun z hz => (weights z hz).trans lift
  exact fun feas adm opt => joined t a.pathDen ps a.price feas adm opt lift hs hg setup weights width

private theorem native (hn : 0<n) (hm : 0<m) (G : Network n m) (t : Fin G.nE → ℕ)
    {M : ℕ} (regs : StreamInputRegisters.Registers hn hm t M) (le : M≤W) (eg : G.nE≤W) :
    let cert := RoundedOriginalSolver.certificate hn hm t
    let ps := (parsed t cert.val cert.property).value.val
    ∀ e : Fin G.nE, (PhysicalLoadExecution.run e ps).1=RawPaths.loadUnits ps e ∧
      ∀ op∈(PhysicalLoadExecution.run e ps).2,∀ z∈op.registers,z.size≤W := by
  obtain ⟨_,⟨H,grid,room⟩,loads,_,_⟩ := regs
  have ident (i : Fin G.nE) : i.val.size≤W := Nat.size_le.mpr
    ((i.isLt.trans_le eg).trans Nat.lt_two_pow_self)
  dsimp only
  intro e
  refine ⟨PhysicalLoadExecution.value ..,PhysicalLoadExecution.registers _ _ _ ident ?_ ?_⟩
  · intro z hz
    have size := Nat.size_le_size (grid.2.1 z hz).1
    rw [Nat.size_pow] at size
    omega
  · intro xs sub
    exact (loads xs sub e).1.trans le

/-- Physical basis execution on one capacity table with a specified register bound. -/
structure AtInput (hn : 0<n) (hm : 0<m) (t : Fin G.nE → ℕ) (even : InnerEuler G t) (W : ℕ) : Prop where
  checked :
    let cert := RoundedOriginalSolver.certificate hn hm t
    let a := initial G cert.val
    let ok := check_initial G t cert.val cert.property
    let ps := (parsed t cert.val cert.property).value.val
    ∃ (feas : Feasible G t (interpret a.pathDen ps)) (adm : Admissible G a.price)
      (opt : value (interpret a.pathDen ps)=dualCost G t a.price),
      let out := run t a.pathDen ps a.price feas adm opt
      let b := measuredBasis t a.pathDen ps a.price feas adm opt
      (SparseCapacityReduction.prepareCone t even a ok).setup.value=(measuredStart b.value even).value ∧
      (∃ idx : Fin G.nE ≃ Fin out.1.size, (∀ i,b.value.ray i=out.1.ray (idx i)) ∧
        ∀ i,b.value.weight i=out.1.weight (idx i)) ∧
      loadWork ps+work out.2≤b.ops ∧
      (∀ e : Fin G.nE, (PhysicalLoadExecution.run e ps).1=RawPaths.loadUnits ps e ∧
        ∀ op∈(PhysicalLoadExecution.run e ps).2,∀ z∈op.registers,z.size≤W) ∧
      Bounded W out.2 ∧ ∀ i,numdenWidth (out.1.weight i)≤W

theorem AtInput.mono {hn : 0<n} {hm : 0<m} {t : Fin G.nE → ℕ} {even : InnerEuler G t}
    {U W : ℕ} (le : U≤W) (h : AtInput hn hm t even U) : AtInput hn hm t even W := by
  obtain ⟨feas,adm,opt,setup,basis,cost,loads,ops,weights⟩ := h.checked
  constructor
  refine ⟨feas,adm,opt,setup,basis,cost,fun e => ⟨(loads e).1,?_⟩,?_,?_⟩
  · exact fun op ho z hz => ((loads e).2 op ho z hz).trans le
  · exact fun op ho z hz => (ops op ho z hz).trans le
  · exact fun i => (weights i).trans le

private theorem atWidth {M W : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (t : Fin G.nE → ℕ)
    (even : InnerEuler G t) (cap : ∀e,numdenWidth (t e:ℚ)≤W)
    (room : M+1≤W) (small : 3≤W) (graph : 100*(2+G.nE)^3≤W)
    (regs : StreamInputRegisters.Registers hn hm t M) (edges : G.nE≤W) :
    AtInput hn hm t even W := by
  obtain ⟨feas,adm,opt,_,_,setup,_⟩ := BasisCompletionExecution.original hn hm G t even
  constructor
  dsimp only
  refine ⟨feas,adm,opt,setup,result _ _ _ _ feas adm opt,charge _ _ _ _ feas adm opt,?_,?_⟩
  · exact native hn hm G t regs ((Nat.le_succ _).trans room) edges
  · exact at_certificate hn hm G t cap room small graph regs feas adm opt

set_option maxHeartbeats 1200000 in
/-- In either physical capacity branch the replayed basis is the one consumed
by the cone setup. Its scalar operations fit the production charge, and every
rational instruction and final basis weight fits a common polynomial of the
original undoubled encoding. -/
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE → ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) → ∀ even : InnerEuler G t,
      AtInput hn hm t even (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,all⟩ := StreamInputRegisters.both
  refine ⟨C+102,k+3,?_⟩
  intro n m hn hm G c t mode even
  let S := InputPolynomial.input G c
  let W := (C+102)*S^(k+3)
  have pos : 1≤S := by unfold S InputPolynomial.input; omega
  have power : 1≤S^(k+3) := Nat.one_le_pow _ _ pos
  have base : C*S^k ≤ C*S^(k+3) :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_right pos (by omega))
  have room : C*S^k+1 ≤ W := by
    unfold W
    rw [Nat.add_mul]
    omega
  have graph : 100*(2+G.nE)^3≤W :=
    Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by unfold S InputPolynomial.input; omega) 3).trans
      (Nat.pow_le_pow_right pos (by omega)))
  have small : 3≤W := by
    have := Nat.mul_le_mul_left (C+102) power
    unfold W
    omega
  have scale : S^(k+3)≤W := by
    unfold W
    simpa using Nat.mul_le_mul_right (S^(k+3)) (by omega : 1≤C+102)
  have le := (Nat.le_self_pow (by omega : k+3≠0) S).trans scale
  have bits : (Finset.univ.sup t).size ≤ (Finset.univ.sup c).size+1 := by
    rcases mode with h|h <;> subst t
    · omega
    · exact InputPolynomial.doubled_bits _
  have cap (e : Fin G.nE) : numdenWidth (t e:ℚ)≤W := by
    have sz := Nat.size_le_size (Finset.le_sup (Finset.mem_univ e) : t e≤Finset.univ.sup t)
    exact (cast_size _).trans ((by unfold S InputPolynomial.input; omega : (t e).size+1≤S).trans le)
  have regs : StreamInputRegisters.Registers hn hm t (C*S^k) := by
    rcases mode with h|h <;> subst t
    · exact (all hn hm G c).1
    · exact (all hn hm G c).2
  exact atWidth hn hm G t even cap room small graph regs
    ((by unfold S InputPolynomial.input; omega : G.nE≤S).trans le)

end Multiflow.DoubleClique.PhysicalBasisExecution
