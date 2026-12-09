import Multiflow.Complexity.Registers.DoubleCliqueStreamingPivotExecution
import Multiflow.Complexity.Registers.DoubleCliqueStreamInputRegisters

namespace Multiflow.DoubleClique.StreamingPivotExecution

open CapacityRays RawPriceProgress SupportPivot ProjectionArithmeticExecution
open private Position Position.inside Position.outside locate from Multiflow.Optimization.SupportReduction.DoubleCliqueSupportPivot
open private ConeSupportStreamBits.direction ConeSupportStreamBits.objective ConeSupportStreamBits.oriented from Multiflow.Complexity.Registers.DoubleCliqueConeSupportStreamBits
open private ProjectionArithmeticExecution.each from Multiflow.Complexity.Pricing.DoubleCliqueProjectionArithmeticExecution
open private signed signed_value gain gain_value prepare prepare_value objective_value filter best select retain dependent StreamingPivotExecution.insert
  from Multiflow.Complexity.Registers.DoubleCliqueStreamingPivotExecution
open private RawProjectionBits.natFits from Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private dist_le_two from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport
open InputPolynomial (numdenWidth)
variable {n m : ℕ} {G : Network n m} {k W : ℕ}

def Bounded (W : ℕ) (xs : List Op) := ∀ e∈xs,∀ q∈e.registers,numdenWidth q≤W

private theorem cat {a b : List Op} (h : Bounded W a) (j : Bounded W b) : Bounded W (a++b) := by
  intro e he
  exact (List.mem_append.mp he).elim (h e) (j e)

private theorem allCells {d : ℕ} (f : Fin d → List Op) (h : ∀ i, Bounded W (f i)) :
    Bounded W (ProjectionArithmeticExecution.each f) := by
  intro e he
  obtain ⟨xs,hxs,hit⟩ := List.mem_flatten.mp he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hxs
  exact h i e hit

private theorem small (n : ℕ) (hn : n≤4) (hW : 3≤W) : numdenWidth (n:ℚ)≤W :=
  (InputPolynomial.fits_length (RawProjectionBits.natFits (b:=2) hn)).trans hW

private theorem fneg (q : ℚ) : numdenWidth (-q)=numdenWidth q := by
  simp [numdenWidth,Rat.num_neg_eq_neg_num]

private theorem rate (r : Ray G) : r.reward ≤ 2 := by
  cases r with
  | path p => exact dist_le_two p.src p.dst
  | slack _ => norm_num [Ray.reward]

private structure Cells {s : ℕ} (r : Fin s → Ray G) (a : Fin s → ℚ)
    (v : Fin s → ℚ × List Op) (W : ℕ) : Prop where
  small : 3≤W
  weights : ∀ i,numdenWidth (a i)≤W
  reads : ∀ i,Bounded W (v i).2
  original : ∀ i,numdenWidth (v i).1≤W
  oriented : ∀ i,numdenWidth (ConeSupportStreamBits.oriented r (fun j => (v j).1) i)≤W
  terms : ∀ i,numdenWidth ((v i).1*(2*((r i).reward:ℚ)))≤W
  sums : ∀ l : List (Fin s), l.length≤s →
    numdenWidth ((l.map fun i => (v i).1*(2*((r i).reward:ℚ))).sum)≤W
  ratios : ∀ j i,
    let d := ConeSupportStreamBits.oriented r (fun j => (v j).1)
    let t := a j/d j
    numdenWidth t≤W ∧ numdenWidth (t*d i)≤W ∧ numdenWidth (a i-t*d i)≤W

private theorem gain_width {r : Fin k → Ray G} {a : Fin k → ℚ} {v : Fin k → ℚ × List Op}
    (h : Cells r a v W) (l : List (Fin k)) (len : l.length≤k) :
    Bounded W (gain r v l).2 := by
  induction l with
  | nil => simp [Bounded,gain]
  | cons i l ih =>
    have ll : l.length≤k := by simp at len; omega
    have hr := rate (r i)
    have one := small (r i).reward (by omega) h.small
    have two : numdenWidth (2:ℚ)≤W := by simpa using small 2 (by decide) h.small
    have four : numdenWidth (2*((r i).reward:ℚ))≤W := by
      simpa using small (2*(r i).reward) (by omega) h.small
    have z := h.terms i
    have prev := h.sums l ll
    have next := h.sums (i::l) len
    simp only [List.map_cons,List.sum_cons] at next
    simp only [gain]
    apply cat (cat (cat (h.reads i) ?_) (ih ll)) ?_
    · simp [Bounded,Op.registers,one,two,four,z,h.original]
    · simp [Bounded,Op.registers,gain_value,z,prev,next]

private theorem prepare_width {r : Fin k → Ray G} {a : Fin k → ℚ} {v : Fin k → ℚ × List Op}
    (h : Cells r a v W) : Bounded W (prepare r v).2 := by
  have z : numdenWidth (0:ℚ)≤W := by simpa using small 0 (by decide) h.small
  have all := h.sums (List.finRange k) (by simp)
  simp only [prepare]
  apply cat (cat (gain_width h _ (by simp)) ?_) ?_
  · simp [Bounded,Op.registers,gain_value,all,z]
  · apply allCells
    intro i
    simp only [Fin.getElem_fin,Vector.getElem_ofFn]
    split
    · exact h.reads _
    · apply cat (h.reads _)
      simp [Bounded,Op.registers,fneg,h.original]

private theorem filter_width {d : Fin k → ℚ} (hd : ∀ i,numdenWidth (d i)≤W) (h0 : numdenWidth (0:ℚ)≤W)
    (l : List (Fin k)) : Bounded W (filter d l).2 := by
  induction l with
  | nil => simp [Bounded,filter]
  | cons i l ih =>
    exact cat (a:=[.less 0 (d i)]) (b:=(filter d l).2) (by simp [Bounded,Op.registers,h0,hd]) ih

private theorem best_width {a d : Fin k → ℚ} (ha : ∀ i,numdenWidth (a i)≤W)
    (hd : ∀ i,numdenWidth (d i)≤W) (ratio : ∀ i,numdenWidth (a i/d i)≤W)
    (o : Option (Fin k)) (l : List (Fin k)) : Bounded W (best a d o l).2 := by
  induction l generalizing o with
  | nil => cases o <;> simp [Bounded,best]
  | cons i l ih =>
    cases o with
    | none => exact ih _
    | some j =>
      simp only [best]
      apply cat ?_ (ih _)
      simp [Bounded,Op.registers,hd,ha,ratio]

private theorem dependent_width {r : Fin (k+1) → Ray G} {a : Fin (k+1) → ℚ}
    {v : Fin (k+1) → ℚ × List Op} (h : Cells r a v W) : Bounded W (dependent r a v).2 := by
  let d := ConeSupportStreamBits.oriented r (fun i => (v i).1)
  have hd (i) : numdenWidth (d i)≤W := h.oriented i
  have ratio (i) : numdenWidth (a i/d i)≤W := (h.ratios i i).1
  have z : numdenWidth (0:ℚ)≤W := by simpa using small 0 (by decide) h.small
  have choose : Bounded W (select a d).2 := cat (filter_width hd z _) (best_width h.weights hd ratio none _)
  have trace := cat (prepare_width h) choose
  simp only [dependent,prepare_value]
  split
  · exact trace
  · rename_i j eqn
    apply cat trace
    simp only [retain]
    apply cat ?_ (allCells _ (fun i => ?_))
    · change Bounded W [.div (a j) (d j)]
      simp [Bounded,Op.registers,h.weights,ratio,hd]
    · let p := j.succAbove i
      have prod := (h.ratios j p).2.1
      have sub := (h.ratios j p).2.2
      change numdenWidth ((a j/d j)*d p)≤W at prod
      change numdenWidth (a p-(a j/d j)*d p)≤W at sub
      change Bounded W [.mul (a j/d j) (d p),.sub (a p) ((a j/d j)*d p)]
      simp [Bounded,Op.registers,h.weights,hd,ratio,prod,sub]

private theorem insert_width {M : ℕ} (B : Basis G) (z : Ray G × ℚ) (W : ℕ)
    (hs : 3≤W) (hg : 100*(2+G.nE)^3≤W) (hm : M≤W)
    (hb : ∀ i,numdenWidth (B.weight i)≤W) (hz : numdenWidth z.2≤W)
    (hd : StreamInputRegisters.Dependent B z M) : Bounded W (StreamingPivotExecution.insert B z).2 := by
  let rs : Fin (B.size+1) → Ray G := Fin.cons z.1 B.ray
  let a : Fin (B.size+1) → ℚ := Fin.cons z.2 B.weight
  have old : Bounded W (BasisProjectionExecution.run B z.1).2 :=
    fun e he q hq => (BasisProjectionExecution.registers B z.1 e he q hq).trans hg
  have weights (i : Fin (B.size+1)) : numdenWidth (a i)≤W := by
    exact Fin.cases (motive:=fun i => numdenWidth (a i)≤W) (by simpa [a] using hz)
      (fun j => by simpa [a] using hb j) i
  simp only [StreamingPivotExecution.insert,BasisProjectionExecution.value]
  unfold StreamInputRegisters.Dependent at hd
  cases pos : (locate B z.1).1 with
  | outside _ =>
    apply cat old
    apply allCells
    intro i
    change Bounded W [.entry (a i)]
    simp [Bounded,Op.registers,weights]
  | inside q ok =>
    rw [pos] at hd
    obtain ⟨hq,hv,hsum,_,hnext⟩ := hd
    apply cat old
    apply dependent_width
    change Cells rs a (signed q) W
    have dirs (i) := hv i
    have eq := signed_value q
    refine ⟨hs,weights,?_,?_,?_,?_,?_,?_⟩
    · intro i
      refine Fin.cases (motive:=fun j => Bounded W (signed q j).2) ?_ (fun j => ?_) i
      · have one : numdenWidth (1:ℚ)≤W := by simpa using small 1 (by decide) hs
        simp [signed,Bounded,Op.registers,one]
      · have hi := (hq j).trans hm
        simp [signed,Bounded,Op.registers,fneg,hi]
    · intro i
      exact (congrFun eq i).symm ▸ (hv i).1.trans hm
    · rw [eq]
      exact fun i => (dirs i).2.1.trans hm
    · intro i
      rw [congrFun eq i]
      exact (dirs i).2.2.trans hm
    · intro l hl
      simpa only [fun i => congrFun eq i,rs] using (hsum l hl).trans hm
    · rw [eq]
      exact fun j i => ⟨(hnext j i).1.trans hm,(hnext j i).2.1.trans hm,(hnext j i).2.2.trans hm⟩

private theorem stream {M W : ℕ} (rows : Pool G)
    (h : StreamInputRegisters.Stream rows M) (hm : M≤W) (hs : 3≤W)
    (hg : 100*(2+G.nE)^3≤W) (each : ∀ z∈rows,numdenWidth z.2≤W) :
    ∀ (part : Pool G), part <:+ rows → ∀ (pos : ∀ z∈part,0≤z.2), Bounded W (run part pos).2 := by
  intro part
  induction part with
  | nil => intros; simp [Bounded,run]
  | cons z zs ih =>
    intro sub pos
    let ok := fun t (ht : t∈zs) => pos t (List.mem_cons_of_mem _ ht)
    have tail : zs <:+ rows := (List.suffix_cons z zs).trans sub
    have widths := insert_width (solve zs ok).basis z W hs hg hm
      (fun i => (h.states zs tail ok i).trans hm) (each z (sub.sublist.subset List.mem_cons_self))
      (h.steps z zs sub ok).2
    simp only [run]
    apply cat (ih tail ok)
    simpa only [value] using widths

open private parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
open private positiveRows from Multiflow.Optimization.Pricing.DoubleCliqueOriginalPrimalPricing

private theorem complete {M W : ℕ} (rows : Pool G)
    (h : StreamInputRegisters.Stream (positiveRows rows) M) (hm : M≤W)
    (hs : 3≤W) (hg : 100*(2+G.nE)^3≤W) (each : ∀ z∈rows,numdenWidth z.2≤M)
    (nn : ∀ z∈positiveRows rows,0≤z.2) :
    (run (positiveRows rows) nn).1=(solve (positiveRows rows) nn).basis ∧
      Bounded W (run (positiveRows rows) nn).2 := by
  exact ⟨value ..,stream _ h hm hs hg (fun z hz => (each z (List.mem_filter.mp hz).1).trans hm)
    _ ⟨[],rfl⟩ nn⟩

set_option maxHeartbeats 1200000 in
/-- Erasure and all operand widths on the actual parsed positive pool,
before and after doubling the physical capacities. -/
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE → ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      let cert := RoundedOriginalSolver.certificate hn hm t
      let ps := (parsed t cert.val cert.property).value.val
      let rows := positiveRows (pool t cert.val.pathDen ps)
      ∀ nn : ∀ z∈rows,0≤z.2,
        (run rows nn).1=(solve rows nn).basis ∧
        Bounded (C*(InputPolynomial.input G c)^k) (run rows nn).2 := by
  obtain ⟨C,k,bound⟩ := StreamInputRegisters.both
  refine ⟨C+100,k+3,?_⟩
  intro n m hn hm G c t ht
  let S := InputPolynomial.input G c
  have s : 1≤S := by unfold S InputPolynomial.input; omega
  have room : C*S^k ≤ (C+100)*S^(k+3) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right s (by omega))
  have graph : 100*(2+G.nE)^3≤(C+100)*S^(k+3) :=
    Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by unfold S InputPolynomial.input; omega) 3).trans
      (Nat.pow_le_pow_right s (by omega)))
  have hs : 3≤(C+100)*S^(k+3) := by
    have q := Nat.one_le_pow (k+3) S s
    have le := Nat.mul_le_mul_left (C+100) q
    omega
  have width : StreamInputRegisters.Registers hn hm t (C*S^k) := by
    rcases ht with eq|eq <;> subst t
    · exact (bound hn hm G c).1
    · exact (bound hn hm G c).2
  dsimp only
  intro nn
  exact complete _ width.2.2.2.2 room hs graph width.2.2.2.1 nn

end Multiflow.DoubleClique.StreamingPivotExecution
