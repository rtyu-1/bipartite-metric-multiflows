import Multiflow.Complexity.Registers.DoubleCliqueLabelReadoutBits
import Multiflow.Complexity.Recursion.DoubleCliqueLeafProbeBounds
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! The scalar query reads one final rounded point, converts its coordinates
into distances to terminals, and tests a common threshold. It returns the
winning label and its integral bill. The recursion only has to supply the
already established bound on the final Newton point and the probe capacities. -/
namespace Multiflow.DoubleClique.ScalarReadRegisters
open Multiflow.AlgorithmArithmeticSparse OptimizedPricing SparseNewton SparseNewton.Barrier SparseValue
open RecursivePriceScope RecursiveRoundedPriceBits CoordinateDistances Threshold
open Island Island.EdgePriceQuery InputPolynomial
open Multiflow.AlgorithmArithmeticCG (Fits)
open private from_sizes from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
open private entry_sparseTable from Multiflow.Model.TerminalMetrics.DoubleCliqueCoordinateDistances
open private absFit difference one from Multiflow.Complexity.Registers.DoubleCliqueLabelReadoutBits
open private minimum minimum_spec from Multiflow.Complexity.Pricing.DoubleCliqueThresholdSearch
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
variable {n m : ℕ} {G : Network n m}

private theorem siteBound (p q : Site n m) : siteDist p q ≤ 4 := by
  cases p <;> cases q <;> simp [siteDist,leftPrice,rightPrice] <;> split_ifs <;> decide

/-- For an arbitrary threshold, including those losing to a later candidate,
bound each integer score term and any partial sum of the evaluated edges. -/
def Scores (c : Fin G.nE → ℕ) (P : Fin G.nV → RatPoint n m) (W : ℕ) : Prop :=
  ∀ t : ℚ, let term := fun e : Fin G.nE => siteDist ((P (G.edge e).1).round t) ((P (G.edge e).2).round t)*c e
    (∀ e, (term e).size≤W) ∧ (∀ es : Finset (Fin G.nE), (∑ e ∈ es,term e).size≤W) ∧
    (score G P c t).size≤W

private theorem count_bits {z W : ℕ} (small : z≤W) : z.size≤W :=
  (Nat.size_le.mpr Nat.lt_two_pow_self).trans small

private theorem scores (c : Fin G.nE → ℕ) (P : Fin G.nV → RatPoint n m)
    {U : ℕ} (cap : ∀e,c e≤U) (W : ℕ)
    (termRoom : 4*U≤W) (sumRoom : G.nE*(4*U)≤W) : Scores c P W := by
  intro t
  let term := fun e : Fin G.nE => siteDist ((P (G.edge e).1).round t) ((P (G.edge e).2).round t)*c e
  have entry (e) : term e ≤ 4*U := Nat.mul_le_mul (siteBound ..) (cap e)
  have sumBound (es : Finset (Fin G.nE)) : ∑ e ∈ es,term e ≤ W := calc
    _ ≤ ∑ _e ∈ es,4*U := Finset.sum_le_sum fun e _ => entry e
    _ = es.card*(4*U) := by simp
    _ ≤ _ := (Nat.mul_le_mul_right _ (by simpa using es.card_le_univ : es.card≤G.nE)).trans sumRoom
  exact ⟨fun e => count_bits ((entry e).trans termRoom),fun es => count_bits (sumBound es),
    count_bits (by simpa only [score] using sumBound Finset.univ)⟩

/-- Includes the negative-difference and absolute-value temporaries before
filtering, every terminal distance compared by the nearest-name scan, the
two truncations at zero, and the incumbent threshold for each suffix. -/
structure WitnessRegisters (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m)
    (c : Fin G.nE → ℕ) (W : ℕ) : Prop where
  coordinates : ∀i v, numdenWidth (p.coordinates i v)≤W
  axes : ∀i u v, let d := p.coordinates i u-p.coordinates i v
    numdenWidth d≤W ∧ numdenWidth (-d)≤W ∧ numdenWidth |d|≤W
  distanceScan : ∀ is u v, numdenWidth (distanceWithWork is p.coordinates u v).1≤W
  terminalTable : ∀ t v, let d := sparseTableDistance (sparseTable G p.coordinates) t v
    numdenWidth d≤W ∧ numdenWidth (1-d)≤W ∧ numdenWidth (max 0 (1-d))≤W
  rounding : ∀u : Fin G.nV, let pt := (p.points hn hm)[u]
    numdenWidth pt.x≤W ∧ numdenWidth pt.y≤W ∧ numdenWidth (pt.x-pt.y)≤W ∧
    numdenWidth (pt.y-pt.x)≤W ∧ numdenWidth |pt.x-pt.y|≤W ∧ numdenWidth (pt.x+pt.y)≤W
  candidates : let P := fun u : Fin G.nV => (p.points hn hm)[u]
    (∀ t ∈ Threshold.candidates P,numdenWidth t≤W) ∧ numdenWidth (search G P c)≤W ∧
    ∀ qs : List ℚ, qs <:+ Threshold.candidates P →
      let best := minimum (score G P c) qs
      numdenWidth best.θ≤W ∧ best.cost.size≤W
  scoring : Scores c (fun u : Fin G.nV => (p.points hn hm)[u]) W

private theorem witness (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    {K W : ℕ} (known : ∀i v,Fits K (p.coordinates i v)) (room : 4*K+8≤W)
    (scoring : Scores c (fun u : Fin G.nV => (p.points hn hm)[u]) W) : WitnessRegisters p hn hm c W := by
  let D := K+K+1
  let J := D+1
  let P := fun u : Fin G.nV => (p.points hn hm)[u]
  have trace := LabelReadoutBits.readout p hn hm c K known
  have kd : K+1≤W := by omega
  have dd : D+1≤W := by unfold D; omega
  have jd : J+1≤W := by unfold J D; omega
  have pd : J+J+1+1≤W := by unfold J D; omega
  obtain ⟨cmp,breaks,final⟩ := trace.thresholds
  refine ⟨fun i v => (fits_length (known i v)).trans kd,?_,fun is u v => (fits_length (trace.scan is u v)).trans dd,
    ?_,?_,?_,scoring⟩
  · intro i u v
    have h := trace.axis i u v
    exact ⟨(fits_length h).trans dd,(fits_length h.opposite).trans dd,(fits_length (absFit h)).trans dd⟩
  · intro t v
    let d := sparseTableDistance (sparseTable G p.coordinates) t v
    have f : Fits D d := by
      unfold d sparseTableDistance
      rw [entry_sparseTable]
      exact trace.scan _ _ _
    have trunc : Fits J (1-d) := by simpa only [Nat.zero_add] using difference (one 0) f
    have top : Fits J (max 0 (1-d)) := by
      rcases le_total 0 (1-d) with h|h
      · simpa only [max_eq_right h] using trunc
      · rw [max_eq_left h]
        exact (show Fits 0 0 by norm_num [Fits]).widen (Nat.zero_le _)
    exact ⟨(fits_length f).trans dd,(fits_length trunc).trans jd,(fits_length top).trans jd⟩
  · intro u
    have xy := trace.point u
    have h := cmp u
    exact ⟨(fits_length xy.1).trans jd,(fits_length xy.2).trans jd,(fits_length h.1).trans pd,
      (fits_length h.2.1).trans pd,(fits_length (absFit h.1)).trans pd,(fits_length h.2.2).trans pd⟩
  · refine ⟨fun t mem => (fits_length (breaks t mem)).trans pd,(fits_length final).trans pd,?_⟩
    intro qs sub
    let best := minimum (score G P c) qs
    obtain ⟨sel,eqn,_,_⟩ := minimum_spec (score G P c) qs
    have chosen : Fits (J+J+1) best.θ := by
      rcases sel with h|h
      · change Fits _ (minimum _ qs).θ; rw [h]; exact one _
      · exact breaks _ (sub.sublist.subset h)
    exact ⟨(fits_length chosen).trans pd,eqn ▸ (scoring best.θ).2.2⟩

/-- The point and the returned pair are the ones in the executable scalar
report. The last field also includes every partial sum of the final bill. -/
def Registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (W : ℕ) : Prop :=
  let x := (RoundedWork.pricePoint G (cp G c) (ratio c)).value
  let out := (RoundedScalar.report hn hm c).value
  (∀i : Fin (dim G), numdenWidth x[i.val]≤W) ∧ out.2.size≤W ∧
  ∀ ok : ∀ r∈rows G,0≤slack r x, let p := readPrices x ok
    out = (p.witness hn hm c,bill c (p.witness hn hm c)) ∧
    (∀e, numdenWidth (p.lengths e)≤W) ∧ WitnessRegisters p hn hm c W ∧
    (∀es : Finset (Fin G.nE), (∑ e∈es,c e*edgeLength out.1 e).size≤W)

theorem registers (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) {B U W : ℕ}
    (endPoint : let x := (RoundedWork.pricePoint G (cp G c) (ratio c)).value
      ∀i : Fin (dim G), numdenWidth x[i.val]≤B)
    (room : 4*(B+3)+8≤W) (cap : ∀e,c e≤U)
    (termRoom : 4*U≤W) (sumRoom : G.nE*(4*U)≤W) :
    Registers hn hm c W := by
  let x := (RoundedWork.pricePoint G (cp G c) (ratio c)).value
  let out := (RoundedScalar.report hn hm c).value
  have wid := fun i => (endPoint i).trans (by omega : B≤W)
  have term (e) : c e*edgeLength out.1 e≤4*U :=
    (Nat.mul_le_mul (cap e) (edgeLength_le_four ..)).trans_eq (Nat.mul_comm ..)
  have billPart (es : Finset (Fin G.nE)) : ∑e∈es,c e*edgeLength out.1 e≤W := calc
    _ ≤ ∑_e ∈ es,4*U := Finset.sum_le_sum fun e _ => term e
    _ = es.card*(4*U) := by simp
    _ ≤ _ := (Nat.mul_le_mul_right _ (by simpa using es.card_le_univ : es.card≤G.nE)).trans sumRoom
  have endBill : out.2=bill c out.1 := rfl
  refine ⟨wid,?_,?_⟩
  · change out.2.size≤W
    rw [endBill]; exact count_bits (by simpa [bill] using billPart Finset.univ)
  · intro ok
    have all (i : Fin (dim G)) : Fits B x[i.val] := from_sizes ((le_max_left ..).trans (endPoint i))
      ((le_max_right ..).trans (endPoint i))
    exact ⟨rfl,fun e => wid (index G (.inl e)),
      witness _ hn hm c (LabelReadoutBits.signed_coordinates x ok B all) room
        (scores _ _ cap _ termRoom sumRoom),fun es => count_bits (billPart es)⟩

/-- A recursive report carries its own metered endpoint, including the last
Newton state. In this interface it suffices to know its graph envelope and
the per-edge bound satisfied by the actual probes. -/
theorem of_price {S W : ℕ} {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ}
    (p : Price S G hn hm c) (cap : ∀e,c e≤4*G.nE+1) (room : 4*stateBits S+32≤W) :
    Registers hn hm c W := by
  have endPoint (i : Fin (dim G)) :
      numdenWidth (RoundedWork.pricePoint G (cp G c) (ratio c)).value[i.val]≤stateBits S := by
    rw [p.report.endpoint]
    exact ((p.report.hotState (RoundedSchedule.pricingSteps G (ratio c)) le_rfl i).1).trans p.encoding.1
  have edges : G.nE≤lifted S := (Nat.le_add_right _ _ : G.nE≤dim G).trans p.encoding.2
  let u := lifted S
  have lower : 16*u*(1+u) ≤ stateBits S :=
    Nat.mul_le_mul (by omega : 16*u ≤ 400000*u) (Nat.le_self_pow (by decide : 2≠0) (1+u))
  have first : 4*(4*u+1)≤4*stateBits S+32 := by nlinarith only [lower,Nat.zero_le (u*u),Nat.zero_le u]
  have second : u*(4*(4*u+1))≤4*stateBits S+32 := by nlinarith only [lower,Nat.zero_le (u*u),Nat.zero_le u]
  exact registers hn hm c endPoint (by omega) cap
    ((Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 edges) 1)).trans (first.trans room))
    ((Nat.mul_le_mul edges (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 edges) 1))).trans
      (second.trans room))

theorem original_polynomial :
    ∃ C k : ℕ, ∀ {a b : ℕ} (G : Network a b) (c : Fin G.nE → ℕ)
      {n m : ℕ} (H : Network n m) (hn : 0<n) (hm : 0<m) (d : Fin H.nE → ℕ),
      Price (leafSpace (GeneratorRootBits.rootSize G)) H hn hm d → (∀e,d e≤4*H.nE+1) →
      Registers hn hm d (C*(input G c)^k) := by
  obtain ⟨A,k,poly⟩ := InputPolynomial.full_polynomial
  refine ⟨4*A+32,k,?_⟩
  intro a b G c n m H hn hm d price cap
  let S := leafSpace (GeneratorRootBits.rootSize G)
  have raw := poly G c 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have prep := (PolynomialWidths.price_covers (GeneratorRootBits.rootSize G)).2.1
  have st : stateBits S≤prepareBits S := by unfold prepareBits inputBits; omega
  have bound : stateBits S ≤ A*(input G c)^k := st.trans (prep.trans ((le_max_right ..).trans raw))
  have p : 1 ≤ (input G c)^k := one_le_pow₀ (by unfold input; omega)
  apply of_price price cap
  rw [Nat.add_mul,Nat.mul_assoc]
  change 4*stateBits S+32 ≤ _
  omega

end Multiflow.DoubleClique.ScalarReadRegisters
