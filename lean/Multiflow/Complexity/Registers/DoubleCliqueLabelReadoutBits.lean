import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate

/-! Between the rounded dual point and the integral label, the decoder
compares distances to terminals and tests a common rational threshold.
Taking a maximum only selects an already computed operand. Thus even the
partial scans use a fixed coordinate bound, independent of their length. -/
namespace Multiflow.DoubleClique.LabelReadoutBits

open OptimizedPricing SparseNewton SparseNewton.Barrier SparseValue CoordinateDistances Threshold
open Multiflow.AlgorithmArithmeticSparse (Vec)
open Multiflow.AlgorithmArithmeticCG (Fits)
open private decode from Multiflow.Optimization.Pricing.DoubleCliqueSparseValue
open private point nearest from Multiflow.Algorithm.PathRecovery.DoubleCliqueSparseWitness
open private mem_candidates from Multiflow.Complexity.Pricing.DoubleCliqueThresholdSearch
open private readInputFits from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedPriceCertificate
variable {n m : ℕ} {G : Network n m}

private theorem maximum {L : ℕ} {u v : ℚ} (hu : Fits L u) (hv : Fits L v) :
    Fits L (max u v) := by
  rcases le_total u v with h|h
  · simpa only [max_eq_right h] using hv
  · simpa only [max_eq_left h] using hu

private theorem absFit {L : ℕ} {x : ℚ} (hx : Fits L x) : Fits L |x| := by
  rcases le_total 0 x with h|h
  · simpa only [abs_of_nonneg h] using hx
  · simpa only [abs_of_nonpos h] using hx.opposite

private theorem zero (L : ℕ) : Fits L 0 :=
  (show Fits 0 0 by norm_num [Fits]).widen (Nat.zero_le _)

private theorem one (L : ℕ) : Fits L 1 :=
  (show Fits 0 1 by norm_num [Fits]).widen (Nat.zero_le _)

private theorem difference {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y) :
    Fits (a+b+1) (x-y) := by simpa only [sub_eq_add_neg] using hx.addends hy.opposite

theorem signed_coordinates (x : Vec (dim G)) (ok) (L : ℕ) (hx : ∀ j : Fin (dim G),Fits L x[j.val])
    (i : Coordinate n m) (v : Fin G.nV) : Fits (L+3) ((readPrices x ok).coordinates i v) := by
  simp only [readPrices,Fin.getElem_fin,Vector.getElem_ofFn,Equiv.symm_apply_apply,Fin.eta]
  unfold decode
  split
  · rename_i t _
    have h := terminalValue_bound i t
    have neat : Fits 0 ((terminalValue i t : ℤ):ℚ) := by
      constructor
      · simpa only [Rat.num_intCast,pow_zero,abs_le] using h
      · simp [Fits]
    exact neat.widen (by omega)
  · exact difference (hx _) (show Fits 2 (4:ℚ) by norm_num [Fits])

private theorem distance_fits {ι V : Type*} (is : List ι) (p : ι → V → ℚ) (u v : V)
    (K : ℕ) (hp : ∀ i w,Fits K (p i w)) : Fits (K+K+1) (distance is p u v) := by
  induction is with
  | nil => exact zero _
  | cons a as ih => exact maximum (absFit (difference (hp a u) (hp a v))) ih

structure Trace (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (K : ℕ) : Prop where
  axis : ∀ i u v,Fits (K+K+1) (p.coordinates i u-p.coordinates i v)
  scan : ∀ is u v,Fits (K+K+1) (distanceWithWork is p.coordinates u v).1
  point : let D := K+K+1
          ∀ u : Fin G.nV, Fits (D+1) (p.points hn hm)[u].x ∧ Fits (D+1) (p.points hn hm)[u].y
  thresholds : let J := (K+K+1)+1
               let P := fun u : Fin G.nV => (p.points hn hm)[u]
               (∀ u,Fits (J+J+1) ((P u).x-(P u).y) ∧ Fits (J+J+1) ((P u).y-(P u).x) ∧
                 Fits (J+J+1) ((P u).x+(P u).y)) ∧
               (∀ t∈candidates P,Fits (J+J+1) t) ∧ Fits (J+J+1) (search G P c)

theorem readout (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (K : ℕ) (hp : ∀ i v,Fits K (p.coordinates i v)) : Trace p hn hm c K := by
  let D := K+K+1
  let dst := sparseTableDistance (sparseTable G p.coordinates)
  have ds (t : Terminal n m) (v : Fin G.nV) : Fits D (dst t v) := by
    dsimp only [dst]
    rw [sparseTableDistance_eq]
    exact distance_fits _ _ _ _ _ hp
  let P := fun u : Fin G.nV => (p.points hn hm)[u]
  have pivot (t : Terminal n m) (v : Fin G.nV) : Fits (D+1) (max 0 (1-dst t v)) :=
    maximum (zero _) (by simpa only [Nat.zero_add] using difference (one 0) (ds t v))
  have xy (u) : Fits (D+1) (P u).x ∧ Fits (D+1) (P u).y := by
    simp only [P,SparseWitness.Prices.points,Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta,point]
    exact ⟨pivot _ _,pivot _ _⟩
  have cmp u := And.intro (difference (xy u).1 (xy u).2)
    (And.intro (difference (xy u).2 (xy u).1) ((xy u).1.addends (xy u).2))
  have cand t (ht : t ∈ candidates P) : Fits ((D+1)+(D+1)+1) t := by
    obtain ⟨u,a|b⟩ := ((mem_candidates P t).mp ht).2
    · exact a ▸ (cmp u).2.2
    · exact b ▸ absFit (cmp u).1
  refine ⟨fun i u v => difference (hp i u) (hp i v),fun is u v => ?_,xy,cmp,cand,?_⟩
  · rw [(distanceWithWork_spec is _ u v).1]
    exact distance_fits _ _ _ _ _ hp
  · rcases (search_minimum G P c).1 with eq|mem
    · change Fits _ (searchCounted G P c).θ
      rw [eq]; exact one _
    · exact cand _ mem

/-- The exact label read from the rounded end point of either type of
price query. Its bounds use the same input envelope as the Newton solver. -/
theorem rounded (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let p := objectiveVector G c
    let B := BoundedQuery.ratio G (BoundedQuery.upper c)
    let L := (2*BoundedQuery.upper c).size+1
    let x := RoundedSchedule.pricePoint G p B
    ∀ ok, Trace (readPrices x ok) hn hm c (RoundedPriceCertificate.readInputBits G B L+3) := by
  dsimp only
  intro ok
  exact readout _ hn hm c _ (signed_coordinates _ ok _ (readInputFits c).2.1)

end Multiflow.DoubleClique.LabelReadoutBits
