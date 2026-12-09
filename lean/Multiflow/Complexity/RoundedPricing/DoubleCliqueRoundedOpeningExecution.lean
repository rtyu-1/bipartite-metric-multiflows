import Multiflow.Complexity.Pricing.DoubleCliqueProjectionArithmeticInput
import Multiflow.Complexity.Registers.DoubleCliqueMovingSelectionExecution
import Multiflow.Complexity.Registers.DoubleCliqueOriginalSearchWrites
import Multiflow.Complexity.Registers.DoubleCliquePreparedRowExecution
import Multiflow.Complexity.Pricing.DoubleCliqueThresholdExecution
import Multiflow.Complexity.Registers.DoubleCliqueLabelExecution

/-! Tie the projection, query, certificate, grid and readout records to each
call of the metered original-graph search, including its stopping call. -/
namespace Multiflow.DoubleClique.RoundedOpeningExecution
open OptimizedPricing ProjectionQueryBits ProjectionSearchBits InputPolynomial
open private one_width from Multiflow.Complexity.Registers.DoubleCliqueOriginalSearchWrites
variable {n m : ℕ} {G : Network n m}

structure Visit (hn : 0<n) (hm : 0<m) (t : Fin G.nE→ℕ) (a : ProjectionExecution.Visit G)
    (W : ℕ) : Prop where
  projection :
    let tape := ProjectionArithmeticExecution.run t a.rays
    let actual := RawPriceProjection.directionWithWork t a.rays
    tape.1 = ProjectionArithmeticExecution.payload actual.1 ∧
      ProjectionArithmeticExecution.work tape.2 ≤ actual.2 ∧
      ∀ op∈tape.2, ∀ x∈op.registers, numdenWidth x≤W
  moving :
    ∃ w≤W, MovingSelectionExecution.Round hn hm (queryAt t a.rays) w (RawPriceProjection.direction t a.rays)
  candidates : RoundedActualReads.Scan (queryAt t a.rays) hn hm W (RawPriceProjection.direction t a.rays)
  certificate : ∀ x∈OriginalSearchWrites.queryEvents hn hm (queryAt t a.rays), numdenWidth x≤W
  labels :
    let b := queryAt t a.rays
    (RoundedGridReply.reply hn hm b).label = (DistanceExecution.prices G b).witness hn hm b ∧
      ∃ w≤W, DistanceExecution.DecodeBound G b (max w 3) ∧
        DistanceExecution.TableBound G b w ∧ LabelExecution.AtQuery hn hm G b w ∧
        ∃ v≤w, ThresholdExecution.Report hn hm b v
  peeling : ∃ w≤W, GridPathReadBits.Registers hn hm (queryAt t a.rays) w

/-- Uniformly bound all of these records for the same actual query, with a
single budget chosen before the input or the capacity mode. -/
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c t : Fin G.nE→ℕ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      ∀ a∈RoundedOracleVisits.measuredSites hn hm t, Visit hn hm t a (C*(input G c)^k) := by
  obtain ⟨A,i,stages⟩ := RoundedRunBounds.original
  obtain ⟨B,j,project⟩ := ProjectionArithmeticExecution.original
  obtain ⟨D,l,move⟩ := MovingSelectionExecution.original
  let K := max i (max j l)
  refine ⟨A+B+D+3,K,?_⟩
  intro n m hn hm G c t mode a reached
  rw [RoundedOracleVisits.sites_eq] at reached
  let S := input G c
  have pos : 0<S := by unfold S input; omega
  have g (p : ℕ) (h : p≤K) : S^p≤S^K := Nat.pow_le_pow_right pos h
  have hi := g i (Nat.le_max_left ..)
  have hj := g j ((Nat.le_max_left ..).trans (Nat.le_max_right ..))
  have hl := g l ((Nat.le_max_right ..).trans (Nat.le_max_right ..))
  let W := (A+B+D+3)*S^K
  have sa : A*S^i+3≤W := by
    have grow := Nat.mul_le_mul_left A hi
    have power := pow_pos pos K
    dsimp only [W]
    simp only [Nat.add_mul]
    omega
  have sb : B*S^j≤W := Nat.mul_le_mul (by omega) hj
  have sd : D*S^l≤W := Nat.mul_le_mul (by omega) hl
  let h := stages hn hm G c
  obtain ⟨w,hw,reader⟩ := h.label
  have read := (reader t mode a reached).1
  obtain ⟨v,hv,pr⟩ := h.pathGrid
  have projected := project hn hm G c t mode a reached
  have scan := h.candidates t mode a reached
  have distance := DistanceExecution.outer h t mode a reached
  have threshold := ThresholdExecution.of_registers read
  let ww := A*S^i
  change Visit hn hm t a W
  change w≤ww at hw
  change v≤ww at hv
  have room : ww≤W := by dsimp only [ww]; omega
  refine ⟨⟨projected.1,ProjectionArithmeticExecution.charge ..,
    fun op ho x hx => (projected.2 op ho x hx).trans sb⟩,⟨_,sd,move hn hm G c t mode a reached⟩,
    scan.mono (by change ww≤W; dsimp [ww]; omega),?_,?_,⟨v,hv.trans (by change A*S^i≤W; omega),pr t mode a reached⟩⟩
  · intro x mem
    exact (one_width h t mode a reached x mem).trans (by change A*S^i+2≤W; omega)
  · exact ⟨(DistanceExecution.returned_labels hn hm _).2,
      ⟨ww,room,distance.1,distance.2,LabelExecution.outer h t mode a reached,
        ⟨w,hw,threshold⟩⟩⟩

end Multiflow.DoubleClique.RoundedOpeningExecution
