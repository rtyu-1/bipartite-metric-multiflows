import Multiflow.Complexity.Registers.DoubleCliqueGridReadBits

/-! If the grid test misses, the solver turns the checked rows into a pool
of physical path and slack columns. The path coefficients have denominator
dividing the certificate denominator. Slack uses one extra factor of two.
Feasibility bounds even the partial edge sums used to form these slacks. -/
namespace Multiflow.DoubleClique.InitialPoolBits
open CompactTightSystem GeneratorAssembly RawPaths CapacityRays Island.EdgePriceQuery
open Multiflow.AlgorithmArithmeticCG (Fits)
open private reduced_le loadUnits_le sublist_loadUnits_le uses_some_edge row_le_loadUnits
  from Multiflow.Complexity.Registers.DoubleCliquePathBitSize
open private parsed from Multiflow.Optimization.Rounding.DoubleCliqueGridReweight
open private finishStart from Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction
variable {n m : ℕ} {G : Network n m}

private theorem ratio_fits {x d B : ℕ} (pos : 0<d) (small : x≤2^B) (den : d≤2^B) :
    Fits B ((x:ℚ)/d) := by
  obtain ⟨hn,hd⟩ := reduced_le x d pos
  refine ⟨?_,hd.trans den⟩
  rw [←Int.natCast_natAbs]
  exact_mod_cast hn.trans small

private theorem den_dvd (x d : ℕ) : ((x:ℚ)/d).den ∣ d := by
  have eq : (x:ℚ)/d = Rat.divInt (x:ℤ) (d:ℤ) := by simp [Rat.divInt_eq_div]
  rw [eq]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

def Registers (B : ℕ) (c : E G → ℕ) (den : ℕ) (ps : Counts G) : Prop :=
  (∀ part : Counts G, part.Sublist ps → ∀ e,
    let load := loadUnits part e
    let flow := (load:ℚ)/den
    let unused := (c e:ℚ)-flow
    load≤2^B ∧ Fits B flow ∧ Fits B unused ∧ Fits B (unused/2)) ∧
  ∀ z∈pool c den ps, Fits B z.2 ∧ z.2.den ∣ 2*den

theorem pool_registers (H L : ℕ) (c : E G → ℕ) (d : ℕ) (ps : Counts G)
    (dp : 0<d) (hd : d≤2^H) (hc : ∀ e,c e≤2^L) (feas : Feasible G c (interpret d ps)) :
    Registers (H+L+1) c d ps := by
  let B := H+L+1
  have d2p : 0<2*d := by omega
  have d2 : 2*d≤2^B := by
    change _ ≤ 2^(H+L+1)
    rw [pow_succ,Nat.mul_comm 2 d]
    exact Nat.mul_le_mul_right 2 (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have den : d≤2^B := (by omega : d≤2*d).trans d2
  have capDen (e) : d*c e ≤ 2^B := by
    calc
      _ ≤ 2^H*2^L := Nat.mul_le_mul hd (hc e)
      _ = 2^(H+L) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [B]; omega)
  have regs (part : Counts G) (sub : part.Sublist ps) (e) :
      let x := loadUnits part e
      let t := d*c e-x
      x≤2^B ∧ Fits B ((x:ℚ)/d) ∧
        (c e:ℚ)-(x:ℚ)/d = (t:ℚ)/d ∧
        ((c e:ℚ)-(x:ℚ)/d)/2 = (t:ℚ)/(2*d:ℕ) ∧ t≤2^B := by
    let x := loadUnits part e
    let t := d*c e-x
    have fit : x≤d*c e := (sublist_loadUnits_le sub e).trans (loadUnits_le dp feas e)
    have num : (t:ℚ) = (d:ℚ)*c e-x := by simp only [t,Nat.cast_sub fit,Nat.cast_mul]
    have dNZ : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
    have diff : (c e:ℚ)-(x:ℚ)/d = (t:ℚ)/d := by rw [num]; field_simp; ring
    refine ⟨fit.trans (capDen e),ratio_fits dp (fit.trans (capDen e)) den,diff,?_,
      (Nat.sub_le _ _).trans (capDen e)⟩
    change ((c e:ℚ)-(x:ℚ)/d)/2=(t:ℚ)/_
    rw [diff]
    push_cast
    ring
  constructor
  · intro part sub e
    obtain ⟨x,flow,diff,half,t⟩ := regs part sub e
    exact ⟨x,flow,diff ▸ ratio_fits dp t den,half ▸ ratio_fits d2p t d2⟩
  · intro z hz
    rcases List.mem_append.mp hz with hp|hs
    · obtain ⟨p,hmem,rfl⟩ := List.mem_map.mp hp
      obtain ⟨e,use⟩ := uses_some_edge p.1
      have num := (row_le_loadUnits hmem use).trans ((loadUnits_le dp feas e).trans (capDen e))
      exact ⟨ratio_fits dp num den,(den_dvd p.2 d).trans (dvd_mul_left _ _)⟩
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hs
      obtain ⟨_,_,_,half,t⟩ := regs ps (List.Sublist.refl ps) e
      change Fits B (slackAmount c d ps e) ∧ (slackAmount c d ps e).den ∣ 2*d
      unfold slackAmount
      rw [half]
      exact ⟨ratio_fits d2p t d2,den_dvd ..⟩

/-- All ray weights can be carried on the single grid twice the path
denominator. Their magnitudes cost only the original capacity bit length. -/
theorem pool_shared (H L : ℕ) (c : E G → ℕ) (d : ℕ) (ps : Counts G)
    (dp : 0<d) (hd : d≤2^H) (hc : ∀ e,c e≤2^L) (feas : Feasible G c (interpret d ps)) :
    ∀ z∈pool c d ps, z.2.den ∣ 2*d ∧ |z.2|≤(2:ℚ)^L := by
  intro z mem
  refine ⟨((pool_registers H L c d ps dp hd hc feas).2 z mem).2,?_⟩
  rw [abs_of_nonneg (pool_nonnegative c d ps feas z mem)]
  rcases List.mem_append.mp mem with hp|hs
  · obtain ⟨p,hmem,rfl⟩ := List.mem_map.mp hp
    obtain ⟨e,use⟩ := uses_some_edge p.1
    have small := (row_le_loadUnits hmem use).trans ((loadUnits_le dp feas e).trans
      (Nat.mul_le_mul_left d (hc e)))
    change (p.2:ℚ)/d ≤ _
    apply (div_le_iff₀ (by exact_mod_cast dp : (0:ℚ)<d)).mpr
    rw [mul_comm]
    exact_mod_cast small
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hs
    change ((c e:ℚ)-(loadUnits ps e:ℚ)/d)/2 ≤ _
    have diff := sub_le_self (c e:ℚ) (by positivity : 0≤(loadUnits ps e:ℚ)/d)
    have cap : (c e:ℚ) ≤ (2:ℚ)^L := by exact_mod_cast hc e
    linarith [show 0 ≤ (c e:ℚ) from Nat.cast_nonneg _]

/-- Both the grid test and the frame initializer parse the same input rows.
Consequently the pool bounds refer to the initializer's actual input as well. -/
theorem frame_parse_eq (c : E G → ℕ) (a : Answer G) (ok : a.check c=true) :
    (RawParseWork.parseWithWork G a.paths).value=some (parsed c a ok).value.val :=
  (RawParseWork.parse_spec G a.paths).1.trans (parsed c a ok).value.property.1

/-- The start stored by the capacity fallback comes from the measured
basis on these same parsed rows, before the cone descent begins. -/
theorem frame_from_rows (c : E G → ℕ) (even : InnerEuler G c) (a : CapacityReduction.Fractional G)
    (ok : a.check c = true) (ps : Counts G) (read : RawPaths.parse G a.paths=some ps)
    (feas : Feasible G c (interpret a.pathDen ps)) (adm : Admissible G a.price)
    (opt : value (interpret a.pathDen ps)=dualCost G c a.price) :
    (SparseCapacityReduction.prepareCone c even a ok).setup.value =
      (measuredStart (measuredBasis c a.pathDen ps a.price feas adm opt).value even).value := by
  have finish (rows : Option (Counts G)) (eq : rows = RawPaths.parse G a.paths) :
      (finishStart c even a ok rows eq).value =
      (measuredStart (measuredBasis c a.pathDen ps a.price feas adm opt).value even).value := by
    have same : rows = some ps := eq.trans read
    cases rows with
    | none => cases same
    | some xs =>
      obtain rfl := Option.some.inj same
      rfl
  exact finish _ _

/-- The inputs to the actual fractional fallback. Parsing the same checked
records in the frame initializer gives this very row list. -/
theorem physical_pool (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) (Finset.univ.sup c).size
    let cert := RoundedOriginalSolver.certificate hn hm c
    let ps := (parsed c cert.val cert.property).value.val
    Registers (H+(Finset.univ.sup c).size+1) c cert.val.pathDen ps := by
  obtain ⟨pos,den,_⟩ := CompactDecodeBits.physical_weights hn hm c
  apply pool_registers _ _ _ _ _ pos den
  · exact fun e => (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
  · exact (parsed _ _ _).value.property.2.1

theorem general_pool (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    let L := (Finset.univ.sup c).size+1
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) L
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let cert := RoundedOriginalSolver.certificate hn hm d
    let ps := (parsed d cert.val cert.property).value.val
    Registers (H+L+1) d cert.val.pathDen ps := by
  obtain ⟨pos,den,_⟩ := CompactDecodeBits.general_weights hn hm c
  apply pool_registers _ _ _ _ _ pos den
  · intro e
    rw [StrongSparseSpectrum.doubledTable_eq,pow_succ]
    change 2*c e ≤ _
    rw [Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ ((Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le)
  · exact (parsed _ _ _).value.property.2.1

/-- A common grid and a magnitude bound for the actual support-pivot input
on the doubled physical graph. -/
theorem general_shared (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    let L := (Finset.univ.sup c).size+1
    let H := CompactRecoveryBits.weightBits (rowCount G) (colCount G) L
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let cert := RoundedOriginalSolver.certificate hn hm d
    let ps := (parsed d cert.val cert.property).value.val
    let D := 2*cert.val.pathDen
    0<D ∧ D≤2^(H+1) ∧ ∀ z∈pool d cert.val.pathDen ps,z.2.den∣D ∧ |z.2|≤(2:ℚ)^L := by
  obtain ⟨pos,den,_⟩ := CompactDecodeBits.general_weights hn hm c
  refine ⟨Nat.mul_pos (by decide) pos,?_,?_⟩
  · rw [pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ den
  · apply pool_shared _ _ _ _ _ pos den
    · intro e
      rw [StrongSparseSpectrum.doubledTable_eq,pow_succ]
      change 2*c e ≤ _
      rw [Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left _ ((Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le)
    · exact (parsed _ _ _).value.property.2.1

end Multiflow.DoubleClique.InitialPoolBits
