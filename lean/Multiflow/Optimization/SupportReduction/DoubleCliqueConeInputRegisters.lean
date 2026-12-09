import Multiflow.Complexity.Registers.DoubleCliqueConeExchangeBits
import Multiflow.Optimization.IntegerArithmetic.DoubleCliqueFastFloorBits
import Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

/-! A capacity decomposition descends through changes of basis and lifts the
answer back through the same changes. The modulus at every change is bounded
by the initial determinant. This gives one original-input polynomial for the
target updates, the scan for a pivot, the multiplier search, and the lifts. -/
namespace Multiflow.DoubleClique.ConeInputRegisters
open CapacityRays CapacityDecompositionBits Multiflow.Algorithm.ArithmeticCone
open Multiflow.AlgorithmArithmeticCG (Fits)
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private descend from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueShortConeRun
open private Bounded const add mul mono from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

variable {n m p : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private def nextPoint {f : Frame p} {b : Coords p} (s : ShortCone.Step f b) :=
  fun k : Fin p => (Vector.ofFn (nextCoords b s.W s.i f.d))[k]

private def liftValues {f : Frame p} {b : Coords p} (s : ShortCone.Step f b) (i j : Fin p)
    (nn : ∀ k,0≤nextPoint s k) : List ℚ :=
  let child := descend s.frame (nextPoint s) nn s.pool
  let t := child.rayCoords i s.i/(f.d:ℚ)
  [child.rayCoords i j,t,(s.W j:ℚ)*t,liftCoords (child.rayCoords i) s.W s.i f.d j]

/-- Rationals read or formed in one change of basis, including its return. -/
inductive Value (f : Frame p) (b : Coords p) (P : ShortPool.Pool f) (large : 1<f.d) : ℚ → Prop where
  | multiplier {x} (read : FastFloorBits.AtPivot f P large x) : Value f b P large x
  | ratio (j : Fin p) :
    Value f b P large (b j/((ShortCone.step f large P b).W j:ℚ))
  | product (j : Fin p) :
    Value f b P large (let s := ShortCone.step f large P b; (s.W j:ℚ)*(b s.i/(s.W s.i:ℚ)))
  | scale :
    Value f b P large (let s := ShortCone.step f large P b; (f.d:ℚ)*(b s.i/(s.W s.i:ℚ)))
  | next (j : Fin p) :
    Value f b P large (let s := ShortCone.step f large P b; nextCoords b s.W s.i f.d j)
  | candidate (xs : List (Fin p)) (i : Fin p) (u : ℚ)
      (selected : (best b (ShortCone.step f large P b).W xs).candidate=some (i,u)) :
    Value f b P large u
  | lift (i j : Fin p) (nn : ∀ k,0≤nextPoint (ShortCone.step f large P b) k)
      (x : ℚ) (mem : x ∈ liftValues (ShortCone.step f large P b) i j nn) : Value f b P large x

private def width (p B H : ℕ) :=
  FastFloorBits.width p H + 2*(4*p*H+H)+3*H+B+4

private theorem prepared {c : Fin G.nE → ℕ} (even : InnerEuler G c)
    (a : CapacityReduction.Fractional G) (ok : a.check c=true) (B : ℕ)
    (cap : ∀ e,c e≤2^B) {f b P}
    (v : Visit (SparseCapacityReduction.prepareCone c even a ok).setup.value f b P)
    (large : 1<f.d) {x : ℚ} (read : Value f b P large x) :
    let H := G.nE*(1+Nat.clog 2 G.nE)
    Fits (width G.nE B H) x := by
  let H := G.nE*(1+Nat.clog 2 G.nE)
  let W := width G.nE B H
  have data := ConeExchangeBits.prepared_rationals c even a ok B cap
  have liftBound : (4*G.nE*H+H)+(H+((4*G.nE*H+H)+H))+1 ≤ W := by dsimp [W,width]; omega
  have targets (j : Fin G.nE) := data.targets v large j
  change Fits W x
  cases read with
  | multiplier occ => exact (FastFloorBits.prepared_multiplier_bits c even a ok v large occ).widen (by change FastFloorBits.width G.nE H ≤ W; dsimp [W,width]; omega)
  | ratio j => exact (targets j).1.widen (by change B+H+H≤W; dsimp [W,width]; omega)
  | product j => exact (targets j).2.1.widen (by change H+(B+H+H)≤W; dsimp [W,width]; omega)
  | scale => exact (targets (ShortCone.step f large P b).i).2.2.1.widen (by change H+(B+H+H)≤W; dsimp [W,width]; omega)
  | next j => exact (targets j).2.2.2.widen (by change B+H≤W; dsimp [W,width]; omega)
  | candidate xs i u selected => exact (data.comparisons v large xs i _ selected).widen (by change B+H+H≤W; dsimp [W,width]; omega)
  | lift i j nn x mem =>
    have vals := data.returns v large i j nn
    simp only [liftValues,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact vals.1.widen (by change 4*G.nE*H+H≤W; omega)
    · exact vals.2.1.widen (by change 4*G.nE*H+H+H≤W; omega)
    · exact vals.2.2.1.widen (by change H+(4*G.nE*H+H+H)≤W; omega)
    · exact vals.2.2.2.widen liftBound

private theorem numeric :
    ∃ C k : ℕ, ∀ N : ℕ, width N (1+N) (N*(1+N))+1 ≤ C*(1+N)^k := by
  let s := fun N : ℕ => 1+N
  have positive (N) : 0<s N := by simp [s]
  have size : Bounded s (fun N => N) := ⟨1,1,by simp [s]⟩
  change Bounded s (fun N => width N (1+N) (N*(1+N))+1)
  unfold width FastFloorBits.width FastFloorBits.blockBits FastFloorBits.runBits
    FastFloorBits.affineBits Multiflow.Algorithm.ArithmeticDivision.FastMultiplier.precision
  repeat' first
    | with_reducible assumption
    | with_reducible apply const
    | with_reducible apply add positive
    | with_reducible apply mul

private theorem width_mono {p p' B B' H H' : ℕ} (hp : p≤p') (hb : B≤B') (hh : H≤H') :
    width p B H ≤ width p' B' H' := by
  unfold width FastFloorBits.width FastFloorBits.blockBits FastFloorBits.runBits
    FastFloorBits.affineBits Multiflow.Algorithm.ArithmeticDivision.FastMultiplier.precision
  gcongr

/-- A value of a pivot reached from the frame built from this input's
certificate. The bound also applies when the preceding grid test succeeds
and the solver has no need to open this decomposition. -/
def atCertificate (hn : 0<n) (hm : 0<m) (t : Fin G.nE → ℕ) (even : InnerEuler G t) (x : ℚ) : Prop :=
  let cert := RoundedOriginalSolver.certificate hn hm t
  let a := initial G cert.val
  let ok := check_initial G t cert.val cert.property
  let S := (SparseCapacityReduction.prepareCone t even a ok).setup.value
  ∃ (f : Frame G.nE) (b : Coords G.nE) (P : ShortPool.Pool f),
    Visit S f b P ∧ ∃ large : 1<f.d, Value f b P large x

/-- One pair of constants works for every observed pivot value, on the
original capacity table and on the table doubled by the quarter-grid solver. -/
theorem original_pivots :
    ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (hn : 0<n) (hm : 0<m) (c t : Fin G.nE → ℕ)
      (even : InnerEuler G t) (x : ℚ),
      (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      atCertificate hn hm t even x →
      max x.num.natAbs.size x.den.size ≤ C*(2+G.nV+G.nE+(Finset.univ.sup c).size)^k := by
  obtain ⟨C,k,bound⟩ := numeric
  refine ⟨C,k,?_⟩
  intro n m G hn hm c t even x mode read
  let B := (Finset.univ.sup c).size+1
  let H := G.nE*(1+Nat.clog 2 G.nE)
  let N := 1+G.nV+G.nE+(Finset.univ.sup c).size
  have cap (e) : t e≤2^B := by
    have base : c e≤2^(Finset.univ.sup c).size :=
      (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
    rcases mode with rfl|rfl
    · exact base.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · dsimp only [B]
      rw [StrongSparseSpectrum.doubledTable_eq,pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 base
  obtain ⟨f,b,P,visited,large,v⟩ := read
  have fit := prepared even _ _ B cap visited large v
  have mag : x.num.natAbs≤2^(width G.nE B H) := by exact_mod_cast (Int.natCast_natAbs _).le.trans fit.1
  have len := max_le ((Nat.size_le_size mag).trans_eq Nat.size_pow)
    ((Nat.size_le_size fit.2).trans_eq Nat.size_pow)
  have e : G.nE≤N := by dsimp [N]; omega
  have log : Nat.clog 2 G.nE ≤ G.nE := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp Nat.lt_two_pow_self.le
  have h := width_mono (p:=G.nE) (B:=B) (H:=H) (p':=N) (B':=1+N) (H':=N*(1+N)) e (by dsimp [B,N]; omega)
    (Nat.mul_le_mul e (Nat.add_le_add_left (log.trans e) 1))
  have eq : 1+N = 2+G.nV+G.nE+(Finset.univ.sup c).size := by dsimp [N]; omega
  exact (len.trans (Nat.add_le_add_right h 1)).trans ((bound N).trans_eq (by rw [eq]))

end Multiflow.DoubleClique.ConeInputRegisters
