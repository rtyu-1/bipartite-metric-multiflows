import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticAdjugate
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialFarkas

/-! Decode a signed integer basis minor on the original physical LP. Compute
each basic numerator from the original right hand side once, assign zero to
the nonbasic arcs, then check all original unscaled balance/capacity rows.
Rank search and computation of the stored adjugate precede this decoder. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical
open Matrix AlgorithmCertificate AlgorithmCertificate.LP AlgorithmFlow AlgorithmArithmetic.Residue
variable {G : Instance}

structure Minor (G : Instance) where
  rank : Nat
  row : Fin rank → Row G
  column : Fin rank → Column G

def Minor.matrix (b : Minor G) := Matrix.of fun i j=>(b.column j).entry (b.row i)

structure CertifiedMinor (G : Instance) extends Minor G where
  denominator : Nat
  positive : 0<denominator
  determinant : denominator=toMinor.matrix.det.natAbs
  signed : Matrix (Fin rank) (Fin rank) ℤ
  adjugate : signed=if toMinor.matrix.det<0 then -toMinor.matrix.adjugate else toMinor.matrix.adjugate

variable (b : CertifiedMinor G)

theorem CertifiedMinor.left_identity : b.signed*b.matrix = (b.denominator:ℤ) • 1 := by
  rw [b.adjugate,b.determinant,Int.natCast_natAbs]
  split
  · rename_i h
    rw [abs_of_neg h,neg_mul,adjugate_mul,neg_smul]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h),adjugate_mul]

theorem CertifiedMinor.right_identity : b.matrix*b.signed = (b.denominator:ℤ) • 1 := by
  rw [b.adjugate,b.determinant,Int.natCast_natAbs]
  split
  · rename_i h
    rw [abs_of_neg h,mul_neg,mul_adjugate,neg_smul]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h),mul_adjugate]

def Minor.locate (b : Minor G) (k : Commodity) (a : AlgorithmFlow.Arc G) : Option (Fin b.rank) :=
  (List.finRange b.rank).find? (fun j=>match b.column j with | .arc z=>decide (z=(k,a)) | .slack _=>false)

/-- Materialize adj(B) applied to the physical RHS, with the determinant
sign adjusted so that the common denominator is positive. -/
def CertifiedMinor.table : Vector ℤ b.rank :=
  let rhs := Vector.ofFn fun j => (b.row j).rhs
  Vector.ofFn (b.signed *ᵥ fun j => rhs[j.val])

def CertifiedMinor.numer {G : Instance} (b : CertifiedMinor G) (y : Vector ℤ b.rank)
    (k : Commodity) (a : AlgorithmFlow.Arc G) : Nat :=
  (((b.locate k a).map (fun i : Fin b.rank=>y[i.val])).getD 0).toNat

theorem CertifiedMinor.balance_table :
    b.matrix *ᵥ (fun i=>b.table[i.val]) = (b.denominator:ℤ) • (fun i=>(b.row i).rhs) := by
  simp only [CertifiedMinor.table,Vector.getElem_ofFn]
  rw [mulVec_mulVec,b.right_identity,smul_mulVec_assoc,one_mulVec]

abbrev Balances (n : Commodity → AlgorithmFlow.Arc G → Nat) (D : Nat) :=
  ∀ k ∈ commodities,∀ v,ThreeTerminal.divergence (AlgorithmFlow.tail G) (AlgorithmFlow.head G)
    (fun a=>(n k a:ℤ)) v = netValue (G.source k) (G.target k) (D*G.demand k) v

abbrev Capacities (n : Commodity → AlgorithmFlow.Arc G → Nat) (D : Nat) :=
  ∀ e,(Commodity.all.map fun k=>n k (e,false)+n k (e,true)).sum ≤ D*G.capacity e

structure BasicPoint (G : Instance) where
  point : ArcPoint G
  basis : Basis point
  det : point.denominator=basis.matrix.det.natAbs
  inverse : StoredAdjugate basis

/-- Package the computed basic numerators using the proved physical row
conditions. Each basic integer is converted once. An arc reads the stored
natural at its column index or returns zero for a nonbasic column. -/
def CertifiedMinor.pointOfTable (y : Vector ℤ b.rank) (hy : y = b.table)
    (nn : ∀ i : Fin b.rank, 0 ≤ y[i.val])
    (hb : Balances (b.numer y) b.denominator) (hc : Capacities (b.numer y) b.denominator) :
    BasicPoint G := by
  let values := y.map Int.toNat
  let n (k : Commodity) (a : AlgorithmFlow.Arc G) :=
    ((b.locate k a).map fun i => values[i.val]).getD 0
  have read : n = b.numer y := by
    funext k a
    cases h : b.locate k a <;> simp [n,CertifiedMinor.numer,h,values]
  let p : ArcPoint G := ⟨b.denominator,b.positive,n,
    fun k => read ▸ hb k (mem_commodities k), read ▸ hc⟩
  let basis : Basis p :=
    ⟨b.rank,b.row,b.column,fun i => y[i.val],b.locate,by
      intro k a
      change (n k a : ℤ) = _
      rw [read]
      unfold CertifiedMinor.numer
      cases eq : b.locate k a with
      | none => rfl
      | some i => exact Int.toNat_of_nonneg (nn i),
     hy ▸ b.balance_table⟩
  exact ⟨p,basis,b.determinant,⟨b.signed,b.left_identity⟩⟩

/-- Every success provides all four feasible-branch fields of the
one-residue-pass constructor without receiving a primal point as input. -/
def CertifiedMinor.decode? : Option (BasicPoint G) := by
  let y := b.table
  let n := b.numer y
  if nn : ∀ i : Fin b.rank,0≤y[i.val] then
    if hb : Balances n b.denominator then
      if hc : Capacities n b.denominator then
        exact some (b.pointOfTable y rfl nn hb hc)
      else exact none
    else exact none
  else exact none

theorem CertifiedMinor.accepts :
    b.decode?.isSome = true ↔ (∀ i : Fin b.rank,0≤b.table[i.val]) ∧
      Balances (b.numer b.table) b.denominator ∧ Capacities (b.numer b.table) b.denominator := by
  dsimp only [CertifiedMinor.decode?]
  split <;> rename_i h
  · split <;> rename_i j
    · split <;> simp_all
      exact ⟨j,by assumption⟩
    · simp_all
  · simp_all

end Multiflow.AlgorithmArithmetic.InitialBox.Physical
