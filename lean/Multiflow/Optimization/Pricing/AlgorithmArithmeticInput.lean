import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionSigned
import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticResidue
import Multiflow.Algorithm.Certificates.AlgorithmCertificateLP
import Mathlib.Data.Int.ModEq

/-! The sole original-data residue pass of arithmetic model I. Materialize
one table before evaluating signed basis rows. Subsequent modular operations
read only that table and internally generated basis coefficients. -/
namespace Multiflow.AlgorithmArithmetic.Residue
open AlgorithmFlow AlgorithmCertificate.LP
variable {G : Instance}

private def label (k : Commodity) : Fin 6 :=
  ⟨AlgorithmCertificate.commodityIndex k,by obtain ⟨b,p⟩:=k;cases b <;> cases p <;> decide⟩
private def name (i : Fin 6) : Commodity :=
  ⟨decide (3≤i.val),if i.val%3=0 then .p01 else if i.val%3=1 then .p02 else .p12⟩
private theorem name_label (k : Commodity) : name (label k)=k := by
  obtain ⟨b,p⟩:=k;cases b <;> cases p <;> rfl

structure Table (G : Instance) where
  capacities : Vector Nat G.nE
  demands : Vector Nat 6

def capture (G : Instance) (d : Nat) : Table G :=
  ⟨Vector.ofFn (fun e=>G.capacity e%(2*d)),Vector.ofFn (fun i=>G.demand (name i)%(2*d))⟩

def Table.cap (T : Table G) (e : Fin G.nE) := T.capacities[e.val]
def Table.quota (T : Table G) (k : Commodity) := T.demands[(label k).val]

@[simp] theorem capture_cap (d : Nat) (e : Fin G.nE) : (capture G d).cap e=G.capacity e%(2*d) := by
  simp [capture,Table.cap]
@[simp] theorem capture_quota (d : Nat) (k : Commodity) : (capture G d).quota k=G.demand k%(2*d) := by
  simp [capture,Table.quota,name_label]

def Table.rhs (T : Table G) : Row G → ℤ
  | .capacity e => T.cap e
  | .balance k v => (if G.source k=v then (T.quota k:ℤ) else 0) -
    (if G.target k=v then (T.quota k:ℤ) else 0)

theorem rhs_congr (d : Nat) (r : Row G) :
    (capture G d).rhs r ≡ r.rhs [ZMOD ((2*d:Nat):ℤ)] := by
  have atom (a : Nat) : ((a%(2*d):Nat):ℤ) ≡ (a:ℤ) [ZMOD ((2*d:Nat):ℤ)] := by
    simp [Int.ModEq,Int.natCast_mod]
  cases r with
  | capacity e => simpa [Table.rhs,Row.rhs] using atom (G.capacity e)
  | balance k v =>
    unfold Table.rhs Row.rhs
    apply Int.ModEq.sub <;> split <;> first | exact Int.ModEq.rfl | simpa using atom (G.demand k)

structure Term (G : Instance) where
  coefficient : ℤ
  row : Row G

def linear (rhs : Row G → ℤ) : List (Term G) → ℤ
  | [] => 0
  | t::ts => t.coefficient*rhs t.row + linear rhs ts

theorem linear_congr (d : Nat) (ts : List (Term G)) :
    linear (capture G d).rhs ts ≡ linear Row.rhs ts [ZMOD ((2*d:Nat):ℤ)] := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ((rhs_congr d t.row).mul_left t.coefficient).add ih

/-- Rows of the signed adjugate for each basic column. A nonbasic arc has
an empty row. The stored identity is checked over ordinary integers. -/
structure NumeratorMap (P : ArcPoint G) where
  terms : Commodity → AlgorithmFlow.Arc G → List (Term G)
  valid : ∀ k a,linear Row.rhs (terms k a)=(P.numerator k a:ℤ)

def arcResidue {P : ArcPoint G} (B : NumeratorMap P) (T : Table G) (k : Commodity) (a : AlgorithmFlow.Arc G) : Nat :=
  (Algorithm.ArithmeticDivision.signed (linear T.rhs (B.terms k a)) ((2*P.denominator : Nat):ℤ)).rem.toNat

theorem arc_correct {P : ArcPoint G} (B : NumeratorMap P) (k : Commodity) (a : AlgorithmFlow.Arc G) :
    arcResidue B (capture G P.denominator) k a=P.numerator k a%(2*P.denominator) := by
  have eq := linear_congr P.denominator (B.terms k a)
  rw [B.valid] at eq
  unfold arcResidue
  rw [(Algorithm.ArithmeticDivision.signed_spec ..).2]
  change _ % _ = _ % _ at eq
  rw [eq,←Int.natCast_mod,Int.toNat_natCast]

def parityBit (v : Nat) : Nat := (Algorithm.ArithmeticDivision.natural v 2).rem

@[simp] theorem parityBit_eq (v : Nat) : parityBit v = v%2 :=
  (Algorithm.ArithmeticDivision.natural_spec v 2).2

def demandResidue (T : Table G) (d : Nat) (k : Commodity) : Nat := d*parityBit (T.quota k)

theorem demand_correct (d : Nat) (k : Commodity) :
    demandResidue (capture G d) d k = (d*G.demand k)%(2*d) := by
  simp only [demandResidue,parityBit_eq,capture_quota,Nat.mod_mul_right_mod]
  rw [Nat.mul_comm 2 d,Nat.mul_mod_mul_left]

/-- Evaluate each directed arc's signed row once per commodity. -/
def arcTable {P : ArcPoint G} (B : NumeratorMap P) (T : Table G) (k : Commodity) :
    AlgorithmFlow.Arc G → Nat :=
  let forward := Vector.ofFn (fun e : Fin G.nE => arcResidue B T k (e,false))
  let backward := Vector.ofFn (fun e : Fin G.nE => arcResidue B T k (e,true))
  fun a => if a.2 then backward[a.1.val] else forward[a.1.val]

theorem arcTable_correct {P : ArcPoint G} (B : NumeratorMap P) (k : Commodity) (a : AlgorithmFlow.Arc G) :
    arcTable B (capture G P.denominator) k a = P.numerator k a % (2*P.denominator) := by
  obtain ⟨e,b⟩ := a
  cases b <;> simpa [arcTable] using arc_correct B k _

/-- The exact extractor's path multiplicities, with canonical residues of
the very same bottlenecks reconstructed from the single input table. -/
def pathResidues {P : ArcPoint G} (B : NumeratorMap P) (T : Table G) (k : Commodity) : List Nat :=
  replay (2*P.denominator) (P.numerator k) (arcTable B T k) (P.denominator*G.demand k)
    (demandResidue T P.denominator k) (pieces G P k).paths

theorem path_correct {P : ArcPoint G} (B : NumeratorMap P) (k : Commodity) :
    pathResidues B (capture G P.denominator) k = (one G P k).map (fun x=>x.2%(2*P.denominator)) := by
  rw [pathResidues,replay_correct (pieces G P k).trace _ (by have:=P.positive;omega) _ _
    (arcTable_correct B k) (demand_correct _ _)]
  simpa only [List.map_map,Function.comp_def] using
    congrArg (List.map (fun n=>n%(2*P.denominator))) (one_weights G P k).symm

end Multiflow.AlgorithmArithmetic.Residue
