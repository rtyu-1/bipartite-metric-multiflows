import Multiflow.Algorithm.Certificates.AlgorithmCertificatePaths
import Multiflow.Algorithm.Certificates.AlgorithmCertificateDual

namespace Multiflow.AlgorithmCertificate

/-- Positive and negative solver outcomes. Negative proof data have six vertex arrays and one edge array. -/
inductive Result (G : Instance) where
  | yes (paths : List RawPath)
  | no (dual : Dual G)

def check (G : Instance) : Result G → Bool
  | .yes rows => checkPaths G rows
  | .no d => checkDual G d

def Conclusion (G : Instance) : Result G → Prop
  | .yes _ => G.HalfIntegrallyFeasible
  | .no _ => ¬ G.FractionallyFeasible

theorem check_sound {G : Instance} {r : Result G} (h : check G r = true) : Conclusion G r := by
  cases r with
  | yes _ => exact checkPaths_sound h
  | no _ => exact checkDual_sound h

theorem check_yes_sound {G : Instance} {rows : List RawPath} (h : check G (.yes rows) = true) :
    G.HalfIntegrallyFeasible := checkPaths_sound h

theorem check_no_sound {G : Instance} {d : Dual G} (h : check G (.no d) = true) :
    ¬ G.FractionallyFeasible := checkDual_sound h

/-- Dense rational tables in the canonical `Commodity.all` order. -/
structure RawDual where
  lengths : Array ℚ
  potentials : Array (Array ℚ)
  deriving Repr, DecidableEq

def commodityIndex (k : Commodity) : Nat :=
  (if k.side then 3 else 0) + match k.pair with | .p01 => 0 | .p02 => 1 | .p12 => 2

def RawDual.decode (G : Instance) (r : RawDual) : Option (Dual G) :=
  if r.lengths.size = G.nE ∧ r.potentials.size = 6 ∧ r.potentials.all (fun row => row.size == G.nV) then
    some ⟨fun e => r.lengths[e.val]!,fun k v => (r.potentials[commodityIndex k]!)[v.val]!⟩
  else none

/-- Encoding for an external solver. All indices and data can be supplied without dependent proofs. -/
inductive RawResult where
  | yes (paths : List RawPath)
  | no (dual : RawDual)
  deriving Repr, DecidableEq

def RawResult.decode (G : Instance) : RawResult → Option (Result G)
  | .yes p => some (.yes p)
  | .no d => (d.decode G).map Result.no

def checkRaw (G : Instance) (r : RawResult) : Bool :=
  ((r.decode G).map (check G)).getD false

theorem checkRaw_sound {G : Instance} {r : RawResult} (h : checkRaw G r = true) :
    match r with | .yes _ => G.HalfIntegrallyFeasible | .no _ => ¬ G.FractionallyFeasible := by
  cases r with
  | yes p => exact check_yes_sound h
  | no p =>
    cases d : p.decode G with
    | none => simp [checkRaw,RawResult.decode,d] at h
    | some v => exact check_no_sound (by simpa [checkRaw,RawResult.decode,d] using h : check G (.no v) = true)

end Multiflow.AlgorithmCertificate
