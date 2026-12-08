import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticAdjugate
import Multiflow.Algorithm.Certificates.AlgorithmCertificateDual

/-! Certificate interface shared by the initial physical LP decoder and
the original-graph Model I construction. -/
namespace Multiflow.AlgorithmArithmetic.ModelI
open AlgorithmArithmetic.Residue AlgorithmFlow

inductive BasicAnswer (G : Instance) where
  | feasible (point : ArcPoint G) (basis : Basis point)
      (den : point.denominator=basis.matrix.det.natAbs) (inverse : StoredAdjugate basis)
  | infeasible (dual : AlgorithmCertificate.Dual G) (valid : AlgorithmCertificate.checkDual G dual=true)

end Multiflow.AlgorithmArithmetic.ModelI
