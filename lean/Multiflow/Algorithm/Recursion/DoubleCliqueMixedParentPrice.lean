import Multiflow.Complexity.Recursion.DoubleCliqueMixedBridgeDebit
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeChildTerminals

/-! The six scalar probes and all orchestration at a physical bridge
fit one parent price. Only a logarithm of the original root size is
kept uniform down the tree. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open BridgeTreeCredit BridgeMassOrder
variable {n m : ℕ} {G : Network n m}

/-- The concrete width supplied to a fresh or inherited scoped frame
is linear in this shore's own score after physical root compression. -/
theorem compact_scope (c : Fin G.nE→ℕ) (one : ∀ i,c i=1) :
    let T := (ActiveTerminals.prepare G 2 2).value
    1+T.graph.nV+11*T.graph.nE+4≤13*(score G c+1) ∧
    (List.finRange T.graph.nV).length≤4*(score G c+1) := by
  let T := (ActiveTerminals.prepare G 2 2).value
  have slots := BridgeChildTerminals.size G
  change T.graph.nV≤2*G.nE+4 at slots
  have total : (∑j,c j)=G.nE := by simp [one]
  have edges : G.nE≤score G c := by unfold score;omega
  change 1+T.graph.nV+11*G.nE+4≤13*(score G c+1) ∧ (List.finRange T.graph.nV).length≤4*(score G c+1)
  rw [List.length_finRange]
  omega

def parentFactor (C root : ℕ) :=
  8000000000*(C+1)^3*(1+Nat.clog 2 ((C+1)*(root+1)))^4

def rawPrice (s : ℕ) := s^2*(s.sqrt+1)*(1+Nat.clog 2 s)^4

theorem raw_price (S b C root : ℕ) (within : b≤root) (slots : S≤C*(b+1)) :
    rawPrice S≤(C+1)^3*(1+Nat.clog 2 ((C+1)*(root+1)))^4*localPrice b := by
  let d := C+1
  let L := (1+Nat.clog 2 (d*(root+1)))^4
  have ds : S≤d*(b+1) := slots.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have logs : (1+Nat.clog 2 S)^4≤L := Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.clog_mono_right 2 (ds.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ within)))) 1) 4
  have coef : C<d^2 := by dsimp [d];nlinarith only [Nat.zero_le (C^2)]
  have bs := Nat.lt_succ_sqrt' (b+1)
  have droot : S.sqrt+1≤d*((b+1).sqrt+1) := by
    apply Nat.succ_le_of_lt (Nat.sqrt_lt'.2 ?_)
    calc S ≤ C*(b+1) := slots
         _ ≤ C*((b+1).sqrt+1)^2 := Nat.mul_le_mul_left C bs.le
         _ < d^2*((b+1).sqrt+1)^2 := Nat.mul_lt_mul_of_pos_right coef (pow_pos (Nat.zero_lt_succ _) _)
         _ = _ := by ring
  have p := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ds 2) droot) logs
  exact p.trans_eq (by unfold localPrice;ring)

theorem overhead_price (c : Fin G.nE→ℕ) (C root : ℕ) (within : score G c≤root)
    (slots : 1+G.nV+G.nE≤C*(score G c+1)) :
    overhead G≤parentFactor C root*localPrice (score G c) := by
  let b := score G c
  let S := 1+G.nV+G.nE
  let d := C+1
  let L := (1+Nat.clog 2 (d*(root+1)))^4
  let W := d^3*L*localPrice b
  have measure : S^2*(S.sqrt+1)*(1+Nat.clog 2 S)^4≤W := raw_price S b C root within slots
  have lower : S^2≤W := by
    have a := Nat.le_mul_of_pos_right (S^2) (Nat.zero_lt_succ S.sqrt)
    have l := Nat.le_mul_of_pos_right (S^2*(S.sqrt+1)) (pow_pos (by omega : 0<1+Nat.clog 2 S) 4)
    exact a.trans (l.trans measure)
  have shape : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have one : 0<S := by dsimp [S];omega
  have v : G.nV≤S := by dsimp [S];omega
  have e : G.nE≤S := by dsimp [S];omega
  have t : n+m+1≤S := by dsimp [S];omega
  have SS : S≤S^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right S one
  have vt : G.nV*(n+m)≤S^2 := by simpa only [pow_two] using Nat.mul_le_mul v (show n+m≤S by omega)
  have et : G.nE*(n+m+1)≤S^2 := by simpa only [pow_two] using Nat.mul_le_mul e t
  have ta := Nat.mul_le_mul t (show 12*G.nE+1≤13*S by omega)
  have assembly : (G.nV*(n+m)+48*G.nE+4)+BridgeFastStep.assemblyPrice G≤230*S^2 := by
    unfold BridgeFastStep.assemblyPrice
    change G.nV*(n+m)+48*G.nE+4+(128*S^2+16*G.nE*(n+m+1)+2*(G.nV*(n+m)+(n+m+1)*(12*G.nE+1)))≤230*S^2
    nlinarith only [one,e,SS,vt,et,ta]
  change _≤8000000000*d^3*L*localPrice b
  unfold overhead BridgeFastStep.scalarPrice
  change (G.nV*(n+m)+48*G.nE+4)+(BridgeFastStep.assemblyPrice G+
    6*(1280000000*S^2*(S.sqrt+1)*(1+Nat.clog 2 S)^4+1))≤_
  change S^2≤d^3*L*localPrice b at lower
  change S^2*(S.sqrt+1)*(1+Nat.clog 2 S)^4≤d^3*L*localPrice b at measure
  nlinarith only [one,SS,assembly,measure,lower]

end Multiflow.DoubleClique.Island.MixedTreeCredit
