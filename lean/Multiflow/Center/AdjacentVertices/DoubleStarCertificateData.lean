import Multiflow.Center.AdjacentVertices.DoubleStarCertificateRules

/-! Contradiction traces for the two-star figures. Each line gives the
ordered root profile and its entire trace. Row indices refer to the stack of
seeds and previously derived bounds. The checker recomputes every local
cost and uncrossing operation. -/
namespace Multiflow.DoubleClique.DoubleStar.Cases

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def batch0 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,-2,-3,-4,-5],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,-3,-4,-4,-4],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,-4,-4,1],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,-4,-4,2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,-4,-4,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,-4,-2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,-3,-4,1,2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,-4,1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,-4,2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,-4,3,4],[.combine 0 4 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,-2,-4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,-3,-2,-2,-2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,-2,-2,1],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,-2,-2,2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,-2,-2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,-2,-1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,-3,-2,1,2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,-2,1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,-2,2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,-2,3,4],[.combine 0 4 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3])]

theorem batch0_checked : (batch0.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch1 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,-2,-3,1,-4,-4],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,1,-4,2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,1,-4,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,1,-2,-2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,1,-2,2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,1,-2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,2,-4,-4],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,2,-4,1],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,2,-4,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,2,-2,-2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,2,-2,1],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,2,-2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,3,-4,-4],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,3,-4,1],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,3,-4,2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,3,-4,4],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-3,3,-2,-2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,3,-2,1],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,3,-2,2],[.combine 1 2 ⟨1,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-3,3,-2,4],[.combine 0 5 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3])]

theorem batch1_checked : (batch1.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch2 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,-2,-2,-3,-3,-3],[.combine 1 3 ⟨1,.midpoint 0 1,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-3,-3,1],[.combine 1 3 ⟨1,.midpoint 0 1,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-3,-3,2],[.combine 1 3 ⟨1,.midpoint 0 1,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-3,-3,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-3,1,2],[.combine 1 3 ⟨1,.midpoint 0 1,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-3,1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-3,2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-3,3,4],[.combine 0 4 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-1,-3],[.combine 1 3 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,-2,-2,-1,-1,-1],[.combine 1 4 ⟨6,.midpoint 0 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 0,.center⟩ 0, .combine 3 0 ⟨1,.midpoint 0 0,.center⟩ ⟨8,.right 1,.center⟩ ⟨6,.left 0,.right 1⟩ 3]),
  ([1,2,-1,-2,-2,-1,-1,1],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 2 0 ⟨5,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,-2,-1,-1,2],[.combine 1 5 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-1,-1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-1,1,2],[.combine 1 5 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-1,1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-1,2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,-1,3,4],[.combine 0 4 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,1,-3,-3],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-2,1,-3,2],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-2,1,-3,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3])]

theorem batch2_checked : (batch2.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch3 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,-2,-2,1,-1,-1],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,-2,1,-1,2],[.combine 1 5 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,1,-1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,2,-3,-3],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-2,2,-3,1],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-2,2,-3,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,2,-1,-1],[.combine 0 3 ⟨1,.midpoint 1 1,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.right 1,.center⟩ 0, .combine 3 0 ⟨2,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨0,.right 1,.right 1⟩ 3]),
  ([1,2,-1,-2,-2,2,-1,1],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 2 0 ⟨5,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,-2,2,-1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,3,-3,-3],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-2,3,-3,1],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-2,3,-3,2],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,-2,3,-3,4],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,3,-1,-1],[.combine 0 3 ⟨1,.midpoint 1 1,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.right 1,.center⟩ 0, .combine 3 0 ⟨2,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨0,.right 1,.right 1⟩ 3]),
  ([1,2,-1,-2,-2,3,-1,1],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 2 0 ⟨5,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,-2,3,-1,2],[.combine 1 5 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,-2,3,-1,4],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,1,-3,-4,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,-3,-4,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,-3,-2,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3])]

theorem batch3_checked : (batch3.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch4 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,-2,1,-3,-2,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,-3,2,2],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 3 0 ⟨0,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨6,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,-3,3,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,-2,-3,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,-2,-3,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,-2,-1,2],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,-2,1,-2,-1,3],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,-2,1,-2,2,2],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 3 0 ⟨0,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨6,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,-2,3,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,2,-3,-4],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,2,-3,-2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,2,-3,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,2,-2,-1],[.combine 1 5 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,-2,1,2,-2,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,2,2,2],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 3 0 ⟨0,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨6,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,2,3],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.center,.center⟩ 3]),
  ([1,2,-1,-2,1,3,-3,-4],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,3,-3,-2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,3,-3,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,3,-2,-1],[.combine 1 5 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3])]

theorem batch4_checked : (batch4.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch5 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,-2,1,3,-2,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,3,2],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.center,.center⟩ 3]),
  ([1,2,-1,-2,1,3,3,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,1,3,4],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.center,.center⟩ 3]),
  ([1,2,-1,-2,2,-3,-4,1],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,2,-3,-4,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,2,-3,-2,1],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,2,-3,-2,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,2,-3,1,1],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,2,-3,3,3],[.combine 0 4 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,2,-2,-3,1],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,2,-2,-3,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,2,-2,-1,1],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,2,-2,-1,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,2,-2,1,1],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,2,-2,3,3],[.combine 0 4 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,2,1,-3,-4],[.combine 1 4 ⟨1,.midpoint 0 2,.midpoint 1 0⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 0, .combine 3 0 ⟨0,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,-1,-2,2,1,-3,-2],[.combine 0 5 ⟨5,.midpoint 1 1,.midpoint 1 1⟩ ⟨7,.left 0,.center⟩ ⟨11,.right 1,.center⟩ 0, .combine 3 0 ⟨2,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨0,.right 1,.right 1⟩ 3]),
  ([1,2,-1,-2,2,1,-3,1],[.combine 1 4 ⟨1,.midpoint 0 2,.midpoint 1 0⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 0, .combine 3 0 ⟨0,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,-1,-2,2,1,-2,-1],[.combine 0 5 ⟨5,.midpoint 1 0,.midpoint 1 0⟩ ⟨7,.left 0,.center⟩ ⟨11,.right 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨0,.right 0,.right 0⟩ 3])]

theorem batch5_checked : (batch5.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch6 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,-2,2,1,-2,1],[.combine 0 4 ⟨6,.midpoint 1 1,.midpoint 1 1⟩ ⟨7,.left 0,.center⟩ ⟨12,.right 1,.center⟩ 0, .combine 3 0 ⟨2,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨0,.right 1,.right 1⟩ 3]),
  ([1,2,-1,-2,2,1,1,1],[.combine 0 1 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨9,.right 0,.center⟩ 0, .combine 1 5 ⟨6,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.left 0,.center⟩ 0, .combine 4 0 ⟨6,.center,.center⟩ ⟨8,.right 1,.center⟩ ⟨8,.right 1,.center⟩ 2, .combine 2 0 ⟨6,.center,.center⟩ ⟨2,.left 0,.left 0⟩ ⟨8,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,2,3,-3,-4],[.combine 0 3 ⟨7,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 1,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,-2,2,3,-3,-2],[.combine 0 3 ⟨7,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 1,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,-2,2,3,-3,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,2,3,-2,-1],[.combine 0 3 ⟨7,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 1,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,-2,2,3,-2,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,2,3,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,-1,-2,2,3,3,3],[.combine 0 4 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,2,3,4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,-1,-2,3,-3,-4,1],[.combine 0 3 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,3,-3,-4,2],[.combine 0 3 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,3,-3,-4,4],[.combine 0 3 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,3,-3,-2,1],[.combine 0 3 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,3,-3,-2,2],[.combine 0 3 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,3,-3,-2,4],[.combine 0 3 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,3,-3,1,1],[.combine 0 3 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,3,-3,2,2],[.combine 0 3 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,3,-3,4,4],[.combine 0 3 ⟨1,.center,.midpoint 0 2⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 2,.center⟩ 3]),
  ([1,2,-1,-2,3,-2,-3,1],[.combine 0 3 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3])]

theorem batch6_checked : (batch6.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch7 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,-2,3,-2,-3,2],[.combine 0 3 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,3,-2,-3,4],[.combine 0 3 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,3,-2,-1,1],[.combine 0 3 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,3,-2,-1,2],[.combine 0 3 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,3,-2,-1,4],[.combine 0 3 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,3,-2,1,1],[.combine 0 3 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,3,-2,2,2],[.combine 0 3 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,3,-2,4,4],[.combine 0 3 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,-2,3,1,-3,-4],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,3,1,-3,-2],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,3,1,-3,1],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,3,1,-2,-1],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,3,1,-2,1],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,3,1,1,1],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,-2,3,2,-3,-4],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,2,-3,-2],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,2,-3,2],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,2,-2,-1],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,2,-2,2],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,2,2,2],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3])]

theorem batch7_checked : (batch7.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch8 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,-2,3,4,-3,-4],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,4,-3,-2],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,4,-3,4],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,4,-2,-1],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,4,-2,4],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,4,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,-1,-2,3,4,2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,-1,-2,3,4,4,4],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 2,.center⟩ 3]),
  ([1,2,-1,-2,3,4,5],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,-1,2,-2,-3,-4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,-2,-3,-3,-3],[.combine 1 3 ⟨1,.midpoint 0 1,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-3,-3,1],[.combine 1 3 ⟨1,.midpoint 0 1,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-3,-3,2],[.combine 1 3 ⟨1,.midpoint 0 1,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-3,-3,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-3,-1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,-2,-3,1,2],[.combine 1 3 ⟨1,.midpoint 0 1,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-3,1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-3,2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-3,3,4],[.combine 0 4 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-1,-3],[.combine 1 3 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3])]

theorem batch8_checked : (batch8.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch9 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,2,-2,-1,-1,-1],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.right 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 2, .combine 4 0 ⟨2,.midpoint 0 0,.center⟩ ⟨8,.left 1,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 6 0 ⟨6,.center,.center⟩ ⟨10,.right 1,.center⟩ ⟨2,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,-2,-1,-1,1],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 2 0 ⟨5,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,-2,-1,-1,2],[.combine 1 5 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-1,-1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-1,1,2],[.combine 1 5 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-1,1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-1,2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,-1,3,4],[.combine 0 4 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,1,-3,-3],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,2,-2,1,-3,2],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,2,-2,1,-3,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,1,-1,-1],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,-2,1,-1,2],[.combine 1 5 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,1,-1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,2,-3,-3],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,2,-2,2,-3,1],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,2,-2,2,-3,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,2,-1,-1],[.combine 1 3 ⟨10,.midpoint 0 1,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.right 1,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,-1,2,-2,2,-1,1],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 2 0 ⟨5,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,-2,2,-1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3])]

theorem batch9_checked : (batch9.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch10 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,2,-2,3,-3,-3],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,2,-2,3,-3,1],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,2,-2,3,-3,2],[.combine 1 4 ⟨1,.midpoint 0 2,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 2,.center⟩ 3]),
  ([1,2,-1,2,-2,3,-3,4],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,3,-1,-1],[.combine 1 4 ⟨6,.midpoint 0 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 0,.center⟩ 0, .combine 4 0 ⟨6,.center,.center⟩ ⟨10,.right 1,.center⟩ ⟨1,.left 0,.left 2⟩ 3]),
  ([1,2,-1,2,-2,3,-1,1],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 2 0 ⟨5,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,-2,3,-1,2],[.combine 1 5 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-2,3,-1,4],[.combine 0 5 ⟨1,.center,.midpoint 0 1⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,-1,-2,-2,-2],[.combine 1 5 ⟨1,.midpoint 0 1,.right 0⟩ ⟨9,.right 0,.center⟩ ⟨11,.right 1,.center⟩ 0, .combine 5 0 ⟨1,.midpoint 0 1,.center⟩ ⟨12,.right 1,.center⟩ ⟨1,.right 1,.right 0⟩ 3]),
  ([1,2,-1,2,-1,-2,-2,1],[.combine 1 5 ⟨1,.left 0,.right 0⟩ ⟨9,.right 0,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 3 0 ⟨1,.midpoint 0 0,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.right 0⟩ 0, .combine 5 0 ⟨1,.midpoint 0 0,.center⟩ ⟨10,.right 0,.center⟩ ⟨5,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,-1,-2,-2,2],[.combine 1 5 ⟨1,.center,.right 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨2,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,-1,-2,-2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,2,-1,-2,1,2],[.combine 1 5 ⟨1,.center,.right 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨2,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,-1,-2,1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,2,-1,-2,2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,2,-1,-2,3,4],[.combine 0 4 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,2,-1,1,-2,-2],[.combine 1 3 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,2,-1,1,-2,2],[.combine 1 3 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,2,-1,1,-2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,2,-1,2,-2,-2],[.combine 0 3 ⟨1,.midpoint 1 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.right 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨0,.right 0,.right 0⟩ 3])]

theorem batch10_checked : (batch10.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch11 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,2,-1,2,-2,1],[.combine 0 3 ⟨1,.midpoint 1 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.right 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨0,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,-1,2,-2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,2,-1,3,-2,-2],[.combine 0 3 ⟨1,.midpoint 1 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.right 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨0,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,-1,3,-2,1],[.combine 0 3 ⟨1,.midpoint 1 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.right 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨0,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,-1,3,-2,2],[.combine 0 3 ⟨1,.midpoint 1 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.right 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨0,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,-1,3,-2,4],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,2,1,-2,-3,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,-2,-3,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,-2,-1,2],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,2,1,-2,-1,3],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,2,1,-2,2,2],[.combine 1 3 ⟨10,.left 0,.center⟩ ⟨9,.right 0,.center⟩ ⟨10,.left 0,.center⟩ 0, .combine 3 0 ⟨1,.midpoint 0 0,.center⟩ ⟨8,.left 1,.center⟩ ⟨10,.left 0,.center⟩ 3]),
  ([1,2,-1,2,1,-2,3,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,-1,-2,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,-1,-2,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,-1,2,2],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 3 0 ⟨6,.center,.center⟩ ⟨8,.left 1,.center⟩ ⟨2,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,1,-1,3,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,2,-2,-3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,2,-2,-1],[.combine 1 5 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,2,1,2,-2,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,2,-1,2],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3])]

theorem batch11_checked : (batch11.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch12 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,2,1,2,2,2],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 3 0 ⟨6,.center,.center⟩ ⟨8,.left 1,.center⟩ ⟨2,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,1,2,3],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.center,.center⟩ 3]),
  ([1,2,-1,2,1,3,-2,-3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,3,-2,-1],[.combine 1 5 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,2,1,3,-2,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,3,-1,3],[.combine 1 4 ⟨3,.midpoint 0 0,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,-1,2,1,3,2],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨2,.left 0,.center⟩ 3]),
  ([1,2,-1,2,1,3,3,3],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨1,.center,.midpoint 0 0⟩ ⟨9,.right 0,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,-1,2,1,3,4],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨2,.left 0,.center⟩ 3]),
  ([1,2,-1,2,2,-2,-3,1],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,2,-2,-3,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,2,2,-2,-1,1],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,2,-2,-1,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,2,2,-2,1,1],[.combine 1 3 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 1,.center⟩ 3]),
  ([1,2,-1,2,2,-2,3,3],[.combine 0 4 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.left 2,.center⟩ 3]),
  ([1,2,-1,2,2,-1,-2,1],[.combine 1 3 ⟨1,.center,.right 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨2,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,2,-1,-2,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,2,2,-1,1,1],[.combine 1 3 ⟨1,.center,.right 0⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨2,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,2,-1,3,3],[.combine 0 4 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.left 2,.center⟩ 3]),
  ([1,2,-1,2,2,1,-2,-3],[.combine 1 4 ⟨1,.midpoint 0 1,.midpoint 1 0⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 1,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 3])]

theorem batch12_checked : (batch12.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch13 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,2,2,1,-2,-1],[.combine 0 5 ⟨5,.midpoint 1 0,.midpoint 1 0⟩ ⟨7,.left 0,.center⟩ ⟨11,.right 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨0,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,2,1,-2,1],[.combine 1 4 ⟨1,.midpoint 0 1,.midpoint 1 0⟩ ⟨9,.right 0,.center⟩ ⟨12,.right 1,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,-1,2,2,1,-1,1],[.combine 0 4 ⟨6,.midpoint 1 0,.midpoint 1 0⟩ ⟨7,.left 0,.center⟩ ⟨12,.right 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨0,.right 0,.right 0⟩ 3]),
  ([1,2,-1,2,2,1,1,1],[.combine 1 5 ⟨1,.left 0,.midpoint 1 0⟩ ⟨9,.right 0,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 3 0 ⟨1,.midpoint 0 0,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 0, .combine 6 0 ⟨1,.midpoint 0 0,.center⟩ ⟨12,.left 0,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,-1,2,2,3,-2,-3],[.combine 0 3 ⟨7,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 1,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,2,2,3,-2,-1],[.combine 0 3 ⟨7,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 1,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.right 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,-1,2,2,3,-2,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,2,2,3,-1,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,-1,2,2,3,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,-1,2,2,3,3,3],[.combine 0 4 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.left 2,.center⟩ 3]),
  ([1,2,-1,2,2,3,4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,-1,2,3,-2,-3,1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-2,-3,2],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-2,-3,4],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-2,-1,1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-2,-1,2],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-2,-1,4],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-2,1,1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-2,2,2],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-2,4,4],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3])]

theorem batch13_checked : (batch13.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch14 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,2,3,-1,-2,1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-1,-2,2],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-1,-2,4],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-1,1,1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-1,2,2],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,-1,4,4],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,1,-2,-3],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,1,-2,-1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,1,-2,1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,1,-1,1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,1,1,1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,2,-2,-3],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,2,-2,-1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,2,-2,2],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,2,-1,2],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,2,2,2],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,4,-2,-3],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,4,-2,-1],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,4,-2,4],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,4,-1,4],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3])]

theorem batch14_checked : (batch14.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch15 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,-1,2,3,4,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,-1,2,3,4,2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,-1,2,3,4,4,4],[.combine 0 2 ⟨2,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,-1,2,3,4,5],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.right 0,.center⟩ 3]),
  ([1,2,2,2,-1,-2,-3],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,2,2,-1,-2,-2,-2],[.combine 1 4 ⟨1,.midpoint 0 1,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨12,.right 1,.center⟩ 0, .combine 3 0 ⟨6,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.right 1,.left 1⟩ 0, .combine 5 0 ⟨6,.center,.center⟩ ⟨10,.right 0,.center⟩ ⟨6,.right 0,.right 0⟩ 3]),
  ([1,2,2,2,-1,-2,-2,1],[.combine 1 5 ⟨1,.left 0,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,2,2,-1,-2,-2,2],[.combine 1 5 ⟨3,.center,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨7,.right 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨0,.left 1,.left 1⟩ 3]),
  ([1,2,2,2,-1,-2,-2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,2,2,-1,-2,1,2],[.combine 1 4 ⟨1,.left 0,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨12,.left 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,2,2,-1,-2,1,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,2,2,-1,-2,2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,2,2,-1,-2,3,4],[.combine 0 4 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,2,2,-1,1,-2,-2],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,2,2,-1,1,-2,2],[.combine 0 3 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,2,2,-1,1,-2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,2,2,-1,2,-2,-2],[.combine 0 5 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.right 1,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨11,.right 1,.center⟩ 2, .combine 4 0 ⟨5,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨11,.right 1,.center⟩ 0, .combine 7 0 ⟨2,.center,.center⟩ ⟨12,.right 1,.center⟩ ⟨1,.right 1,.left 1⟩ 3]),
  ([1,2,2,2,-1,2,-2,1],[.combine 1 5 ⟨1,.left 0,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,2,2,-1,2,-2,3],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,2,2,-1,3,-2,-2],[.combine 1 4 ⟨1,.midpoint 0 1,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨12,.right 1,.center⟩ 0, .combine 3 0 ⟨6,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.right 1,.left 1⟩ 0, .combine 5 0 ⟨0,.center,.center⟩ ⟨10,.right 0,.center⟩ ⟨6,.right 0,.right 0⟩ 3])]

theorem batch15_checked : (batch15.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch16 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,2,2,-1,3,-2,1],[.combine 1 5 ⟨1,.left 0,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,2,2,-1,3,-2,2],[.combine 1 5 ⟨3,.center,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨7,.right 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨0,.left 1,.left 1⟩ 3]),
  ([1,2,2,2,-1,3,-2,4],[.combine 0 5 ⟨1,.center,.midpoint 0 0⟩ ⟨7,.left 0,.center⟩ ⟨7,.right 0,.center⟩ 3]),
  ([1,2,2,2,1,-1,-2,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,2,2,1,-1,-2,3],[.combine 1 5 ⟨0,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,2,2,1,-1,2,2],[.combine 1 3 ⟨10,.left 0,.center⟩ ⟨9,.left 1,.center⟩ ⟨10,.left 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨10,.left 0,.center⟩ 3]),
  ([1,2,2,2,1,-1,3,3],[.combine 1 4 ⟨0,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,2,2,1,2,-1,-2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,2,2,1,2,-1,2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,2,2,1,2,2,2],[.combine 1 4 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 3 0 ⟨6,.center,.center⟩ ⟨8,.left 1,.center⟩ ⟨0,.left 1,.left 1⟩ 3]),
  ([1,2,2,2,1,2,3],[.combine 0 3 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.center,.center⟩ 3]),
  ([1,2,2,2,1,3,-1,-2],[.combine 0 4 ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ ⟨7,.left 0,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨3,.left 0,.left 0⟩ 3]),
  ([1,2,2,2,1,3,-1,3],[.combine 1 5 ⟨0,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,2,2,1,3,2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨3,.left 0,.center⟩ 3]),
  ([1,2,2,2,1,3,3,3],[.combine 1 4 ⟨0,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨7,.left 0,.center⟩ 3]),
  ([1,2,2,2,1,3,4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨3,.left 0,.center⟩ 3]),
  ([1,2,2,2,2,-1,-2,1],[.combine 1 3 ⟨3,.center,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨7,.right 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨0,.left 1,.left 1⟩ 3]),
  ([1,2,2,2,2,-1,-2,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,2,2,2,-1,1,1],[.combine 1 3 ⟨3,.center,.midpoint 1 0⟩ ⟨9,.left 1,.center⟩ ⟨7,.right 0,.center⟩ 0, .combine 3 0 ⟨1,.center,.midpoint 1 0⟩ ⟨8,.left 1,.center⟩ ⟨0,.left 1,.left 1⟩ 3]),
  ([1,2,2,2,2,-1,3,3],[.combine 0 4 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.left 2,.center⟩ 3])]

theorem batch16_checked : (batch16.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch17 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,2,2,2,1,-1,-2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 0, .combine 1 5 ⟨6,.midpoint 1 0,.midpoint 1 0⟩ ⟨7,.left 0,.center⟩ ⟨12,.right 0,.center⟩ 0, .combine 4 0 ⟨2,.center,.center⟩ ⟨8,.left 1,.center⟩ ⟨8,.left 1,.center⟩ 2, .combine 2 0 ⟨3,.center,.center⟩ ⟨6,.left 1,.left 1⟩ ⟨8,.left 1,.center⟩ 3]),
  ([1,2,2,2,2,1,-1,1],[.combine 1 5 ⟨1,.left 0,.left 1⟩ ⟨9,.left 1,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 3 0 ⟨11,.center,.center⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 0, .combine 6 0 ⟨1,.center,.midpoint 1 0⟩ ⟨12,.right 0,.center⟩ ⟨1,.right 0,.left 1⟩ 3]),
  ([1,2,2,2,2,1,1,1],[.combine 1 5 ⟨1,.left 0,.left 1⟩ ⟨9,.left 1,.center⟩ ⟨11,.left 0,.center⟩ 0, .combine 3 0 ⟨11,.center,.center⟩ ⟨8,.left 1,.center⟩ ⟨1,.left 0,.left 1⟩ 0, .combine 6 0 ⟨0,.center,.center⟩ ⟨12,.left 0,.center⟩ ⟨1,.left 0,.left 1⟩ 3]),
  ([1,2,2,2,2,3,-1,-2],[.combine 0 3 ⟨7,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨10,.left 1,.center⟩ 0, .combine 2 0 ⟨3,.center,.center⟩ ⟨9,.left 1,.center⟩ ⟨0,.left 1,.left 1⟩ 3]),
  ([1,2,2,2,2,3,-1,3],[.combine 0 5 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨11,.left 2,.center⟩ 3]),
  ([1,2,2,2,2,3,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,2,3,3,3],[.combine 0 4 ⟨0,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨12,.left 2,.center⟩ 3]),
  ([1,2,2,2,2,3,4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,-1,-2,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,-1,-2,2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,-1,-2,4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,-1,1,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,-1,2,2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,-1,4,4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,1,-1,-2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,1,-1,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,1,1,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,2,-1,-2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,2,-1,2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,2,2,2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3])]

theorem batch17_checked : (batch17.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

def batch18 : List ((List ℤ) × List (Certificate.Step ExtensionTest)) := [
  ([1,2,2,2,3,4,-1,-2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,4,-1,4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,4,1],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨3,.left 0,.center⟩ 3]),
  ([1,2,2,2,3,4,2],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨3,.left 0,.center⟩ 3]),
  ([1,2,2,2,3,4,4,4],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.left 0,.center⟩ ⟨9,.left 1,.center⟩ 3]),
  ([1,2,2,2,3,4,5],[.combine 0 1 ⟨3,.center,.center⟩ ⟨7,.center,.center⟩ ⟨3,.left 0,.center⟩ 3])]

theorem batch18_checked : (batch18.all (fun e => Certificate.check (testRules e.1) e.2)) = true := by rfl

end Multiflow.DoubleClique.DoubleStar.Cases
