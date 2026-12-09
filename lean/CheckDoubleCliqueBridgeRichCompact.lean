import Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact

/-! A rich shore has one live physical edge after two discarded slots.
Both doubled unit copies must be returned on original edge 2. -/
namespace Multiflow.DoubleClique.BridgeRichChecks
open Island
open private twoPole from Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact

private abbrev G : Network 2 3 where
  nV := 5
  nE := 3
  terminal := finSumFinEquiv
  terminal_injective := finSumFinEquiv.injective
  edge := ![(3,4),(0,3),(0,1)]

private def c (e : Fin G.nE) : ℕ := if e=2 then 1 else 0
private def answer := twoPole (by decide) G c
private def empty := twoPole (by decide) G (fun _ => 0)

#guard answer.value.val.map Prod.snd=[1,1]
#guard (answer.value.val.map (fun z => z.1.steps.map (fun j => j.1.val)))=[[2],[2]]
#guard RawPaths.rewardUnits answer.value.val=4
#guard answer.ops>empty.ops
#guard empty.value.val.isEmpty
#guard empty.ops>0

end Multiflow.DoubleClique.BridgeRichChecks
