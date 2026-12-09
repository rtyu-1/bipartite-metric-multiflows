import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkStepsWork
import Multiflow.Complexity.Recursion.DoubleCliqueEraseRouteWork
import Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork

/-! Check physical endpoint and interior vertices and erase the accepted
walk. The bill uses the observed terminal search, interior scan, and
erasure costs for this particular sequence of physical steps. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace
open Multiflow.AlgorithmArithmeticCG Sewing
open private terms root ordinary allOrdinary distinctLabels from Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork
open private terminalAt from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
variable {n m a : ℕ} {G : Network n m}

private def emitWalk {u v : Fin G.nV} (s t : Terminal n m) (src : u=G.terminal s) (dst : v=G.terminal t)
    (xs : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo u xs v) : Option (Route G) :=
  if ne : s≠t then
    if yes : ∀ v∈(xs.map Prod.snd).dropLast,∀ z,v≠G.terminal z then
      some (eraseRoute ne xs (src ▸ dst ▸ hw) yes).val
    else none
  else none

private def emissionLimit (G : Network n m) (L : Nat) := 3+(2*(n+m)+G.nV+4)*L

private def physicalEmit {u v : Fin G.nV} (s t : Terminal n m) (src : u=G.terminal s) (dst : v=G.terminal t)
    (xs : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo u xs v) (ts : List (Terminal n m)) (tsEq : ts=terms n m) :
    {out : BoundedWork (Option (Route G)) (emissionLimit G xs.length) // out.value=emitWalk s t src dst xs hw} := by
  let diff := distinctLabels s t
  match h : diff.value with
  | isFalse eq =>
    exact ⟨⟨none,diff.ops+1,by have z := diff.ops_le; dsimp [emissionLimit];omega⟩,by simp [emitWalk,eq]⟩
  | isTrue ne =>
    let vs := (xs.map Prod.snd).dropLast
    let test := allOrdinary (ordinary G ts tsEq) vs
    have size : vs.length≤xs.length := by simp [vs]
    have check := test.ops_le.trans (Nat.mul_le_mul_left (2*(n+m)+1) size)
    match test.value with
    | isFalse bad =>
      dsimp only [vs] at bad
      exact ⟨⟨none,diff.ops+1+2*xs.length+test.ops,by
        have z := diff.ops_le
        dsimp [emissionLimit]
        nlinarith only [z,check,Nat.zero_le (G.nV*xs.length)]⟩,by simp only [emitWalk,dif_pos ne,dif_neg bad]⟩
    | isTrue yes =>
      dsimp only [vs] at yes
      let out := eraseRouteWithWork ne xs (src ▸ dst ▸ hw) yes
      have spec := eraseRouteWithWork_spec ne xs (src ▸ dst ▸ hw) yes
      exact ⟨⟨some out.value,diff.ops+1+2*xs.length+test.ops+out.ops,by
        have z := diff.ops_le
        have done : out.ops≤xs.length*(G.nV+1) := spec.2
        dsimp [emissionLimit]
        nlinarith only [z,done,check]⟩,by
        simp only [emitWalk,dif_pos ne,dif_pos yes,Option.some.injEq]
        exact spec.1⟩

private def knownRoot (v : Fin G.nV) (existsRoot : (terminalAt G v.val).isSome=true)
    (ts : List (Terminal n m)) (tsEq : ts=terms n m) :
    {out : BoundedWork {t : Terminal n m // (G.terminal t).val=v.val} (2*(n+m)) //
      out.value=(terminalAt G v.val).get existsRoot} := by
  let r := root G ts tsEq v.val
  have present : r.val.value.isSome=true := by rw [r.property];exact existsRoot
  exact ⟨⟨r.val.value.get present,r.val.ops,r.val.ops_le⟩,by simp only [r.property]⟩

private def emitChain (D : Diagram G a)
    (terminal : ∀ p,D.seam p=none → (terminalAt G (D.gate p).val).isSome=true)
    (p : End a) (free : D.seam p=none) (z : (t : End a) × Chain D p t) :=
  if number p<number z.1 then
    let s := (terminalAt G (D.gate p).val).get (terminal p free)
    let t := (terminalAt G (D.gate z.1).val).get (terminal z.1 z.2.free_end)
    emitWalk s.val t.val (Fin.ext s.property).symm (Fin.ext t.property).symm z.2.walk.steps z.2.walk.validSteps
  else none

def emitFrom (D : Diagram G a)
    (terminal : ∀ p,D.seam p=none → (terminalAt G (D.gate p).val).isSome=true)
    (p : End a) : Option (Route G) :=
  if free : D.seam p=none then
    let z := trace D p free
    emitChain D terminal p free ⟨z.1,z.2.val⟩
  else none

def endLimit (G : Network n m) (a volume : Nat) :=
  6+4*(n+m)+a+(2*(n+m)+G.nV+5)*volume

/-- The endpoint lookup and orientation use a cached seam table.
Every forward or reverse copied step, every interior check and every
suffix scan emitted by the eraser contributes to the returned charge. -/
def meteredEnd (D : Diagram G a)
    (terminal : ∀ p,D.seam p=none → (terminalAt G (D.gate p).val).isSome=true)
    (ts : List (Terminal n m)) (tsEq : ts=terms n m) (p : End a) :
    {out : BoundedWork (Option (Route G)) (endLimit G a (WalkMass D)) // out.value=emitFrom D terminal p} := by
  if free : D.seam p=none then
    let traceRun := cachedTrace D p free
    let z := traceRun.val.value
    have movement := traceRun.val.ops_le
    have same : z=⟨(trace D p free).1,(trace D p free).2.val⟩ := traceRun.property
    have rendered : emitFrom D terminal p=emitChain D terminal p free z := by
      unfold emitFrom
      rw [dif_pos free]
      exact congrArg (emitChain D terminal p free) same.symm
    if picked : number p<number z.1 then
      let s := knownRoot (D.gate p) (terminal p free) ts tsEq
      let t := knownRoot (D.gate z.1) (terminal z.1 z.2.free_end) ts tsEq
      let copied := physicalSteps D z.2
      have equal := (physicalSteps_eq D z.2).1
      have walk : G.WalksTo (D.gate p) copied.value (D.gate z.1) := by rw [show copied.value=_ from equal];exact z.2.walk.validSteps
      let out := physicalEmit s.val.value.val t.val.value.val (Fin.ext s.val.value.property).symm
        (Fin.ext t.val.value.property).symm copied.value walk ts tsEq
      have physical : copied.value.length≤WalkMass D := by
        rw [show copied.value=_ from equal,same]
        change (trace D p free).2.val.walk.steps.length≤WalkMass D
        have h := trace_physical_steps D p free;dsimp only at h;omega
      let fee := 3+traceRun.val.ops+s.val.ops+t.val.ops+copied.ops+out.val.ops
      have work : fee≤endLimit G a (WalkMass D) := by
        have bs := s.val.ops_le
        have bt := t.val.ops_le
        have costs := out.val.ops_le
        have cp : copied.ops=copied.value.length := (physicalSteps_eq D z.2).2.trans (congrArg List.length equal.symm)
        have er := Nat.mul_le_mul_left (2*(n+m)+G.nV+4) physical
        dsimp only [emissionLimit] at costs
        dsimp only [fee,endLimit]
        nlinarith only [movement,bs,bt,cp,costs,er,physical]
      refine ⟨⟨out.val.value,fee,work⟩,?_⟩
      rw [out.property,rendered,emitChain,if_pos picked]
      simp only [s.property,t.property,show copied.value=_ from equal]
    else
      refine ⟨⟨none,3+traceRun.val.ops,by dsimp [endLimit];omega⟩,?_⟩
      rw [rendered,emitChain,if_neg picked]
  else
    exact ⟨⟨none,1,by dsimp [endLimit];omega⟩,by simp [emitFrom,free]⟩

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
