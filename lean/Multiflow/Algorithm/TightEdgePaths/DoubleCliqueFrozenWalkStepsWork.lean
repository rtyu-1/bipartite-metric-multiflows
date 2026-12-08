import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkVolume
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCG

/-! A fuel-bounded open walk uses one indexed seam read at each
fragment. Emit both fragment orientations into a tail list, preserving
the original physical steps without repeated append or reversal. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace
open Multiflow.DoubleClique.Sewing Multiflow.AlgorithmArithmeticCG
open private append_steps from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkGeometry
variable {n m a : ℕ} {G : Network n m}

private def fuel (D : Diagram G a) (p : End a) : Nat → Work (Option ((q : End a) × Chain D p q))
  | 0 => ⟨none,0⟩
  | k+1 =>
    match h : D.seam (flip p) with
    | none => ⟨some ⟨flip p,.last p h⟩,1⟩
    | some (e,q) =>
      let r := fuel D q k
      ⟨r.value.map (fun z => ⟨z.1,.next e h z.2⟩),r.ops+1⟩

private theorem fuel_chain (D : Diagram G a) {p q : End a} (c : Chain D p q) (k : Nat)
    (h : c.atoms.length≤k) :
    (fuel D p k).value=some ⟨q,c⟩ ∧ (fuel D p k).ops=c.atoms.length := by
  induction c generalizing k with
  | last p endp =>
    cases k with
    | zero => simp [Chain.atoms] at h
    | succ k =>
      have done : fuel D p (k+1)=⟨some ⟨flip p,.last p endp⟩,1⟩ := by
        rw [fuel]
        split
        next h => rfl
        next e q h => rw [endp] at h;cases h
      simp [done,Chain.atoms]
  | @next p z q e pair c ih =>
    cases k with
    | zero => simp [Chain.atoms] at h
    | succ k =>
      have lim : c.atoms.length≤k := by simpa [Chain.atoms] using h
      obtain ⟨out,cost⟩ := ih k lim
      have done : fuel D p (k+1)=⟨some ⟨q,.next e pair c⟩,c.atoms.length+1⟩ := by
        rw [fuel]
        split
        next bad => rw [pair] at bad;cases bad
        next e' z' h =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans pair))
          simp [out,cost]
      simp [done,Chain.atoms]

def cachedTrace (D : Diagram G a) (p : End a) (free : D.seam p=none) :
    {r : BoundedWork ((q : End a) × Chain D p q) a //
      r.value=⟨(trace D p free).1,(trace D p free).2.val⟩} := by
  let z := trace D p free
  let run := fuel D p a
  have hit := fuel_chain D z.2.val a z.2.property.2
  have ok : run.value.isSome := by rw [show run.value=_ from hit.1];rfl
  exact ⟨⟨run.value.get ok,run.ops,hit.2.le.trans z.2.property.2⟩,by simp only [show run.value=_ from hit.1];rfl⟩

private def prepend : {u v : Fin G.nV} → Walk G u v → Bool → List (Fin G.nE × Fin G.nV) →
    Work (List (Fin G.nE × Fin G.nV))
  | _,_,.nil _,_,xs => ⟨xs,0⟩
  | u,_,.cons e _ tail,true,xs =>
    let r := prepend tail true ((e,u)::xs)
    ⟨r.value,r.ops+1⟩
  | _,_,.cons (v:=v) e _ tail,false,xs =>
    let r := prepend tail false xs
    ⟨(e,v)::r.value,r.ops+1⟩

private theorem prepend_eq {u v : Fin G.nV} (w : Walk G u v) (back : Bool) (xs) :
    (prepend w back xs).value = (if back then w.reverse.steps else w.steps)++xs ∧
    (prepend w back xs).ops = w.steps.length := by
  induction w generalizing xs with
  | nil => cases back <;> simp [prepend,Walk.reverse,Walk.steps]
  | @cons u v z e h tail ih =>
    cases back <;> simp [prepend,ih,Walk.reverse,Walk.steps,append_steps,List.append_assoc]

private theorem reverse_length {u v : Fin G.nV} (w : Walk G u v) : w.reverse.steps.length=w.steps.length := by
  induction w with
  | nil => rfl
  | cons e h tail ih => simp [Walk.reverse,append_steps,Walk.steps,ih]

private def fragment (D : Diagram G a) (p : End a) (xs) :=
  prepend (D.inside p.1) p.2 xs

private theorem fragment_eq (D : Diagram G a) (p : End a) (xs) :
    (fragment D p xs).value=(D.oriented p).steps++xs ∧
    (fragment D p xs).ops=(D.oriented p).steps.length := by
  rcases p with ⟨i,b⟩
  cases b <;> simp [fragment,prepend_eq,Diagram.oriented,reverse_length]

def physicalSteps (D : Diagram G a) {p t : End a} : Chain D p t → Work (List (Fin G.nE × Fin G.nV))
  | .last p _ => fragment D p []
  | .next (p:=p) (q:=q) e _ c =>
    let tail := physicalSteps D c
    let h := fragment D p ((e,D.gate q)::tail.value)
    ⟨h.value,tail.ops+h.ops+1⟩

theorem physicalSteps_eq (D : Diagram G a) {p t : End a} (c : Chain D p t) :
    (physicalSteps D c).value=c.walk.steps ∧ (physicalSteps D c).ops=c.walk.steps.length := by
  induction c with
  | last p free => simp [physicalSteps,fragment_eq,Chain.walk]
  | @next p q t e h c ih =>
    simp [physicalSteps,fragment_eq,ih,Chain.walk,append_steps,Walk.steps,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

end Multiflow.DoubleClique.Island.Frozen.WalkTrace
