import Multiflow.Results.FixedDemands.DoubleTriangleGrid

/-! Four copies of the nine-edge tree share the six original triangle
terminals. The last two copies rotate the blue leaves by one position. -/
namespace Multiflow.FixedLower

/-- Vertices `0,…,5` are the terminals. Each group of four subsequent vertices
consists of a center followed by its three forks. -/
def supply : Instance where
  nV := 22
  nE := 36
  terminal := fun blue i => if blue then ⟨3+i.val,by omega⟩ else ⟨i.val,by omega⟩
  terminal_injective := by decide
  capacity := fun _ => 1
  demand := fun p => if p.side then 2 else 1
  edge := fun e =>
    let r := e.val / 9
    let i := e.val % 9 / 3
    let j := e.val % 3
    let δ := if r<2 then 0 else 1
    let v : Fin 22 := if j=0 then ⟨i,by dsimp [i]; omega⟩
      else if j=1 then ⟨3+(i+δ)%3,by omega⟩ else ⟨6+4*r,by dsimp [r]; omega⟩
    (v,⟨7+4*r+i,by dsimp [r,i]; omega⟩)

/-- Signed prices on just the first tree. The three red spokes and the
three center spokes carry signs `+,+,−`, and the blue spokes the opposite. -/
def positive (e : Fin 36) : Bool := [0,2,3,5,7].contains e.val
def negative (e : Fin 36) : Bool := [1,4,6,8].contains e.val

def edgeCount (p : Route supply) (pick : Fin 36 → Bool) : ℕ :=
  ∑ e, if pick e && p.uses e then 1 else 0

def marked (p : Route supply) : Bool := p.uses (0 : Fin 36) && p.uses (3 : Fin 36)

end Multiflow.FixedLower
