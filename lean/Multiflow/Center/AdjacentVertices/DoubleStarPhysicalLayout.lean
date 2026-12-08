import Multiflow.Center.AdjacentVertices.DoubleStarExteriorLayout
import Multiflow.Center.AdjacentVertices.DoubleStarWitnessAccounting

/-! Disjoint physical edge identifiers for adjacent four-arm vertices.
Repeated outer neighbors do not identify their leaf incidences. -/
namespace Multiflow.DoubleClique.DoubleStarExterior
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm DoubleStarWitness
variable {n m a d : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v w : Fin G.nV}
variable {D : FourFork G c v} {E : FourFork G c w} {i j : FourPorts}

/-- The six external incidences, ordered as the terminal arms followed by
the outer leaves. The two omitted fork slots are the shared physical edge. -/
structure SpokeOrder (i j : FourPorts) (a d : ℕ) where
  slots : (Fin a ⊕ Fin d) ↪ Bool × FourPorts
  away : ∀ k, (slots k).2 ≠ if (slots k).1 then j else i
  cover : ∀ g z, z ≠ (if g then j else i) → ∃ k, slots k = (g,z)

def spokeEdge (D : FourFork G c v) (E : FourFork G c w) (z : Bool × FourPorts) :=
  if z.1 then E.arm z.2 else D.arm z.2

def spokeVertex (D : FourFork G c v) (E : FourFork G c w) (z : Bool × FourPorts) :=
  if z.1 then E.neighbor z.2 else D.neighbor z.2

variable (P : SpokeOrder i j a d)

private def edgeAt : (Unit ⊕ (Fin a ⊕ Fin d)) → Fin G.nE
  | .inl _ => D.arm i
  | .inr k => spokeEdge D E (P.slots k)

private theorem source_ne (h : Shared D E i j) (k) : edgeAt (D:=D) (E:=E) P (.inr k) ≠ D.arm i := by
  intro eq
  generalize loc : P.slots k = t at *
  obtain ⟨g,z⟩ := t
  have nz := P.away k
  rw [loc] at nz
  change spokeEdge D E (P.slots k) = _ at eq
  rw [loc] at eq
  cases g with
  | false => exact nz (D.arm.injective eq)
  | true => exact nz (h.unique i z eq.symm).2

private theorem edgeInj (h : Shared D E i j) : Function.Injective (edgeAt (D:=D) (E:=E) P) := by
  rintro (⟨⟩|k) (⟨⟩|l) eq
  · rfl
  · exact (source_ne P h l eq.symm).elim
  · exact (source_ne P h k eq).elim
  · apply congrArg Sum.inr
    apply P.slots.injective
    have nk := P.away k
    have nl := P.away l
    change spokeEdge D E (P.slots k) = spokeEdge D E (P.slots l) at eq
    generalize hk : P.slots k = x at *
    generalize hl : P.slots l = y at *
    rcases x with ⟨b,z⟩; rcases y with ⟨a,t⟩
    cases b <;> cases a
    · exact congrArg (Prod.mk false) (D.arm.injective eq)
    · exact (nk (h.unique z t eq).1).elim
    · exact (nl (h.unique t z eq.symm).1).elim
    · exact congrArg (Prod.mk true) (E.arm.injective eq)

private theorem external_away (h : Shared D E i j) (di : Function.Injective D.neighbor)
    (ei : Function.Injective E.neighbor) (k) :
    spokeVertex D E (P.slots k) ≠ v ∧ spokeVertex D E (P.slots k) ≠ w := by
  have skipped := P.away k
  generalize loc : P.slots k = x at *
  rcases x with ⟨g,t⟩
  cases g with
  | false => exact ⟨D.away t, fun eq => skipped (di (eq.trans h.across.symm))⟩
  | true => exact ⟨fun eq => skipped (ei (eq.trans h.back.symm)), E.away t⟩

private theorem classify_edge (h : Shared D E i j) (z : Fin G.nE) (live : 0 < c z)
    (incident : ¬ exterior G v w z) : ∃ k, edgeAt (D:=D) (E:=E) P k = z := by
  have visit (g : Bool) (t : FourPorts) (eq : spokeEdge D E (g,t)=z) :
      ∃ k, edgeAt (D:=D) (E:=E) P k = z := by
    by_cases shared : t=(if g then j else i)
    · refine ⟨.inl (),?_⟩
      cases g with
      | false => change t=i at shared
                 change D.arm t=z at eq
                 exact (congrArg D.arm shared.symm).trans eq
      | true =>
        change t=j at shared
        change E.arm t=z at eq
        exact h.same.trans ((congrArg E.arm shared.symm).trans eq)
    · obtain ⟨k,loc⟩ := P.cover g t shared
      exact ⟨.inr k, by change spokeEdge D E (P.slots k)=z; rw [loc]; exact eq⟩
  by_cases left : (G.edge z).1=v ∨ (G.edge z).2=v
  · obtain ⟨t,e⟩ := D.cover z live left
    exact visit false t e
  · have right : (G.edge z).1=w ∨ (G.edge z).2=w := by
      unfold exterior at incident
      tauto
    obtain ⟨t,e⟩ := E.cover z live right
    exact visit true t e

def ofForks (h : Shared D E i j) (di : Function.Injective D.neighbor) (ei : Function.Injective E.neighbor)
    (roots : Fin a → Terminal n m) (terminal : ∀ k, spokeVertex D E (P.slots (.inl k)) = G.terminal (roots k)) :
    Layout G c v w a d where
  leftOrd := D.ordinary
  rightOrd := E.ordinary
  apart := fun eq => D.away i (h.across.trans eq.symm)
  armSide k := (P.slots (.inl k)).1
  armRoot := roots
  portSide k := (P.slots (.inr k)).1
  portVertex k := spokeVertex D E (P.slots (.inr k))
  portAway k := external_away P h di ei (.inr k)
  edge := ⟨edgeAt P,edgeInj P h⟩
  unit := by
    rintro (⟨⟩|k)
    · exact D.live i
    · change c (spokeEdge D E (P.slots k))=1
      generalize P.slots k=t
      rcases t with ⟨b,z⟩
      cases b
      · exact D.live z
      · exact E.live z
  common := h.across ▸ D.joined i
  arm := by
    intro k
    rw [←terminal]
    change G.Joins (spokeEdge D E (P.slots (.inl k))) _ _
    generalize P.slots (.inl k)=t
    rcases t with ⟨b,z⟩
    cases b
    · exact D.joined z
    · exact E.joined z
  port := by
    intro k
    change G.Joins (spokeEdge D E (P.slots (.inr k))) _ _
    generalize P.slots (.inr k)=t
    rcases t with ⟨b,z⟩
    cases b
    · exact D.joined z
    · exact E.joined z
  cover := classify_edge P h

/-- A port's two companions, with the optional swap used in the finite quotient. -/
def nextPort (k : Fin 3) (flip : Bool) : Fin 3 := if flip then k+2 else k+1

def otherPort (k : Fin 3) (flip : Bool) : Fin 3 := nextPort k (!flip)

def oneOneSlots (i j : Fin 3) (l h : Bool) : Fin 2 ⊕ Fin 4 → Bool × FourPorts
  | .inl k => ![(false,(0,false)),(true,(0,false))] k
  | .inr k => ![(false,port (nextPort i l)),(false,port (otherPort i l)),
                   (true,port (nextPort j h)),(true,port (otherPort j h))] k

def oneOneOrder (i j : Fin 3) (l h : Bool) : SpokeOrder (port i) (port j) 2 4 where
  slots := ⟨oneOneSlots i j l h,
    (by decide +kernel : ∀ i j l h, Function.Injective (oneOneSlots i j l h)) i j l h⟩
  away := (by decide +kernel : ∀ i j l h k, (oneOneSlots i j l h k).2 ≠
    if (oneOneSlots i j l h k).1 then port j else port i) i j l h
  cover := (by decide +kernel : ∀ i j l h (g : Bool) z, z ≠ (if g then port j else port i) →
    ∃ k, oneOneSlots i j l h k=(g,z)) i j l h

/-- At the two-arm endpoint the surviving exterior port is (1,true).
The two arms may be exchanged before the root names are standardized. -/
def oneTwoSlots (i : Fin 3) (l h : Bool) : Fin 3 ⊕ Fin 3 → Bool × FourPorts
  | .inl k => ![(false,(0,false)),(true,(0,h)),(true,(0,!h))] k
  | .inr k => ![(false,port (nextPort i l)),(false,port (otherPort i l)),(true,(1,true))] k

def oneTwoOrder (i : Fin 3) (l h : Bool) : SpokeOrder (port i) (1,false) 3 3 where
  slots := ⟨oneTwoSlots i l h,
    (by decide +kernel : ∀ i l h, Function.Injective (oneTwoSlots i l h)) i l h⟩
  away := (by decide +kernel : ∀ i l h k, (oneTwoSlots i l h k).2 ≠
    if (oneTwoSlots i l h k).1 then (1,false) else port i) i l h
  cover := (by decide +kernel : ∀ i l h (g : Bool) z, z ≠ (if g then (1,false) else port i) →
    ∃ k, oneTwoSlots i l h k=(g,z)) i l h

/-- The two terminal slots and four outer leaves are in the order of the
one-arm rows of the enumeration. -/
def oneOneLayout {i j : Fin 3} (l h : Bool) (shared : Shared D E (port i) (port j))
    (di : Function.Injective D.neighbor) (ei : Function.Injective E.neighbor)
    (s t : Terminal n m) (ds : D.neighbor (0,false)=G.terminal s)
    (et : E.neighbor (0,false)=G.terminal t) : Layout G c v w 2 4 :=
  ofForks (oneOneOrder i j l h) shared di ei ![s,t] (by
    intro k; fin_cases k
    · exact ds
    · exact et)

end Multiflow.DoubleClique.DoubleStarExterior
