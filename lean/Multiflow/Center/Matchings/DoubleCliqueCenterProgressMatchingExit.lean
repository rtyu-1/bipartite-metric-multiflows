import Multiflow.Center.Matchings.DoubleCliqueCenterProgressMatchedPaths
import Multiflow.Center.Configuration.DoubleCliqueCenterTerminalCount

/-! Assemble all three-edge paths directly from the graph's single true
arm and single compatible matched edge at each ordinary vertex. -/
namespace Karzanov.DoubleClique.Island.CenterProgress
noncomputable section
open CutParity
open private incident from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
open scoped Classical
variable {n m : ℕ} {G : Network n m}

abbrev Vertex (G : Network n m) := {v : Fin G.nV // Ordinary G v}
def Touches (G : Network n m) (e : Fin G.nE) (v : Fin G.nV) := (G.edge e).1=v ∨ (G.edge e).2=v

/-- Each ordinary vertex has its own true terminal arm and belongs to one
of the selected compatible physical ordinary edges. -/
structure RootedMatching (G : Network n m) where
  root : Vertex G → Terminal n m
  arm : Vertex G ↪ Fin G.nE
  joins : ∀ v, G.Joins (arm v) v.val (G.terminal (root v))
  onlyArm : ∀ v e t, G.Joins e v.val (G.terminal t) → arm v = e
  selected : Finset (Fin G.nE)
  ordinary : ∀ e ∈ selected, IsOrdinaryEdge G e
  reward : ∀ e (he : e ∈ selected),
    dist (root ⟨(G.edge e).1,(ordinary e he).1⟩) (root ⟨(G.edge e).2,(ordinary e he).2⟩) = 2
  matching : ∀ v : Vertex G, ∃! e, e ∈ selected ∧ Touches G e v.val

namespace RootedMatching
variable (M : RootedMatching G)
abbrev Row := {e : Fin G.nE // e ∈ M.selected}
private def tail (i : M.Row) : Vertex G := ⟨(G.edge i.val).1,(M.ordinary i.val i.property).1⟩
private def head (i : M.Row) : Vertex G := ⟨(G.edge i.val).2,(M.ordinary i.val i.property).2⟩
private def endAt (i : M.Row) (b : Bool) := if b then M.head i else M.tail i
private theorem touch (i : M.Row) (b : Bool) : Touches G i.val (M.endAt i b).val := by
  cases b <;> simp [Touches,endAt,head,tail]
private theorem ends_ne (i : M.Row) : M.tail i ≠ M.head i := by
  intro same
  have far : dist (M.root (M.tail i)) (M.root (M.head i)) = 2 := M.reward i.val i.property
  rw [same] at far
  cases h : M.root (M.head i) <;> simp [h,dist] at far
private theorem end_inj {i j : M.Row} {a b : Bool} (eq : M.endAt i a = M.endAt j b) : i=j ∧ a=b := by
  have uniqueEdge := M.matching (M.endAt i a)
  have ij : i=j := Subtype.ext (uniqueEdge.unique ⟨i.property,M.touch i a⟩ ⟨j.property,eq ▸ M.touch j b⟩)
  subst j
  refine ⟨rfl,?_⟩
  cases a <;> cases b <;> simp_all [endAt, M.ends_ne, Ne.symm (M.ends_ne i)]
private theorem arm_mid (v : Vertex G) (i : M.Row) : M.arm v ≠ i.val := by
  intro eq
  have joined := M.joins v
  rw [eq] at joined
  rcases joined with h|h
  · exact (M.ordinary i.val i.property).2 _ (congrArg Prod.snd h)
  · exact (M.ordinary i.val i.property).1 _ (congrArg Prod.fst h)

private def edgeAt (i : M.Row) (k : Fin 3) : Fin G.nE := ![M.arm (M.tail i),i.val,M.arm (M.head i)] k
private theorem edge_injective : Function.Injective (fun a : M.Row × Fin 3 => M.edgeAt a.1 a.2) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have same {a b : Bool} (h : M.arm (M.endAt i a) = M.arm (M.endAt j b)) : i=j ∧ a=b :=
    M.end_inj (M.arm.injective h)
  fin_cases k <;> fin_cases l
  · exact Prod.ext (same (a := false) (b := false) h).1 rfl
  · exact (M.arm_mid (M.tail i) j h).elim
  · exact Bool.noConfusion (same (a := false) (b := true) h).2
  · exact (M.arm_mid (M.tail j) i h.symm).elim
  · exact Prod.ext (Subtype.ext h) rfl
  · exact (M.arm_mid (M.head j) i h.symm).elim
  · exact Bool.noConfusion (same (a := true) (b := false) h).2
  · exact (M.arm_mid (M.head i) j h).elim
  · exact Prod.ext (same (a := true) (b := true) h).1 rfl

/-- The row indices are the selected original ordinary edge IDs. -/
def paths (c : Fin G.nE → ℕ) (one : ∀ e, c e=1) (nd : NoSleeves.NoDirect c) : MatchedPaths G M.Row where
  edge := ⟨_, M.edge_injective⟩
  gate i b := (M.endAt i b).val
  root i b := M.root (M.endAt i b)
  ordinary i b := (M.endAt i b).property
  left i := M.joins (M.tail i)
  middle _ := .inl rfl
  right i := M.joins (M.head i)
  gates_apart i h := M.ends_ne i (Subtype.ext h)
  reward i := M.reward i.val i.property
  covers e u t j := by
    have ord : Ordinary G u := by
      intro r hu
      have z := nd e r t (hu ▸ j)
      rw [one] at z; contradiction
    let v : Vertex G := ⟨u,ord⟩
    have own : M.arm v = e := M.onlyArm v e t j
    obtain ⟨i,⟨hi,atV⟩,_⟩ := M.matching v
    refine ⟨⟨i,hi⟩,?_⟩
    rcases atV with atV|atV
    · exact Or.inl ((congrArg M.arm (show M.tail ⟨i,hi⟩ = v from Subtype.ext atV)).trans own)
    · exact Or.inr ((congrArg M.arm (show M.head ⟨i,hi⟩ = v from Subtype.ext atV)).trans own)

private theorem incident_arm (u v : Vertex G) (h : Touches G (M.arm u) v.val) : u=v := by
  have j := M.joins u
  rcases j with j|j <;> rcases h with h|h <;> rw [j] at h
  · exact Subtype.ext h
  · exact (v.property _ h.symm).elim
  · exact (v.property _ h.symm).elim
  · exact Subtype.ext h

/-- At every ordinary site the corresponding actual complete split preserves
this stock. Consequently an exhaustive strict split scan on a nonempty
component is incompatible with the matching. -/
theorem contradicts_miss {B : Input n m} (M : RootedMatching B.G) (v : Vertex B.G)
    (loopless : ∀ e, 0 < B.c e → B.G.edge e ≠ (v.val,v.val))
    (dual : ∀ H : Network n m, PinnedDuality H) : False := by
  obtain ⟨i,⟨hi,hit⟩,unique⟩ := M.matching v
  obtain ⟨D,d₀,d₁⟩ := fourFork_starting_at B.normal v.property loopless (M.arm v) i
    (M.arm_mid v ⟨i,hi⟩) (by rw [B.one]; decide) (by rw [B.one]; decide) (incident (M.joins v)) hit
  let P := M.paths B.c B.one B.noDirect
  apply P.contradicts_miss D (dual _)
  rintro b ⟨⟨j,k⟩,eq⟩
  have x := incident (D.joined (1,b))
  have a : D.arm (1,b) ≠ M.arm v := by rw [← d₀]; exact D.arm.injective.ne (by cases b <;> decide)
  have m : D.arm (1,b) ≠ i := by rw [← d₁]; exact D.arm.injective.ne (by cases b <;> decide)
  have used {w : Vertex B.G} (h : M.arm w = D.arm (1,b)) : False :=
    a (h.symm.trans (congrArg M.arm (M.incident_arm _ _ (h ▸ x))))
  fin_cases k
  · exact used (w := M.tail j) eq
  · have hj : j.val = D.arm (1,b) := eq
    exact m (hj.symm.trans (unique j.val ⟨j.property,hj ▸ x⟩))
  · exact used (w := M.head j) eq

end RootedMatching
end
end Karzanov.DoubleClique.Island.CenterProgress
