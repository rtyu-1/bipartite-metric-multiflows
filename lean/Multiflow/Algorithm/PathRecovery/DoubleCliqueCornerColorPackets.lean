import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerCountRead

/-! Color refinement of pure-tag restoration.  A surviving old slot has a
separate budget for each source color.  Projecting an untouched route keeps
its orientation. Every route of a restored pair has the active color, since
neither input uses an old arm of a terminal of the other color. -/
namespace Multiflow.DoubleClique.Island.CornerColorPackets
open Sewing CornerPackets
open private project from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerWalkRead
open private indicator_hit from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ} {G H : Network n m} {e : Fin G.nE}
variable {red : Bool → Fin n} {blue : Bool → Fin m}

/-- The untouched path with the same edge IDs and the same orientation. -/
def plain (p : Route (tagNetwork e red blue))
    (old : ∀ j : Fin 4,j.natAdd G.nE ∉ p.steps.map Prod.fst) :
    {q : Route G // q.src=p.src ∧ q.dst=p.dst ∧ ∀ j,q.uses j=p.uses (j.castAdd 4)} := by
  let w := project (G:=G) _ p.steps p.walksTo old
  have vertices := congrArg (List.map Prod.snd) w.property
  simp only [oldSteps,List.map_map,Function.comp_def] at vertices
  let q : Route G := ⟨p.src,p.dst,p.distinct,w.val.steps,w.val.validSteps,
    by rw [vertices]; exact p.simple,by rw [vertices]; exact p.interior⟩
  refine ⟨q,rfl,rfl,fun j => ?_⟩
  change (w.val.steps.map Prod.fst).contains j=(p.steps.map Prod.fst).contains (j.castAdd 4)
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  conv_rhs => rw [← w.property]
  simp [oldSteps,List.map_map,Function.comp_def]
  constructor
  · exact fun h => ⟨j,h,rfl⟩
  · rintro ⟨a,h,same⟩
    exact (Fin.castAdd_inj.mp same) ▸ h

private theorem first_arm (p : Route G) :
    ∃ i v,G.Joins i v (G.terminal p.src) ∧ p.uses i=true := by
  cases h : p.steps with
  | nil =>
    have w := p.walksTo
    rw [h] at w
    exact (p.distinct (G.terminal_injective w)).elim
  | cons z xs =>
    have w := p.walksTo
    rw [h] at w
    exact ⟨z.1,z.2,Or.symm w.1,List.contains_iff_mem.mpr (by rw [h]; exact List.mem_cons_self)⟩

private theorem end_colors {s t : Terminal n m} (h : dist s t=2) :
    terminalBlue s=terminalBlue t := by cases s <;> cases t <;> simp_all [dist,terminalBlue]

private theorem used_in_bill (R : List (Route G)) (q : Route G) (mem : q∈R)
    (j : Fin G.nE) (used : q.uses j=true) : 0<bill R j := by
  obtain ⟨step,inside,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp used)
  exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨step,List.mem_flatMap.mpr ⟨q,mem,inside⟩,eq⟩)

/-- A tagged pair cannot restore a route starting at a terminal of another
color. Only the old-edge budgets and the physical ordinariness are needed. -/
theorem paired_color (ord : IsOrdinaryEdge G e) (color : Bool)
    (p : Bool → Route (tagNetwork e red blue))
    (roots : ∀ b,terminalBlue (p b).src=color ∧ terminalBlue (p b).dst=color)
    (R : List (Route G)) (budget : ∀ j,bill R j≤hit (p false) (j.castAdd 4)+
      hit (p true) (j.castAdd 4)+(if j=e then 1 else 0)) :
    ∀ q∈R,terminalBlue q.src=color := by
  intro q mem
  obtain ⟨j,v,arm,used⟩ := first_arm q
  have ne : j≠e := by
    rintro rfl
    rcases arm with eq|eq
    · exact ord.2 q.src (congrArg Prod.snd eq)
    · exact ord.1 q.src (congrArg Prod.fst eq)
  have alive := (used_in_bill R q mem j used).trans_le (budget j)
  have arm' : (tagNetwork e red blue).Joins (j.castAdd 4) v ((tagNetwork e red blue).terminal q.src) := by
    simpa [Network.Joins,tagNetwork,Fin.addCases_left] using arm
  have side (b : Bool) (h : (p b).uses (j.castAdd 4)=true) : terminalBlue q.src=color := by
    rcases end_of_used_arm (p b) arm' h with h|h
    · exact (congrArg terminalBlue h).trans (roots b).1
    · exact (congrArg terminalBlue h).trans (roots b).2
  by_cases a : (p false).uses (j.castAdd 4)=true
  · exact side _ a
  by_cases b : (p true).uses (j.castAdd 4)=true
  · exact side _ b
  simp [hit,a,b,ne] at alive

/-- Reward two and the touched tag identify both endpoint colors of each
input packet. -/
theorem paired_input_colors (color : Bool) (p : Bool→Route (tagNetwork e red blue))
    (used : ∀ b,(p b).uses ((tagIndex b color).natAdd G.nE)=true)
    (reward : score (p false)+score (p true)=4) :
    ∀ b, terminalBlue (p b).src=color ∧ terminalBlue (p b).dst=color := by
  have le (q : Route (tagNetwork e red blue)) : score q ≤ 2 := by
    unfold score
    cases q.src <;> cases q.dst <;> simp [dist] <;> split <;> omega
  have strong (b : Bool) : score (p b)=2 := by
    have a := le (p false)
    have v := le (p true)
    cases b <;> omega
  intro b
  have same := end_colors (strong b)
  have root : terminalBlue (tagRoot red blue b color)=color := by cases color <;> rfl
  rcases end_of_used_arm (p b) (joins_tag e red blue b color) (used b) with a|a
  · rw [a] at root
    exact ⟨root,same.symm.trans root⟩
  · rw [a] at root
    exact ⟨same.trans root,root⟩

end Multiflow.DoubleClique.Island.CornerColorPackets
