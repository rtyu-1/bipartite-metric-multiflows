import Multiflow.Algorithm.Certificates.AlgorithmCertificatePaths
import Mathlib.Data.Fintype.Card

/-! Enumerating simple physical paths by scanning incident edge IDs. The
visited-vertex guard prunes repeated vertices and discards loops. Parallel edge
IDs give distinct candidates. This enumeration serves the reference search. -/

namespace Multiflow.AlgorithmReference
open AlgorithmCertificate
variable {G : Instance}

private abbrev Steps (G : Instance) := List (Fin G.nE × Fin G.nV)

private def nextSteps (G : Instance) (v : Fin G.nV) (budget : Fin G.nE → Nat) :
    Steps G :=
  (List.finRange G.nE).filterMap fun e =>
    if budget e = 0 then none
    else if (G.edge e).1 = v then some (e,(G.edge e).2)
    else if (G.edge e).2 = v then some (e,(G.edge e).1)
    else none

private theorem next_mem {u v : Fin G.nV} {e : Fin G.nE} {budget : Fin G.nE → Nat}
    (edge : G.Joins e u v) (pos : 0 < budget e) : (e,v) ∈ nextSteps G u budget := by
  apply List.mem_filterMap.mpr
  refine ⟨e,List.mem_finRange _,?_⟩
  rcases edge with eq | eq
  · simp [eq,Nat.ne_of_gt pos]
  · by_cases h : v = u <;> simp [eq,h,Nat.ne_of_gt pos]

private def walkSteps (G : Instance) (target : Fin G.nV) (budget : Fin G.nE → Nat) :
    Nat → Fin G.nV → List (Fin G.nV) → List (Steps G)
  | 0,u,_ => if u = target then [[]] else []
  | n+1,u,seen =>
    if u = target then [[]] else
    (nextSteps G u budget).flatMap fun z =>
      if z.2 ∈ seen then [] else
        (walkSteps G target budget n z.2 (z.2 :: seen)).map (z :: ·)

private theorem target_mem {u t : Fin G.nV} {z : Fin G.nE × Fin G.nV} (rest : Steps G)
    (hw : G.WalksTo u (z::rest) t) : t ∈ ((z::rest).map Prod.snd) := by
  induction rest generalizing u z with
  | nil =>
    have h : z.2 = t := hw.2
    simp [h]
  | cons e rest ih =>
    exact List.mem_cons_of_mem _ (ih hw.2)

private theorem walkSteps_complete {t : Fin G.nV} (budget : Fin G.nE → Nat)
    (n : Nat) (u : Fin G.nV) (seen : List (Fin G.nV)) (here : u ∈ seen) (steps : Steps G)
    (hw : G.WalksTo u steps t) (fresh : ∀ x ∈ steps.map Prod.snd, x ∉ seen)
    (hn : (steps.map Prod.snd).Nodup) (bounded : steps.length ≤ n)
    (pos : ∀ z ∈ steps, 0 < budget z.1) :
    steps ∈ walkSteps G t budget n u seen := by
  induction n generalizing u seen steps with
  | zero =>
    have : steps = [] := List.length_eq_zero_iff.mp (by omega)
    subst steps
    change u = t at hw
    simp [walkSteps,hw]
  | succ n ih =>
    cases steps with
    | nil =>
      change u = t at hw
      simp [walkSteps,hw]
    | cons z rest =>
      obtain ⟨e,v⟩ := z
      have cont : u ≠ t := fun eq => fresh t (target_mem rest hw) (eq ▸ here)
      obtain ⟨edge,walk⟩ := hw
      have notSeen : v ∉ seen := fresh v (by simp)
      have simpTail := List.nodup_cons.mp hn
      have small : rest.length ≤ n := by simp at bounded; omega
      simp only [walkSteps,cont,if_false]
      apply List.mem_flatMap.mpr
      refine ⟨(e,v),next_mem edge (pos (e,v) (by simp)),?_⟩
      simp only [notSeen,if_false,List.mem_map]
      refine ⟨rest,ih v (v::seen) (by simp) rest walk ?_ simpTail.2 small (fun z hz => pos z (by simp [hz])),rfl⟩
      intro x hx hx'
      rcases List.mem_cons.mp hx' with rfl | memSeen
      · exact simpTail.1 hx
      · exact fresh x (by simp [hx]) memSeen

private def decodeCandidate (G : Instance) (k : Commodity) (steps : Steps G) : Option (Route G) := do
  let (p,_) ← (RawPath.mk k 1 (steps.map fun z => (z.1.val,z.2.val))).decode G
  if p.commodity = k then some p else none

private theorem candidate_self (p : Route G) : decodeCandidate G p.commodity p.steps = some p := by
  have h : (RawPath.mk p.commodity 1 (p.steps.map fun z => (z.1.val,z.2.val))).decode G = some (p,1) :=
    RawPath.decode_encode (p,1)
  simp [decodeCandidate,h]

private theorem candidate_pair {k : Commodity} {steps : Steps G} {p : Route G}
    (h : decodeCandidate G k steps = some p) : p.commodity = k := by
  unfold decodeCandidate at h
  cases eq : (RawPath.mk k 1 (steps.map fun z => (z.1.val,z.2.val))).decode G with
  | none => simp [eq] at h
  | some pw =>
    obtain ⟨q,w⟩ := pw
    by_cases same : q.commodity = k <;> simp [eq,same] at h
    subst p
    exact same

/-- Enumerate the routes of a chosen commodity along edges of positive
remaining budget. The fuel bounds the number of distinct vertices visited. -/
def paths (G : Instance) (k : Commodity) (budget : Fin G.nE → Nat) : List (Route G) :=
  (walkSteps G (G.target k) budget G.nV (G.source k) [G.source k]).filterMap (decodeCandidate G k)

theorem paths_commodity {p : Route G} {k : Commodity} {budget : Fin G.nE → Nat}
    (hp : p ∈ paths G k budget) : p.commodity = k := by
  obtain ⟨_,_,h⟩ := List.mem_filterMap.mp hp
  exact candidate_pair h

theorem paths_complete (p : Route G) (budget : Fin G.nE → Nat)
    (pos : ∀ e, p.uses e = true → 0 < budget e) : p ∈ paths G p.commodity budget := by
  have simple := List.nodup_cons.mp p.simple
  have small : p.steps.length ≤ G.nV := by
    have h := Finset.card_le_card (Finset.subset_univ (p.steps.map Prod.snd).toFinset)
    simpa [List.toFinset_card_of_nodup simple.2] using h
  apply List.mem_filterMap.mpr
  refine ⟨p.steps,walkSteps_complete budget _ _ _ (by simp) _ p.walksTo ?_ simple.2 small ?_,candidate_self p⟩
  · intro x hx prev
    rcases List.mem_singleton.mp prev with rfl
    exact simple.1 hx
  · intro z hz
    exact pos z.1 (by simpa [Route.uses, List.contains_iff_mem] using List.mem_map_of_mem (f := Prod.fst) hz)

end Multiflow.AlgorithmReference
