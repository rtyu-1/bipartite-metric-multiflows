import Multiflow.Algorithm.PathRecovery.DoubleCliqueEraseRoute
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCG

/-! Erase a physical walk from the end. A single suffix search both
decides whether a vertex was revisited and returns the retained suffix. -/
namespace Multiflow.DoubleClique.Sewing
open Multiflow.AlgorithmArithmeticCG
open private eraseSteps cutSuffix from Multiflow.Algorithm.PathRecovery.DoubleCliqueEraseRoute
open private dropLast_sublist from Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
variable {n m : ℕ} {G : Network n m}

private def suffix (target u : Fin G.nV) (xs : List (Fin G.nE × Fin G.nV)) :
    Work (Option (List (Fin G.nE × Fin G.nV))) :=
  if target=u then ⟨some xs,1⟩ else match xs with
    | [] => ⟨none,1⟩
    | x::tail => let r := suffix target x.2 tail; ⟨r.value,r.ops+1⟩

private theorem suffix_value (target u v : Fin G.nV) (xs : List (Fin G.nE × Fin G.nV))
    (hw : G.WalksTo u xs v) (nd : (u::xs.map Prod.snd).Nodup) :
    (suffix target u xs).value = if mem : target∈u::xs.map Prod.snd then some (cutSuffix xs hw nd mem).val else none := by
  induction xs generalizing u with
  | nil =>
    by_cases eq : target=u <;> simp [suffix,eq,cutSuffix]
  | cons x xs ih =>
    by_cases eq : target=u
    · subst target; simp [suffix,cutSuffix]
    · have rest := ih x.2 hw.2 (List.nodup_cons.mp nd).2
      rw [suffix]
      simp only [if_neg eq]
      rw [rest]
      by_cases hit : target∈x.2::xs.map Prod.snd
      · have outer : target∈u::(x::xs).map Prod.snd := List.mem_cons_of_mem u hit
        rw [dif_pos hit,dif_pos outer]
        congr 1
        conv_rhs => rw [cutSuffix]
        simp only [dif_neg eq]
      · have miss : target∉u::(x::xs).map Prod.snd := fun h => hit ((List.mem_cons.mp h).resolve_left eq)
        rw [dif_neg hit,dif_neg miss]

private theorem suffix_cost (target u : Fin G.nV) (xs : List (Fin G.nE × Fin G.nV)) :
    (suffix target u xs).ops ≤ xs.length+1 := by
  induction xs generalizing u with
  | nil => by_cases eq : target=u <;> simp [suffix,eq]
  | cons x xs ih =>
    by_cases eq : target=u
    · simp [suffix,eq]
    · simpa [suffix,eq] using Nat.add_le_add_right (ih x.2) 1

private def erase (u : Fin G.nV) : List (Fin G.nE × Fin G.nV) → Work (List (Fin G.nE × Fin G.nV))
  | [] => ⟨[],0⟩
  | x::xs =>
    let r := erase x.2 xs
    let s := suffix u x.2 r.value
    ⟨s.value.getD (x::r.value),r.ops+s.ops+1⟩

private theorem erase_eq {u v : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo u xs v) :
    (erase u xs).value = (eraseSteps xs hw).val := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    let z := eraseSteps xs hw.2
    have eq : (erase x.2 xs).value=z.val := ih hw.2
    change (suffix u x.2 (erase x.2 xs).value).value.getD (x::(erase x.2 xs).value) = _
    rw [eq,suffix_value u x.2 v z.val z.property.1 z.property.2.1]
    conv_rhs => rw [eraseSteps]
    by_cases hit : u∈x.2::z.val.map Prod.snd
    · simp only [dif_pos hit,Option.getD_some]
      change u∈x.2::(eraseSteps xs hw.2).val.map Prod.snd at hit
      simp only [dif_pos hit]
      rfl
    · simp only [dif_neg hit,Option.getD_none]
      change u∉x.2::(eraseSteps xs hw.2).val.map Prod.snd at hit
      simp only [dif_neg hit]
      rfl

private theorem erase_cost {u v : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo u xs v) :
    (erase u xs).ops ≤ xs.length*(G.nV+1) := by
  induction xs generalizing u with
  | nil => simp [erase]
  | cons x xs ih =>
    let z := eraseSteps xs hw.2
    have len := z.property.2.1.length_le_card
    simp only [List.length_cons,List.length_map,Fintype.card_fin] at len
    have scan := suffix_cost u x.2 (erase x.2 xs).value
    rw [erase_eq xs hw.2] at scan
    change (suffix u x.2 (eraseSteps xs hw.2).val).ops≤z.val.length+1 at scan
    have one : (suffix u x.2 (erase x.2 xs).value).ops ≤ G.nV := by
      rw [erase_eq xs hw.2]
      exact scan.trans len
    have tail := ih hw.2
    simp only [erase,List.length_cons,Nat.succ_mul]
    omega

/-- Returned vertices and physical edge IDs agree with the original eraser.
The charge counts tested suffix vertices and one update per physical step. -/
def eraseRouteWithWork {s t : Terminal n m} (ne : s≠t) (xs : List (Fin G.nE × Fin G.nV))
    (hw : G.WalksTo (G.terminal s) xs (G.terminal t))
    (proper : ∀ v∈(xs.map Prod.snd).dropLast,∀ a,v≠G.terminal a) : Work (Route G) := by
  let run := erase (G.terminal s) xs
  have eq := erase_eq xs hw
  have kept : G.WalksTo (G.terminal s) run.value (G.terminal t) ∧
      (G.terminal s::run.value.map Prod.snd).Nodup ∧ run.value.Sublist xs := eq ▸ (eraseSteps xs hw).property
  exact ⟨⟨s,t,ne,run.value,kept.1,kept.2.1,fun v hv => proper v
    ((dropLast_sublist (kept.2.2.map Prod.snd)).subset hv)⟩,run.ops⟩

theorem eraseRouteWithWork_spec {s t : Terminal n m} (ne : s≠t) (xs : List (Fin G.nE × Fin G.nV))
    (hw : G.WalksTo (G.terminal s) xs (G.terminal t))
    (proper : ∀ v∈(xs.map Prod.snd).dropLast,∀ a,v≠G.terminal a) :
    (eraseRouteWithWork ne xs hw proper).value=(eraseRoute ne xs hw proper).val ∧
    (eraseRouteWithWork ne xs hw proper).ops≤xs.length*(G.nV+1) := by
  constructor
  · unfold eraseRouteWithWork eraseRoute
    dsimp only
    congr 1
    exact erase_eq xs hw
  · exact erase_cost xs hw

end Multiflow.DoubleClique.Sewing
