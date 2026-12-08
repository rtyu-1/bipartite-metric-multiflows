import Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerColorLedger
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueWeightedPackets

/-! Linear charges for restoring path packets, with both colors read on the original edge. -/
namespace Multiflow.DoubleClique.Island.MixedTagLedger
open CornerPackets WeightedPackets
open private total from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
variable {n m : ℕ} {G : Network n m}

inductive Test (G : Network n m) where
  | edge (j : Fin G.nE)
  | color (b : Bool)
  | reward

noncomputable def cost (e : Fin G.nE) : Test G → Route G → ℝ
  | .edge j,q => hit q j
  | .color b,q => if terminalBlue q.src=b then (hit q e:ℝ) else 0
  | .reward,q => -(score q:ℝ)

theorem eval_edge (e : Fin G.nE) (F : Stock G) (j : Fin G.nE) :
    eval F (cost e (.edge j))=load F j := by
  unfold eval load
  congr 1
  apply List.map_congr_left
  rintro ⟨p,w⟩ _
  cases h : p.uses j <;> simp [cost,hit,h]

theorem eval_color (e : Fin G.nE) (F : Stock G) (b : Bool) :
    eval F (cost e (.color b))=tagColorLoad F e (fun p => terminalBlue p.src) b := by
  unfold eval tagColorLoad total
  congr 1
  apply List.map_congr_left
  rintro ⟨p,w⟩ _
  cases h : p.uses e <;> by_cases hb : terminalBlue p.src=b <;> simp [cost,hit,h,hb]

theorem eval_reward (e : Fin G.nE) (F : Stock G) : eval F (cost e .reward) = -value F := by
  induction F with
  | nil => simp [eval,value]
  | cons z F ih =>
    change z.2 * -(score z.1 : ℝ) + eval F (cost e .reward) = -((score z.1 : ℝ)*z.2 + value F)
    rw [ih]
    ring

theorem packet_edge (e : Fin G.nE) (R : List (Route G)) (j : Fin G.nE) :
    (R.map (cost e (.edge j))).sum=(bill R j : ℝ) := by
  rw [←CornerColorLedger.total_hit]
  change (R.map fun q => (hit q j : ℝ)).sum = ((R.map (hit · j)).sum : ℝ)
  induction R with
  | nil => simp
  | cons q R ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]

theorem packet_reward (e : Fin G.nE) (R : List (Route G)) :
    (R.map (cost e .reward)).sum = -((R.map score).sum : ℝ) := by
  induction R with
  | nil => simp
  | cons q R ih => simp [cost,ih,neg_add,add_comm]

theorem packet_color (e : Fin G.nE) (R : List (Route G)) (b a : Bool)
    (uniform : ∀ q∈R, terminalBlue q.src=b) :
    (R.map (cost e (.color a))).sum = if b=a then (bill R e : ℝ) else 0 := by
  by_cases h : b=a
  · subst a
    rw [if_pos rfl,←packet_edge e R e]
    congr 1
    apply List.map_congr_left
    intro q hq
    simp [cost,uniform q hq]
  · rw [if_neg h]
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    simp [cost,uniform q hq,h]

end Multiflow.DoubleClique.Island.MixedTagLedger
