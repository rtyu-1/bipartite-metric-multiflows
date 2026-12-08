import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartComplete
import Multiflow.Complexity.Recursion.DoubleCliqueEraseRouteWork

/-! Count the physical edge leaves of each uncontracted road. Unwinding
the binary trail shares the resulting segment and records the copied
left prefix at every join. Cycle erasure uses the measured suffix search. -/
namespace Multiflow.DoubleClique.Island.RoadEmit
open AlgorithmArithmeticCG
open TwoSide.SmallPartDriver GeneratorAssembly
open private terminalAt from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
open private init_atMost from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartResources
variable {r : ℕ} {G : Network 2 r}

def leaves {u v} : Trail G u v→ℕ
  | .edge _ _ => 1
  | .join a b _ => leaves a+leaves b

theorem positive {u v} (t : Trail G u v) : 0<leaves t := by
  induction t with
  | edge => exact Nat.zero_lt_one
  | join a b _ ha hb => change 0<leaves a+leaves b;omega

private theorem leaf_sum {u v} (t : Trail G u v) : (∑e,t.occurs e)=leaves t := by
  induction t with
  | edge j _ => simp [Trail.occurs,leaves]
  | join _ _ _ a b => simp only [Trail.occurs,Finset.sum_add_distrib,a,b,leaves]

def volume : List (Road G)→ℕ
  | [] => 0
  | p::ps => leaves p.path+volume ps

theorem vol_spec (rs : List (Road G)) : (∑ e,spent e rs)=volume rs := by
  induction rs with
  | nil => simp [spent,volume]
  | cons p ps ih =>
    have h (e : Fin G.nE) : spent e (p::ps)=p.path.occurs e+spent e ps := rfl
    simp only [h,Finset.sum_add_distrib,leaf_sum,ih,volume]

theorem volume_initial (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1) : volume (initial G c)≤G.nE := by
  rw [←vol_spec]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => (init_atMost e c).trans (unit e))

theorem volume_option (rs : List (Road G)) (v : Fin G.nV) (o : Ordinary G v) {zs}
    (mem : zs∈options rs v o) : volume zs≤volume rs := by
  rw [←vol_spec,←vol_spec]
  exact Finset.sum_le_sum (fun e _ => option_spent e rs v o mem)

theorem length_le (rs : List (Road G)) : rs.length≤volume rs := by
  induction rs with
  | nil => rfl
  | cons p ps ih => have h := positive p.path;change ps.length+1≤leaves p.path+volume ps;omega

private structure Built (G : Network 2 r) (u v : Fin G.nV) where
  segment : Segment G u v
  size : ℕ
  ops : ℕ

private def build {u v} (t : Trail G u v) : Built G u v :=
  match t with
  | .edge e j => ⟨⟨[],e,⟨j,rfl⟩,by simp⟩,1,2⟩
  | .join a b o => let x := build a
                   let y := build b
                   ⟨x.segment.join y.segment o,x.size+y.size,x.ops+y.ops+3*x.size+4⟩

private theorem built {u v} (t : Trail G u v) : (build t).segment=t.segment ∧
    (build t).size=leaves t ∧ (build t).segment.middle.length+1=leaves t ∧ (build t).ops≤8*(leaves t)^2 := by
  induction t with
  | edge => exact ⟨rfl,rfl,rfl,by change 2≤8*1^2;decide⟩
  | join a b o ha hb =>
    have pa := positive a
    have pb := positive b
    rcases ha with ⟨ha,sa,la,oa⟩
    rcases hb with ⟨hb,sb,lb,ob⟩
    simp only [build,Trail.segment,leaves]
    refine ⟨by rw [ha,hb],by rw [sa,sb],?_,?_⟩
    · simp only [Segment.join,List.length_append,List.length_cons];omega
    · rw [sa];nlinarith [Nat.mul_le_mul_left (leaves a) (show 1≤leaves b from pb)]

private def emit (p : Road G) : AlgorithmArithmeticCG.Work (Option (Route G × ℕ)) := by
  let fee := 8*(r+3)
  match terminalAt G p.left.val,terminalAt G p.right.val with
  | some x,some y =>
    if ne : x.val≠y.val then
      let z := build p.path
      let s := z.segment
      have h₁ : G.terminal x.val=p.left := Fin.ext x.property
      have h₂ : G.terminal y.val=p.right := Fin.ext y.property
      let steps := s.middle++[(s.last,p.right)]
      let out := Sewing.eraseRouteWithWork (G:=G) ne steps
        (by rw [h₁,h₂];exact s.walks) (by
          intro v hv
          simp only [steps,List.map_append,List.map_cons,List.map_nil,List.dropLast_concat] at hv
          obtain ⟨a,mem,eq⟩ := List.mem_map.mp hv
          exact eq ▸ s.ordinary a mem)
      exact ⟨some (out.value,1),fee+z.ops+2*z.size+out.ops⟩
    else exact ⟨none,fee⟩
  | _,_ => exact ⟨none,fee⟩

private theorem emit_spec (p : Road G) : (emit p).value=route p ∧ (emit p).ops≤
    8*(r+3)+8*(leaves p.path)^2+leaves p.path*(G.nV+3) := by
  have zz := built p.path
  cases ha : terminalAt G p.left.val with
  | none => simp [emit,route,ha];omega
  | some a =>
    cases hb : terminalAt G p.right.val with
    | none => simp [emit,route,ha,hb];omega
    | some b =>
      by_cases ne : a.val≠b.val
      · simp only [emit,ha,hb,dif_pos ne,route,bind,Option.bind,pure]
        have walk (s : Segment G p.left p.right) :
            G.WalksTo (G.terminal a.val) (s.middle++[(s.last,p.right)]) (G.terminal b.val) := by
          rw [show G.terminal a.val=p.left from Fin.ext a.property,show G.terminal b.val=p.right from Fin.ext b.property]
          exact s.walks
        have proper (s : Segment G p.left p.right) : ∀v∈((s.middle++[(s.last,p.right)]).map Prod.snd).dropLast,
            ∀t,v≠G.terminal t := by
          intro v hv
          simp only [List.map_append,List.map_cons,List.map_nil,List.dropLast_concat] at hv
          obtain ⟨w,mem,eq⟩ := List.mem_map.mp hv
          exact eq ▸ s.ordinary w mem
        let s := (build p.path).segment
        have rr := Sewing.eraseRouteWithWork_spec ne _ (walk s) (proper s)
        refine ⟨?_,?_⟩
        · rw [rr.1];exact congrArg (fun seg => some ((Sewing.eraseRoute ne _ (walk seg) (proper seg)).val,1)) zz.1
        · have len : (s.middle++[(s.last,p.right)]).length=leaves p.path := by simpa [s] using zz.2.2.1
          rw [len] at rr
          rw [zz.2.1]
          nlinarith [zz.2.2.2,rr.2]
      · simp only [emit,route,ha,hb,bind,Option.bind,dif_neg ne];exact ⟨True.intro,by omega⟩

def scan : List (Road G)→AlgorithmArithmeticCG.Work (Option (Counts G))
  | [] => ⟨some [],0⟩
  | p::ps =>
    let a := emit p
    match a.value with
    | none => ⟨none,a.ops+1⟩
    | some h => let b := scan ps;⟨b.value.map (h::·),a.ops+b.ops+2⟩

theorem scan_value (ps : List (Road G)) : (scan ps).value=ps.mapM route := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [scan,List.mapM_cons]
    cases h : (emit p).value <;> simp [←(emit_spec p).1,h,ih,Option.map,bind,Option.bind,pure]
    cases ps.mapM route <;> rfl

theorem scan_work (ps : List (Road G)) :
    (scan ps).ops≤(volume ps)*(8*(r+3)+8*(volume ps)+G.nV+5) := by
  induction ps with
  | nil => simp [scan,volume]
  | cons p ps ih =>
    have positive := positive p.path
    have a := (emit_spec p).2
    rw [scan,volume]
    cases h : (emit p).value <;> dsimp only
    all_goals nlinarith [Nat.mul_le_mul_right (8*(r+3)) (show 1≤leaves p.path from positive)]

end Multiflow.DoubleClique.Island.RoadEmit
