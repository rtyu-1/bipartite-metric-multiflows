import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalMass
import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend

/-! Lift the compact checker output itself. The old graph uses the very same
denominator and physical edge price vector; no new dual is computed. -/
namespace Multiflow.DoubleClique.Island.ActiveTerminals.View
open Frozen Frozen.LocalReports GeneratorAssembly RawPaths
open private restore from Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalRoutes
open private parsed_positive from Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend
variable {n m : ℕ} {G : Network n m} (T : View G)

theorem admissible (l : Fin G.nE→ℝ) (small : Admissible T.graph l) : Admissible G l := by
  refine ⟨small.1,?_⟩
  intro p
  obtain ⟨q,rfl⟩ := T.covers_route p
  simpa only [(T.ends _).1,(T.ends _).2,T.distance,pathLength,T.uses] using small.2 q

theorem units_load (ps : Counts T.graph) (e : Fin G.nE) : loadUnits (T.counts ps) e=loadUnits ps e := by
  simp [loadUnits,counts,List.map_map,Function.comp_def,T.uses]

theorem units_reward (ps : Counts T.graph) : rewardUnits (T.counts ps)=rewardUnits ps := by
  simp [rewardUnits,counts,List.map_map,Function.comp_def,(T.ends _).1,(T.ends _).2,T.distance]

private def oldVertex (u : ℕ) : ℕ := if h : u<T.size then (T.vertex ⟨u,h⟩).val else u

def raw (r : Record) : Record := {r with src:=T.oldVertex r.src,dst:=T.oldVertex r.dst}

private theorem old_root (t : Terminal T.red T.blue) : T.oldVertex (T.graph.terminal t).val=(G.terminal (T.tag t)).val := by
  change (if h : (T.terminal t).val<T.size then _ else _) = _
  rw [dif_pos (T.terminal t).isLt]
  exact congrArg Fin.val (T.commute t)

theorem raw_render (a : Route T.graph × ℕ) : T.raw (render a)=render (T.route a.1,a.2) := by
  apply Record.ext
  · exact T.old_root a.1.src
  · exact T.old_root a.1.dst
  · rfl
  · simp [raw,render,route,restore,Padding.route,Padding.step,List.map_map,Function.comp_def]

/-- Translate only the two vertex IDs in each submitted row. The edge list,
capacity units, denominator and dual lengths are physically shared. -/
def checked (c : Fin G.nE→ℕ) (small : Checked T.graph c) : Checked G c := by
  let r := small.val
  let roots := r.counts
  let rs := T.counts roots
  let rows := r.rows.map T.raw
  let out : Report G := ⟨rows,r.denominator,r.prices⟩
  refine ⟨out,?_⟩
  have parsed := (Report.accepted (G:=T.graph) c r small.property).1
  have format : rows=rs.map render := by
    rw [show rows=r.rows.map T.raw from rfl,←parse_render _ parsed]
    simp [rs,roots,counts,List.map_map,Function.comp_def,T.raw_render]
  have oldParsed : parse G rows=some rs := by
    rw [format]
    apply parse_of_render
    intro z mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact parsed_positive parsed y hy
  have check := small.property
  change OutputCheck.check T.graph c 1 r.rows r.denominator r.prices=true at check
  simp only [OutputCheck.check,parsed,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨cap,den⟩,pay⟩,valid⟩ := check
  have oldCap : checkCapacity c 1 rs=true := by
    change checkCapacity (G:=T.graph) c 1 roots=true at cap
    simp only [checkCapacity,decide_eq_true_eq] at cap ⊢
    exact ⟨cap.1,fun e => (T.units_load roots e).trans_le (cap.2 e)⟩
  have oldPay : rewardUnits rs*r.denominator=OutputCheck.numerator G c r.prices*1 :=
    (congrArg (·*r.denominator) (T.units_reward roots)).trans pay
  have lengths := OutputCheck.checkLengths_complete (G:=G) r.denominator den r.prices
    (T.admissible _ (OutputCheck.checkLengths_sound (G:=T.graph) _ den _ valid))
  simpa only [out,Report.check,OutputCheck.check,oldParsed,oldCap,decide_eq_true den,
    oldPay,decide_true,Bool.true_and] using lengths

end Multiflow.DoubleClique.Island.ActiveTerminals.View
