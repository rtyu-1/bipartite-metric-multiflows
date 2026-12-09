import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalRoutes
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenLocalReports

/-! Compact roots retain the terminal loads and both total degree masses.
An omitted tight root can only have zero mass, in which case any retained
root on its side is tight. -/
namespace Multiflow.DoubleClique.Island.ActiveTerminals.View
open Frozen.LocalReports
open private flags from Multiflow.Optimization.FlowRecovery.DoubleCliqueSaturation
variable {n m : ℕ} {G : Network n m} (T : View G)

theorem rootDegree (c : Fin G.nE→ℕ) (t : Terminal T.red T.blue) :
    degree T.graph c (T.graph.terminal t)=degree G c (G.terminal (T.tag t)) := (T.degree_eq c _).trans (congrArg (degree G c) (T.commute t))

theorem unrepresented_zero (c : Fin G.nE→ℕ) (t : Terminal n m) (gone : ∀s,t≠T.tag s) :
    degree G c (G.terminal t)=0 := by
  unfold degree
  apply Finset.sum_eq_zero
  intro e _
  have ne (u : Fin T.size) : T.vertex u≠G.terminal t := by
    intro eq
    obtain ⟨s,h⟩ := T.represented t u eq.symm
    exact gone s h
  rw [←T.edges]
  simp [ne]

theorem redMass_eq (c : Fin G.nE→ℕ) (i : Fin T.red) : redMass T.graph c i=redMass G c (T.redTag i) :=
  T.rootDegree c (.inl i)

theorem blueMass_eq (c : Fin G.nE→ℕ) (i : Fin T.blue) : blueMass T.graph c i=blueMass G c (T.blueTag i) :=
  T.rootDegree c (.inr i)

private theorem red_zero (c : Fin G.nE→ℕ) (t : Fin n) (gone : ∀s,t≠T.redTag s) : redMass G c t=0 := by
  apply T.unrepresented_zero c (.inl t)
  intro s eq
  cases s with
  | inl i => exact gone i (Sum.inl.inj eq)
  | inr i => contradiction

private theorem blue_zero (c : Fin G.nE→ℕ) (t : Fin m) (gone : ∀s,t≠T.blueTag s) : blueMass G c t=0 := by
  apply T.unrepresented_zero c (.inr t)
  intro s eq
  cases s with
  | inl i => contradiction
  | inr i => exact gone i (Sum.inr.inj eq)

private theorem sum_image {l t : ℕ} (h : Fin l ↪ Fin t) (w : Fin t→ℕ) (d : Fin l→ℕ)
    (eq : ∀i,d i=w (h i)) (zero : ∀i,(∀s,i≠h s) → w i=0) : ∑i,d i=∑i,w i := by
  classical
  calc
    ∑ i,d i = ∑i,w (h i) := Finset.sum_congr rfl (fun i _ => eq i)
    _ = ∑i∈Finset.univ.map h,w i := (Finset.sum_map _ _ _).symm
    _ = ∑i,w i := Finset.sum_subset (Finset.subset_univ _) (fun i _ miss => zero i (by
      intro s eq;exact miss (Finset.mem_map.mpr ⟨s,Finset.mem_univ _,eq.symm⟩)))

theorem sum_red (c : Fin G.nE→ℕ) : ∑i,redMass T.graph c i=∑i,redMass G c i :=
  sum_image T.redTag _ _ (T.redMass_eq c) (T.red_zero c)

theorem sum_blue (c : Fin G.nE→ℕ) : ∑i,blueMass T.graph c i=∑i,blueMass G c i :=
  sum_image T.blueTag _ _ (T.blueMass_eq c) (T.blue_zero c)

private theorem keep_tight {l t : ℕ} (hl : 0<l) (h : Fin l ↪ Fin t) (w : Fin t→ℕ) (d : Fin l→ℕ)
    (eq : ∀i,d i=w (h i)) (zero : ∀i,(∀s,i≠h s) → w i=0) {i} (half : Tight w i) : ∃s,Tight d s := by
  have masses := sum_image h w d eq zero
  by_cases hit : ∃s,i=h s
  · obtain ⟨s,rfl⟩ := hit
    exact ⟨s,(congrArg (2*·) (eq s)).trans (half.trans masses.symm)⟩
  · have empty := zero i (by simpa using hit)
    have total : ∑s,d s=0 := masses.trans (by simpa [empty] using half.symm)
    let s : Fin l := ⟨0,hl⟩
    have bound := Finset.single_le_sum (s:=Finset.univ) (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    exact ⟨s,by unfold Tight; omega⟩

theorem hasOwner (c : Fin G.nE→ℕ) (hr : 0<T.red) (hb : 0<T.blue) (old : HasOwner G c) : HasOwner T.graph c := by
  rcases old with ⟨i,h⟩|⟨i,h⟩
  · exact .inl (keep_tight hr T.redTag _ _ (T.redMass_eq c) (T.red_zero c) h)
  · exact .inr (keep_tight hb T.blueTag _ _ (T.blueMass_eq c) (T.blue_zero c) h)

theorem rootLoad (F : Stock T.graph) (t : Terminal T.red T.blue) :
    terminalLoad (T.stock F) (T.tag t)=terminalLoad F t := by
  simp [terminalLoad,stock,List.map_map,Function.comp_def,flags,(T.ends _).1,(T.ends _).2]

theorem saturated (c : Fin G.nE→ℕ) (old : Saturates G c) : Saturates T.graph c := by
  obtain ⟨F,feas,full⟩ := old
  obtain ⟨J,rfl⟩ := T.stock_surj F
  refine ⟨J,(T.feasible c J).mp feas,fun t => (T.rootLoad J t).symm.trans ((full.1 _).trans
    (congrArg Nat.cast (T.rootDegree c t)).symm),?_⟩
  intro z mem pos
  have far := full.2 (T.route z.1,z.2) (List.mem_map.mpr ⟨z,mem,rfl⟩) pos
  simpa only [(T.ends _).1,(T.ends _).2,T.distance] using far

end Multiflow.DoubleClique.Island.ActiveTerminals.View
