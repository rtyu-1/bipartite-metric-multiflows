import Multiflow.Results.Counterexamples.VanetikTerminalNetwork
import Multiflow.Results.Counterexamples.VanetikCounterexample
import Mathlib.Algebra.BigOperators.Fin

/-! A simple route has no internal terminal. Consequently each new
terminal-to-terminal edge can only carry its own one-edge route. -/
namespace Multiflow.DoubleClique.Vanetik

variable {n m k : ℕ} (G : Network n m) (ends : Fin k → Terminal n m × Terminal n m)

private abbrev bigger := withTerminalEdges G ends

private def oldStep (x : Fin G.nE × Fin G.nV) : Fin (G.nE+k) × Fin G.nV :=
  (x.1.castAdd k,x.2)

private theorem oldWalk (u v : Fin G.nV) (xs : List (Fin G.nE × Fin G.nV)) :
    (bigger G ends).WalksTo u (xs.map (oldStep (k:=k) G)) v ↔ G.WalksTo u xs v := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨e,w⟩
    simp only [List.map_cons,oldStep,Network.WalksTo,Network.Joins,bigger,withTerminalEdges_old]
    exact and_congr_right fun _ => ih w

def oldRoute (p : Route G) : Route (withTerminalEdges G ends) where
  src := p.src
  dst := p.dst
  distinct := p.distinct
  steps := p.steps.map (oldStep (k:=k) G)
  walksTo := (oldWalk G ends _ _ _).2 p.walksTo
  simple := by simpa [List.map_map,oldStep,Function.comp_def,withTerminalEdges] using p.simple
  interior := by simpa [List.map_map,oldStep,Function.comp_def,withTerminalEdges] using p.interior

private theorem old_ne_new (e : Fin G.nE) (i : Fin k) : e.castAdd k ≠ i.natAdd G.nE := by
  intro h
  have := congrArg Fin.val h
  change e.val=G.nE+i.val at this
  omega

private theorem oldUsesOld (p : Route G) (e : Fin G.nE) :
    (oldRoute G ends p).uses (e.castAdd k) = p.uses e := by
  apply Bool.eq_iff_iff.mpr
  have inj : Function.Injective (Fin.castAdd k : Fin G.nE → Fin (G.nE+k)) := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (G.nE+k) → ℕ) h)
  simp [Route.uses,oldRoute,oldStep,List.map_map,Function.comp_def,List.mem_map,inj.eq_iff]

private theorem oldUsesNew (p : Route G) (i : Fin k) :
    (oldRoute G ends p).uses (i.natAdd G.nE) = false := by
  simp [Route.uses,oldRoute,oldStep,List.map_map,Function.comp_def,List.mem_map,old_ne_new G]

private theorem new_single (i : Fin k) (u v : Fin G.nV) (xs : List (Fin (G.nE+k) × Fin G.nV))
    (w : (bigger G ends).WalksTo u xs v)
    (interior : ∀ z ∈ (xs.map Prod.snd).dropLast, ∀ t, z ≠ G.terminal t)
    (use : i.natAdd G.nE ∈ xs.map Prod.fst) :
    xs = [(i.natAdd G.nE,v)] ∧
      ((u,v)=(G.terminal (ends i).1,G.terminal (ends i).2) ∨
      (u,v)=(G.terminal (ends i).2,G.terminal (ends i).1)) := by
  induction xs generalizing u with
  | nil => simp at use
  | cons a xs ih =>
    rcases a with ⟨e,z⟩
    rcases w with ⟨edge,walk⟩
    rcases List.mem_cons.mp use with h|h
    · change i.natAdd G.nE=e at h
      subst e
      change _ = (u,z) ∨ _ = (z,u) at edge
      rw [withTerminalEdges_new] at edge
      cases xs with
      | nil =>
        change z=v at walk
        subst z
        refine ⟨rfl,?_⟩
        rcases edge with eq|eq
        · exact Or.inl eq.symm
        · exact Or.inr (congrArg Prod.swap eq).symm
      | cons b bs =>
        have inn := interior z (by simp) 
        rcases edge with eq|eq
        · exact False.elim (inn _ (congrArg Prod.snd eq).symm)
        · exact False.elim (inn _ (congrArg Prod.fst eq).symm)
    · have tailInner : ∀ y ∈ (xs.map Prod.snd).dropLast, ∀ t, y ≠ G.terminal t := by
        intro y hy
        apply interior y
        cases xs with
        | nil => simp at hy
        | cons b bs => simpa using Or.inr hy
      obtain ⟨eq,tip⟩ := ih z walk tailInner h
      subst xs
      have inn := interior z (by simp)
      rcases tip with tip|tip <;> exact False.elim (inn _ (congrArg Prod.fst tip))

private theorem old_steps (xs : List (Fin (G.nE+k) × Fin G.nV))
    (none : ∀ i : Fin k, i.natAdd G.nE ∉ xs.map Prod.fst) :
    ∃ ys : List (Fin G.nE × Fin G.nV), xs = ys.map (oldStep (k:=k) G) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨e,z⟩ := a
    obtain ⟨ys,rfl⟩ := ih (fun i h => none i (List.mem_cons_of_mem _ h))
    have old : ∃ j : Fin G.nE, j.castAdd k=e := by
      apply Fin.addCases (motive := fun a => a=e → ∃ j : Fin G.nE,j.castAdd k=e)
        (fun i eq => ⟨i,eq⟩) (fun i eq => False.elim (none i (List.mem_cons.mpr (Or.inl eq)))) e rfl
    obtain ⟨j,rfl⟩ := old
    exact ⟨(j,z)::ys,rfl⟩

/-- Every route is lifted from the old graph or consists of a particular new
edge, in one of its two orientations. -/
theorem route_cases (r : Route (withTerminalEdges G ends)) :
    (∃ p : Route G, r=oldRoute G ends p) ∨
    ∃ i : Fin k, r.steps=[(i.natAdd G.nE,G.terminal r.dst)] ∧
      ((r.src,r.dst)=ends i ∨ (r.src,r.dst)=(ends i).swap) := by
  by_cases h : ∃ i : Fin k, i.natAdd G.nE ∈ r.steps.map Prod.fst
  · obtain ⟨i,hi⟩ := h
    obtain ⟨steps,tip⟩ := new_single G ends i _ _ _ r.walksTo r.interior hi
    refine Or.inr ⟨i,steps,?_⟩
    rcases tip with tip|tip
    · exact Or.inl (Prod.ext (G.terminal_injective (congrArg Prod.fst tip))
        (G.terminal_injective (congrArg Prod.snd tip)))
    · exact Or.inr (Prod.ext (G.terminal_injective (congrArg Prod.fst tip))
        (G.terminal_injective (congrArg Prod.snd tip)))
  · obtain ⟨s,t,d,xs,w,ss,inn⟩ := r
    obtain ⟨ys,eq⟩ := old_steps G xs (fun i hi => h ⟨i,hi⟩)
    subst xs
    have verts : (ys.map (oldStep (k:=k) G)).map Prod.snd = ys.map Prod.snd := by
      simp [List.map_map,Function.comp_def,oldStep]
    erw [verts] at ss
    erw [verts] at inn
    exact Or.inl ⟨⟨s,t,d,ys,(oldWalk G ends _ _ _).1 w,ss,inn⟩,rfl⟩

variable (cross : ∀ i, dist (ends i).1 (ends i).2=1)

include cross in
private theorem cross_distinct (i : Fin k) : (ends i).1 ≠ (ends i).2 := by
  intro eq
  have z : ∀ t : Terminal n m, dist t t=0 := by intro t; cases t <;> simp [dist]
  have h := cross i
  rw [eq,z] at h
  contradiction

def directRoute (i : Fin k) : Route (withTerminalEdges G ends) where
  src := (ends i).1
  dst := (ends i).2
  distinct := cross_distinct ends cross i
  steps := [(i.natAdd G.nE,G.terminal (ends i).2)]
  walksTo := ⟨Or.inl (withTerminalEdges_new G ends i),rfl⟩
  simple := by
    change [G.terminal (ends i).1,G.terminal (ends i).2].Nodup
    simp [G.terminal_injective.eq_iff,cross_distinct ends cross i]
  interior := by simp

noncomputable def augmented (F : Stock G) : Stock (withTerminalEdges G ends) :=
  F.map (fun x => (oldRoute G ends x.1,x.2)) ++
    List.ofFn (fun i => (directRoute G ends cross i,1))

private theorem new_ne_old (i : Fin k) (e : Fin G.nE) : i.natAdd G.nE ≠ e.castAdd k :=
  Ne.symm (old_ne_new G e i)

private theorem new_eq_new (i j : Fin k) : i.natAdd G.nE = j.natAdd G.nE ↔ i=j := by
  constructor
  · intro h
    have h' := congrArg (Fin.val : Fin (G.nE+k) → ℕ) h
    apply Fin.ext
    change G.nE+i.val=G.nE+j.val at h'
    omega
  · rintro rfl; rfl

private theorem directUses {r : Route (withTerminalEdges G ends)} {i : Fin k}
    (single : r.steps=[(i.natAdd G.nE,G.terminal r.dst)]) (e : Fin (G.nE+k)) :
    r.uses e = decide (i.natAdd G.nE=e) := by simp [Route.uses,single,eq_comm]

theorem augmented_value (F : Stock G) : value (augmented G ends cross F) = value F+k := by
  simp [augmented,value,List.map_append,List.sum_append,List.map_map,List.map_ofFn,
    Fin.sum_ofFn,Function.comp_def,oldRoute,directRoute,cross]

theorem augmented_amount (F : Stock G) (T : Finset (Terminal n m))
    (off : ∀ i, (ends i).1 ∉ T) :
    endpointAmount (augmented G ends cross F) T = endpointAmount F T := by
  simp [augmented,endpointAmount,List.map_append,List.sum_append,List.map_map,List.map_ofFn,
    Fin.sum_ofFn,Function.comp_def,oldRoute,directRoute,off]

theorem augmented_grid (F : Stock G) (grid : OnGrid 1 F) : OnGrid 1 (augmented G ends cross F) := by
  intro a ha
  rcases List.mem_append.mp ha with old|new
  · obtain ⟨x,h,rfl⟩ := List.mem_map.mp old
    exact grid x h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp new
    exact ⟨1,by norm_num⟩

private theorem augmented_feasible (c : Fin G.nE → ℕ) (F : Stock G) (fit : Feasible G c F) :
    Feasible (withTerminalEdges G ends) (withUnitCapacity G c k) (augmented G ends cross F) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with old|new
    · obtain ⟨x,h,rfl⟩ := List.mem_map.mp old
      exact fit.1 x h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp new
      exact zero_le_one
  · have direct (i : Fin k) (e : Fin (G.nE+k)) :
        (directRoute G ends cross i).uses e = decide (i.natAdd G.nE=e) := directUses G ends rfl e
    refine Fin.addCases (motive := fun e => load (augmented G ends cross F) e ≤ (withUnitCapacity G c k e : ℝ)) ?_ ?_
    · intro e
      simpa [augmented,load,List.map_append,List.sum_append,List.map_map,List.map_ofFn,
        Fin.sum_ofFn,Function.comp_def,oldUsesOld,direct,new_ne_old G] using fit.2 e
    · intro i
      simp [augmented,load,List.map_append,List.sum_append,List.map_map,List.map_ofFn,
        Fin.sum_ofFn,Function.comp_def,oldUsesNew,direct,new_eq_new]

private theorem load_add {H : Network n m} (p : Route H) (w : ℝ) (F : Stock H) (e : Fin H.nE) :
    load ((p,w)::F) e = (if p.uses e then w else 0)+load F e := rfl

private theorem value_add {H : Network n m} (p : Route H) (w : ℝ) (F : Stock H) :
    value ((p,w)::F)=(dist p.src p.dst : ℝ)*w+value F := rfl

include cross in
private theorem pull_stock (F : Stock (withTerminalEdges G ends)) (pos : ∀ a∈F,0≤a.2) :
    ∃ H : Stock G, (∀ a∈H,0≤a.2) ∧ (∀ e,load H e = load F (e.castAdd k)) ∧
      value F=value H+∑ i : Fin k, load F (i.natAdd G.nE) := by
  induction F with
  | nil => exact ⟨[],by simp,fun _ => rfl,by simp [value,load]⟩
  | cons a F ih =>
    obtain ⟨r,w⟩ := a
    obtain ⟨H,positive,loads,val⟩ := ih (fun a mem => pos a (.tail _ mem))
    rcases route_cases G ends r with ⟨p,rfl⟩ | ⟨i,single,tip⟩
    · refine ⟨(p,w)::H,?_,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact pos _ List.mem_cons_self
        · exact positive _ h
      · intro e
        simp only [load_add,oldUsesOld,loads]
      · simp only [value_add,load_add,oldUsesNew,Bool.false_eq_true,if_false,zero_add]
        change (dist p.src p.dst : ℝ)*w+value F = _ 
        rw [val,add_assoc]
    · have touched := directUses G ends single
      have reward : dist r.src r.dst=1 := by
        have symm (s t : Terminal n m) : dist s t=dist t s := by cases s <;> cases t <;> simp [dist,eq_comm]
        rcases tip with h|h
        · rw [show r.src=(ends i).1 from congrArg Prod.fst h,
            show r.dst=(ends i).2 from congrArg Prod.snd h]; exact cross i
        · rw [show r.src=(ends i).2 from congrArg Prod.fst h,
            show r.dst=(ends i).1 from congrArg Prod.snd h,symm]; exact cross i
      refine ⟨H,positive,?_,?_⟩
      · intro e
        simp [load_add,touched,new_ne_old G,loads]
      · simp only [value_add,reward,Nat.cast_one,one_mul,load_add,touched,
          decide_eq_true_eq,new_eq_new,Finset.sum_add_distrib,Finset.sum_ite_eq,
          Finset.mem_univ,if_true]
        rw [val]
        ring

/-- Unit direct routes simultaneously attain the independent upper bound of
one metric-reward unit per added edge. -/
theorem augmented_optimal (c : Fin G.nE → ℕ) (F : Stock G) (opt : Optimal G c F) :
    Optimal (withTerminalEdges G ends) (withUnitCapacity G c k) (augmented G ends cross F) := by
  refine ⟨augmented_feasible G ends cross c F opt.1,?_⟩
  intro H fit
  obtain ⟨P,positive,loads,val⟩ := pull_stock G ends cross H fit.1
  have bound := opt.2 P ⟨positive,fun e => (loads e).le.trans (by simpa using fit.2 (e.castAdd k))⟩
  have extra : ∑ i : Fin k, load H (i.natAdd G.nE) ≤ ∑ _ : Fin k, (1:ℝ) :=
    Finset.sum_le_sum fun i _ => by simpa using fit.2 (i.natAdd G.nE)
  rw [val,augmented_value]
  exact add_le_add bound (by simpa using extra)

end Multiflow.DoubleClique.Vanetik
