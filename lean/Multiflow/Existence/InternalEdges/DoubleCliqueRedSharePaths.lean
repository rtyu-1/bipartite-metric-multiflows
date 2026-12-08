import Multiflow.Existence.InternalEdges.DoubleCliqueRedShareRange
import Multiflow.Results.Unweighted.DoubleCliqueHiraiPaths

/-! The red share on a positively priced internal edge is unchanged by
splitting an arbitrary optimal simple path flow at intermediate terminals. -/
namespace Multiflow.DoubleClique.Island.RedShareInterval
open HiraiPaths CornerPackets
open private tagged_value include_value include_load smoothValue from Multiflow.Results.Unweighted.DoubleCliqueHiraiPaths
open private total from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock

variable {n m : ℕ} {G : Network n m}

noncomputable def pathColor (F : Paths G) (e : Fin G.nE) (b : Bool) : ℝ :=
  (F.map fun z => if z.1.uses e=true ∧ terminalBlue z.1.src=b then z.2 else 0).sum

private theorem dist_bounds (s t : Terminal n m) (ne : s≠t) : 1≤dist s t ∧ dist s t≤2 := by
  cases s <;> cases t <;> simp_all [dist]

private theorem cut_optimal (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (F : Paths G)
    (opt : SmoothOptimal c F) :
    Optimal G c (HiraiPaths.cutStock F) ∧ pathValue dist F = value (HiraiPaths.cutStock F) := by
  have dominates (A : Stock G) (fit : Feasible G c A) : value A ≤ pathValue dist F := by
    have valid : Valid c (includeStock A) := by
      refine ⟨?_,fun e => (include_load A e).le.trans (fit.2 e)⟩
      intro z hz
      obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hz
      exact fit.1 a mem
    have cmp := opt.2 _ valid
    rw [smoothValue hn hm,smoothValue hn hm,include_value] at cmp
    linarith
  have fit := cutStock_valid opt.1
  have win := cutStock_value F opt.1.1
  exact ⟨⟨fit,fun _ good => (dominates _ good).trans win⟩,win.antisymm (dominates _ fit)⟩

private theorem supported_piece_values (F : Paths G) (nn : ∀ z∈F,0≤z.2)
    (tight : pathValue dist F = value (HiraiPaths.cutStock F)) :
    ∀ z∈F, 0<z.2 → ((cut z.1).val.map score).sum=dist z.1.src z.1.dst := by
  induction F with
  | nil => simp
  | cons z F ih =>
    have nt : ∀ a∈F,0≤a.2 := fun a ha => nn a (List.mem_cons_of_mem _ ha)
    have tailBound := cutStock_value F nt
    have weight := nn z List.mem_cons_self
    have own : dist z.1.src z.1.dst ≤ ((cut z.1).val.map score).sum := (cut z.1).property.2
    have realOwn : (dist z.1.src z.1.dst : ℝ) ≤ (((cut z.1).val.map score).sum : ℝ) := by exact_mod_cast own
    have term := mul_le_mul_of_nonneg_right realOwn weight
    have append (A B : Stock G) : value (A++B)=value A+value B := by simp [value]
    change (dist z.1.src z.1.dst:ℝ)*z.2 + pathValue dist F =
      value (((cut z.1).val.map fun r => (r,z.2)) ++ HiraiPaths.cutStock F) at tight
    rw [append,tagged_value] at tight
    change _ = (((cut z.1).val.map score).sum:ℝ)*z.2 + value (HiraiPaths.cutStock F) at tight
    have tailEq : pathValue dist F=value (HiraiPaths.cutStock F) := by linarith
    intro a ha pos
    rcases List.mem_cons.mp ha with rfl | mem
    · have rowEq : ((((cut a.1).val.map score).sum : ℝ) - (dist a.1.src a.1.dst : ℝ))*a.2 = 0 := by
        linarith [sub_mul ((((cut a.1).val.map score).sum : ℝ)) (dist a.1.src a.1.dst : ℝ) a.2]
      have h := sub_eq_zero.mp ((mul_eq_zero.mp rowEq).resolve_right pos.ne')
      exact_mod_cast h
    · exact ih nt tailEq a mem pos

private theorem pieces_use (p : Path G) (e : Fin G.nE) :
    p.uses e = true ↔ ∃ r ∈ (cut p).val, r.uses e=true := by
  simp only [Path.uses,Route.uses,List.contains_iff_mem,List.mem_map]
  conv_lhs => rw [←(cut p).property.1]
  constructor
  · rintro ⟨z,hz,eq⟩
    obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp hz
    exact ⟨r,hr,z,mem,eq⟩
  · rintro ⟨r,hr,z,mem,eq⟩
    exact ⟨z,List.mem_flatMap.mpr ⟨r,hr,mem⟩,eq⟩

private theorem only_piece (rs : List (Route G)) {r : Route G} (mem : r∈rs)
    (hr : score r=2) (small : (rs.map score).sum≤2) : rs=[r] := by
  have bound (ls : List (Route G)) : ls.length ≤ (ls.map score).sum := by
    induction ls with
    | nil => simp
    | cons q qs ih =>
      have h := (dist_bounds _ _ q.distinct).1
      change 1≤score q at h
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  obtain ⟨l,t,rfl⟩ := List.append_of_mem mem
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,hr] at small
  have hl : l.length=0 := by have := bound l; omega
  have ht : t.length=0 := by have := bound t; omega
  simp [List.length_eq_zero_iff.mp hl,List.length_eq_zero_iff.mp ht]

private theorem source_of_steps (p : Path G) (r : Route G) (same : p.steps=r.steps) : r.src=p.src := by
  have hw := p.walksTo
  rw [same] at hw
  have rwk := r.walksTo
  cases eq : r.steps with
  | nil =>
    rw [eq] at rwk
    exact (r.distinct (G.terminal_injective rwk)).elim
  | cons z tail =>
    rw [eq] at hw rwk
    apply G.terminal_injective
    rcases rwk.1 with h|h <;> rcases hw.1 with k|k <;> have e := h.symm.trans k <;>
      simp only [Prod.mk.injEq] at e <;> rcases e with ⟨A,B⟩ <;>
      first | exact A | exact B | exact A.trans B | exact B.trans A

/-- Splitting at intermediate terminals preserves the raw source-color share
of every optimal simple-path flow on a positively priced internal edge. -/
theorem cut_paths_color (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (e : Fin G.nE) (f : Pinned G)
    (hf : f∈minimizers G c) (priced : 0<lengthOf (G:=G) f.val e)
    (core : CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    (F : Paths G) (opt : SmoothOptimal c F) (color : Bool) :
    Optimal G c (HiraiPaths.cutStock F) ∧
      tagColorLoad (HiraiPaths.cutStock F) e (fun p => terminalBlue p.src) color = pathColor F e color := by
  obtain ⟨best,cutEq⟩ := cut_optimal hn hm c F opt
  have tight := tight_at_minimizer c (pinned_minmax G hn hm) best hf
  have row (z : Path G × ℝ) (mem : z∈F) :
      tagColorLoad ((cut z.1).val.map fun r => (r,z.2)) e (fun p => terminalBlue p.src) color =
      if z.1.uses e=true ∧ terminalBlue z.1.src=color then z.2 else 0 := by
    by_cases pos : 0<z.2
    · by_cases used : z.1.uses e
      · obtain ⟨r,hr,through⟩ := (pieces_use z.1 e).mp used
        have belongs : (r,z.2)∈HiraiPaths.cutStock F :=
          List.mem_flatMap.mpr ⟨z,mem,List.mem_map.mpr ⟨r,hr,rfl⟩⟩
        have cross : dist r.src r.dst ≠ 1 := by
          intro h
          have same := cross_route_edge_equal f.val f.property best.1 tight belongs pos h through core.1 core.2
          simp [lengthOf,(siteDist_eq_zero _ _).2 same] at priced
        have reward : score r=2 := by
          have := dist_bounds _ _ r.distinct
          change dist r.src r.dst=2
          omega
        have sumEq := supported_piece_values F opt.1.1 cutEq z mem pos
        have only := only_piece (cut z.1).val hr reward (sumEq.le.trans (dist_bounds _ _ z.1.distinct).2)
        have steps : z.1.steps=r.steps := by
          have h := (cut z.1).property.1
          rw [only] at h
          simpa using h.symm
        have starts := source_of_steps z.1 r steps
        simp [only,tagColorLoad,total,starts,used,through]
      · have clear : ∀ q∈(cut z.1).val, q.uses e=false := by
          intro q hq
          exact Bool.eq_false_iff.mpr fun yes => used ((pieces_use z.1 e).mpr ⟨q,hq,yes⟩)
        have noColor : ¬(z.1.uses e=true ∧ terminalBlue z.1.src=color) := fun h => used h.1
        simp only [if_neg noColor,tagColorLoad,total,List.map_map]
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
        simp [Function.comp_def,clear q hq]
    · have zero : z.2=0 := (le_of_not_gt pos).antisymm (opt.1.1 z mem)
      simp [zero,tagColorLoad,total,List.map_map,Function.comp_def]
  have collect (S : Paths G) (inside : ∀ z∈S,z∈F) :
      tagColorLoad (HiraiPaths.cutStock S) e (fun p => terminalBlue p.src) color=pathColor S e color := by
    induction S with
    | nil => rfl
    | cons z S ih =>
      have add (A B : Stock G) : tagColorLoad (A++B) e (fun p => terminalBlue p.src) color =
          tagColorLoad A e (fun p => terminalBlue p.src) color + tagColorLoad B e (fun p => terminalBlue p.src) color := by
        simp [tagColorLoad,total]
      change tagColorLoad (((cut z.1).val.map fun r => (r,z.2)) ++ HiraiPaths.cutStock S) _ _ _ =
        (if _ then z.2 else 0) + pathColor S e color
      rw [add,row z (inside z List.mem_cons_self),ih (fun a ha => inside _ (List.mem_cons_of_mem _ ha))]
  exact ⟨best,collect F (fun _ h => h)⟩

/-- The interval of Lemma 6.2 also describes red flow counted directly
from the endpoints of arbitrary simple paths, even before splitting them. -/
theorem simple_path_range (hn : 2≤n) (hm : 2≤m) (c : Fin G.nE → ℕ) (eu : InnerEuler G c)
    (e : Fin G.nE) (unit : c e=1) (ord : IsOrdinaryEdge G e)
    (f : Pinned G) (hf : f∈minimizers G c) (priced : 0<lengthOf (G:=G) f.val e)
    (core : CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2)) :
    ∃ α β : ℝ, α≤β ∧ α∈({0,1/2,1}:Set ℝ) ∧ β∈({0,1/2,1}:Set ℝ) ∧
      {x | ∃ F : Paths G, SmoothOptimal c F ∧ pathColor F e false=x} = Set.Icc α β := by
  have pn : 0<n := by omega
  have pm : 0<m := by omega
  obtain ⟨a,b,ab,ha,hb,range⟩ := original_range hn hm c eu e unit ord f hf priced core
  refine ⟨a,b,ab,ha,hb,?_⟩
  rw [←range]
  ext x
  constructor
  · rintro ⟨F,opt,rfl⟩
    exact ⟨HiraiPaths.cutStock F,cut_paths_color pn pm c e f hf priced core F opt false⟩
  · rintro ⟨F,opt,rfl⟩
    refine ⟨includeStock F,smoothOptimal_of_optimal pn pm opt,?_⟩
    unfold pathColor includeStock tagColorLoad total
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨p,w⟩ _
    change (if p.uses e = true ∧ terminalBlue p.src=false then w else 0)=
      (if p.uses e = true ∧ terminalBlue p.src=false then 1 else 0)*w
    split <;> simp

/-- The failure of both legal pure cuts forces half of each color also
for every optimal list of simple paths before splitting at terminals. -/
theorem simple_paths_half_of_no_pure_cut (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (eu : InnerEuler G c) (e : Fin G.nE) (unit : c e=1) (f : Pinned G)
    (hf : f∈minimizers G c) (priced : 0<lengthOf (G:=G) f.val e)
    (core : CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    (red : Bool → Fin n) (blue : Bool → Fin m)
    (bank : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (fail : ∀ r, ¬UnitEdgeDecision.Pass c e red blue f r) (F : Paths G) (opt : SmoothOptimal c F) :
    pathColor F e false=1/2 ∧ pathColor F e true=1/2 := by
  obtain ⟨best,r⟩ := cut_paths_color hn hm c e f hf priced core F opt false
  obtain ⟨_,b⟩ := cut_paths_color hn hm c e f hf priced core F opt true
  simpa only [r,b] using half_of_no_pure_cut hn hm c eu e unit f hf priced red blue bank fail _ best

end Multiflow.DoubleClique.Island.RedShareInterval
