import Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend

/-! Moving a self-loop to a different vertex cannot change a proper simple
path or its edge IDs. This preserves the serialized primal/dual checker
even when either loop has length or capacity zero. -/
namespace Multiflow.DoubleClique.LoopRelabel
open GeneratorAssembly RawPaths OutputCheck
open private parsed_positive from Multiflow.Algorithm.Recursion.DoubleCliqueOriginalBackend
variable {n m V E : Nat} {ends ends' : Fin E → Fin V × Fin V}
  {roots : Terminal n m → Fin V} {injective : Function.Injective roots}

abbrev graph (ends : Fin E → Fin V × Fin V) (roots : Terminal n m → Fin V) (injective : Function.Injective roots) :
    Network n m := ⟨V,E,ends,roots,injective⟩

def Equivalent (a b : Fin E → Fin V × Fin V) := ∀ e, a e=b e ∨ ((a e).1=(a e).2 ∧ (b e).1=(b e).2)

theorem Equivalent.symm (eq : Equivalent ends ends') : Equivalent ends' ends := by
  intro e
  rcases eq e with h|h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

private theorem walk (eq : Equivalent ends ends') (xs : List (Fin E × Fin V)) {u v}
    (old : (graph ends roots injective).WalksTo u xs v) (simple : (u::xs.map Prod.snd).Nodup) :
    (graph ends' roots injective).WalksTo u xs v := by
  induction xs generalizing u with
  | nil => exact old
  | cons x xs ih =>
    have tail := (List.nodup_cons.mp simple).2
    refine ⟨?_,ih old.2 tail⟩
    rcases eq x.1 with good|loop
    · change ends' x.1 = (u,x.2) ∨ ends' x.1 = (x.2,u)
      rw [←good]
      exact old.1
    · have diff : u ≠ x.2 := fun h => (List.nodup_cons.mp simple).1 (h ▸ List.mem_cons_self)
      rcases old.1 with h|h
      · change ends x.1=(u,x.2) at h
        exact (diff (by simpa [h] using loop.1)).elim
      · change ends x.1=(x.2,u) at h
        exact (diff (by simpa [h] using loop.1.symm)).elim

def route (eq : Equivalent ends ends') (p : Route (graph ends roots injective)) :
    Route (graph ends' roots injective) :=
  ⟨p.src,p.dst,p.distinct,p.steps,walk eq p.steps p.walksTo p.simple,p.simple,p.interior⟩

theorem feasible_value (eq : Equivalent ends ends') (c : Fin E → Nat)
    (F : Stock (graph ends roots injective)) (feas : Feasible _ c F) :
    ∃ H : Stock (graph ends' roots injective), Feasible _ c H ∧ value H=value F := by
  let H := F.map fun z => (route eq z.1,z.2)
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact feas.1 z hz
  · intro e
    have eqLoad : load H e=load F e := by simp only [load,H,List.map_map]; rfl
    exact eqLoad ▸ feas.2 e
  · simp only [H,value,List.map_map];rfl

set_option maxHeartbeats 800000 in
theorem check (eq : Equivalent ends ends') (c : Fin E → Nat) (k : Nat)
    (rs : List RawPaths.Record) (den : Nat) (lengths : Fin E → Nat)
    (h : OutputCheck.check (graph ends roots injective) c k rs den lengths=true) :
    OutputCheck.check (graph ends' roots injective) c k rs den lengths=true := by
  let G := graph ends roots injective
  let H := graph ends' roots injective
  change OutputCheck.check G _ _ _ _ _ = _ at h
  cases read : RawPaths.parse G rs with
  | none => simp [OutputCheck.check,read] at h
  | some ps =>
    change OutputCheck.check G _ _ _ _ _ = _ at h
    simp only [OutputCheck.check,read,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨cap,pos⟩,tight⟩,dual⟩ := h
    let qs : Counts H := ps.map fun z => (route eq z.1,z.2)
    have display : qs.map RawPaths.render = rs := by
      exact (List.map_map ..).trans (RawPaths.parse_render _ read)
    have positive : ∀ z ∈ qs, 0<z.2 := by
      intro z mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      exact parsed_positive read r hr
    have valid := RawPaths.parse_of_render qs positive
    rw [display] at valid
    have loads (i : Fin E) : loadUnits qs i=loadUnits ps i := by simp only [loadUnits,qs,List.map_map]; rfl
    have reward : rewardUnits qs=rewardUnits ps := by simp only [rewardUnits,qs,List.map_map]; rfl
    have feasible : checkCapacity c k qs=true := by
      obtain ⟨pk,cc⟩ := of_decide_eq_true cap
      exact decide_eq_true ⟨pk,fun e => (loads e).symm ▸ cc e⟩
    have adm := checkLengths_sound G den pos lengths dual
    have back : Admissible H (fun e => (lengths e : ℝ)/den) :=
      ⟨adm.1,fun r => adm.2 (route eq.symm r)⟩
    change OutputCheck.check H _ _ _ _ _ = _
    simp only [OutputCheck.check,valid,Bool.and_eq_true_iff,decide_eq_true_eq]
    refine ⟨⟨⟨feasible,pos⟩,?_⟩,checkLengths_complete (G:=H) den pos lengths back⟩
    rw [reward]
    exact tight

end Multiflow.DoubleClique.LoopRelabel
