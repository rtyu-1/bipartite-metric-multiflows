import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartDegrees

/-! Total correctness of the executable integral K₂,r solver on normalized
unit inputs. The live arrays contain original tagged walks. Every stored
ordinary vertex is processed exactly once, and no optimal routing is an input. -/
namespace Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver
open EdgePriceQuery GeneratorAssembly
open private terminalAt terminalAt_root from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
open private mapIndex from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartArray

variable {r : Nat} {G : Network 2 r}

private theorem initial_charge (c : Fin G.nE → Nat) (unit : ∀ e, c e ≤ 1) (f : Pinned G) :
    ((initial G c).map (charge f)).sum = bill c f := by
  let emit (e : Fin G.nE) : Option (Road G) :=
    if c e=0 ∨ (G.edge e).1=(G.edge e).2 then none else some ⟨_,_,.edge e (.inl rfl)⟩
  let cost (e : Fin G.nE) := c e * edgeLength f e
  have sum (es : List (Fin G.nE)) : ((es.filterMap emit).map (charge f)).sum = (es.map cost).sum := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      by_cases z : c e=0
      · have none : emit e = none := by simp [emit,z]
        simp only [List.filterMap_cons,none,List.map_cons,List.sum_cons,ih]
        simp [cost,z]
      have one : c e=1 := by have := unit e; omega
      by_cases loop : (G.edge e).1=(G.edge e).2
      · have none : emit e=none := by simp [emit,loop]
        simp only [List.filterMap_cons,none,List.map_cons,List.sum_cons,ih]
        simp [cost,edgeLength,loop,(siteDist_eq_zero _ _).mpr rfl]
      · let p : Road G := ⟨_,_,.edge e (.inl rfl)⟩
        have someP : emit e = some p := by simp [emit,p,z,loop]
        simp only [List.filterMap_cons,someP,List.map_cons,List.sum_cons,ih]
        simp [charge,cost,p,edgeLength,one]
  have h := sum (List.finRange G.nE)
  rwa [← List.ofFn_eq_map,List.sum_ofFn] at h

private theorem initial_value (W : (H : Network 2 r) → (Fin H.nE → Nat) → Nat)
    (ex : ∀ H, ExactValue H (W H)) (c : Fin G.nE → Nat) (unit : ∀ e, c e ≤ 1) :
    W (topology G (initial G c)) (fun _ => 1) = W G c := by
  obtain ⟨f,minf,ef⟩ := ex (topology G (initial G c)) (fun _ => 1)
  obtain ⟨g,ming,eg⟩ := ex G c
  have lo := (minimum_iff _ f).mp minf g
  have hi := (minimum_iff _ g).mp ming f
  rw [bill_roads,bill_roads,initial_charge _ unit,initial_charge _ unit] at lo
  rw [ef,eg,bill_roads,initial_charge _ unit]
  exact lo.antisymm hi

private theorem road_at_terminals (p : Road G) {s t : Terminal 2 r}
    (l : p.left = G.terminal s) (r' : p.right = G.terminal t) (diff : p.left ≠ p.right) :
    ∃ q : Route G, route p = some (q,1) ∧ q.src=s ∧ q.dst=t := by
  have ne : s ≠ t := fun h => diff (l.trans ((congrArg G.terminal h).trans r'.symm))
  rcases p with ⟨left,right,trail⟩
  change left = G.terminal s at l
  change right = G.terminal t at r'
  subst left; subst right
  dsimp only [route]
  simp only [terminalAt_root, bind,Option.bind,pure,dif_pos ne]
  exact ⟨_,rfl,(Sewing.eraseRoute _ _ _ _).property.1,(Sewing.eraseRoute _ _ _ _).property.2.1⟩

private theorem at_leaf (rs : List (Road G)) (ready : Ready [] rs) (f : Pinned G) :
    ∃ ps, rs.mapM route = some ps ∧ 2*RawPaths.rewardUnits ps = (rs.map (charge f)).sum := by
  classical
  induction rs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p rs ih =>
    obtain ⟨neq,a,b⟩ := ready p List.mem_cons_self
    have terminal {x : Fin G.nV} (h : Ordinary G x → x ∈ ([] : List (Fin G.nV))) :
        ∃ t, x=G.terminal t := by by_contra! no; exact List.not_mem_nil (h no)
    obtain ⟨s,hs⟩ := terminal a
    obtain ⟨t,ht⟩ := terminal b
    obtain ⟨q,hq,src,dst⟩ := road_at_terminals p hs ht neq
    obtain ⟨ps,out,score⟩ := ih (fun x hx => ready x (.tail _ hx))
    refine ⟨(q,1)::ps,by simp [List.mapM_cons,hq,out],?_⟩
    have fee : charge f p = 2*dist s t := by simp [charge,hs,ht,f.property,natural_distance]
    simp only [RawPaths.rewardUnits,List.map_cons,List.sum_cons,Nat.mul_one,Nat.mul_add] at *
    rw [src,dst,fee,score]

private def EvenFour (rs : List (Road G)) :=
  ∀ w, Ordinary G w → portCount w rs ≤ 4 ∧ Even (portCount w rs)

private theorem successor (hr : 0 < r) (W : (H : Network 2 r) → (Fin H.nE → Nat) → Nat)
    (ex : ∀ H, ExactValue H (W H)) (rs : List (Road G)) (v : Fin G.nV) (ord : Ordinary G v)
    (loopless : ∀ p ∈ rs, p.left≠p.right) (even : EvenFour rs) :
    ∃ ps ∈ options rs v ord, W (topology G ps) (fun _ => 1) = W (topology G rs) (fun _ => 1) := by
  have four := even v ord
  have cnt := current_degree rs v loopless
  have dims : (rs.filterMap (fun p => p.atLeft v)).length = 0 ∨
      (rs.filterMap (fun p => p.atLeft v)).length = 2 ∨
      (rs.filterMap (fun p => p.atLeft v)).length = 4 := by
    obtain ⟨k,hk⟩ := four.2
    omega
  have global : InnerEuler (topology G rs) (fun _ => 1) := fun w ordinary => by
    rw [degree_topology]
    exact (even w ordinary).2
  generalize h : rs.filterMap (fun p => p.atLeft v) = ls at dims
  have single {ps} (one : options rs v ord = [ps]) :
      ∃ qs ∈ options rs v ord, W (topology G qs) (fun _ => 1) = W (topology G rs) (fun _ => 1) :=
    ⟨ps,by rw [one]; simp,(suppress_value W ex rs v ord loopless one).symm⟩
  rcases ls with _|⟨a,as'⟩
  · exact single (ps := rs.filter (fun p => p.left != v && p.right != v)) (by simp [options,h])
  rcases as' with _|⟨b,bs'⟩
  · simp at dims
  rcases bs' with _|⟨c,cs'⟩
  · exact single (ps := rs.filter (fun p => p.left != v && p.right != v) ++ connect ord a b) (by simp [options,h])
  rcases cs' with _|⟨d,ds'⟩
  · simp at dims
  rcases ds' with _|⟨e,es⟩
  · exact four_choices hr W ex rs v ord loopless global a b c d h
  simp at dims

private theorem reduce_total (hr : 0 < r) (W : (H : Network 2 r) → (Fin H.nE → Nat) → Nat)
    (ex : ∀ H, ExactValue H (W H)) (base : Nat) (vs : List (Fin G.nV)) (rs : List (Road G))
    (ready : Ready vs rs) (even : EvenFour rs) (same : W (topology G rs) (fun _ => 1) = base) :
    ∃ ps, reduce W base vs rs = some ps ∧ 2*RawPaths.rewardUnits ps = base := by
  induction vs generalizing rs with
  | nil =>
    obtain ⟨f,_,value⟩ := ex (topology G rs) (fun _ => 1)
    obtain ⟨ps,read,score⟩ := at_leaf rs ready f
    exact ⟨ps,read,score.trans (((bill_roads rs f).symm.trans value.symm).trans same)⟩
  | cons v vs ih =>
    have step (ord : Ordinary G v) (child : List (Road G)) (mem : child ∈ options rs v ord)
        (ok : W (topology G child) (fun _ => 1) = base) :
        ∃ ps, reduce W base vs child = some ps ∧ 2*RawPaths.rewardUnits ps = base := by
      apply ih child (option_ready rs v vs ready ord mem) _ ok
      intro w o
      obtain ⟨k,hk⟩ := option_parity rs v w ord mem
      obtain ⟨h,⟨j,hj⟩⟩ := even w o
      exact ⟨by omega,⟨j-k,by omega⟩⟩
    by_cases ord : Ordinary G v
    · obtain ⟨candidate,mem,good⟩ := successor hr W ex rs v ord (fun p h => (ready p h).1) even
      rw [reduce,dif_pos ord]
      dsimp only
      split <;> rename_i h
      · obtain rfl := List.mem_singleton.mp (h ▸ mem)
        exact step ord candidate mem (good.trans same)
      · cases selected : (options rs v ord).find? (fun ps => W (topology G ps) (fun _ => 1) == base) with
        | none =>
          have miss := List.find?_eq_none.mp selected candidate mem
          simp [good,same] at miss
        | some found =>
          simp only [bind,Option.bind]
          apply step ord found (List.mem_of_find?_eq_some selected)
          simpa using List.find?_some selected
    · rw [reduce,dif_neg ord]
      apply ih rs _ even same
      intro p hp
      obtain ⟨neq,left,right⟩ := ready p hp
      exact ⟨neq,fun o => (List.mem_cons.mp (left o)).resolve_left (fun eq => ord (eq ▸ o)),
        fun o => (List.mem_cons.mp (right o)).resolve_left (fun eq => ord (eq ▸ o))⟩

/-- Every checked LP backend makes the original-ID integral driver succeed. -/
theorem solve_total (hr : 0 < r) (B : (H : Network 2 r) → (Fin H.nE → Nat) → Answer H)
    (ok : ∀ H d, (B H d).check d = true) (G : Network 2 r) (c : Fin G.nE → Nat)
    (normal : UnitFour G c) : ∃ ps, solve B G c = some ps := by
  let W := SmallPartScan.read B
  have ex (H : Network 2 r) := exactValue_of_checked H (by decide) hr (B H) (ok H)
  have even : EvenFour (initial G c) := by
    intro w o
    obtain ⟨k,hk⟩ := initial_parity c normal.1 w
    rw [normal.2 w o] at hk
    exact ⟨by omega,⟨2-k,by omega⟩⟩
  obtain ⟨ps,read,score⟩ := reduce_total hr W ex (W G c) (List.finRange G.nV) (initial G c)
    (initial_ready c) even (initial_value W ex c normal.1)
  have cap := original_capacity _ _ _ read
  exact ⟨ps,by simp [solve,W,ok,SmallPartScan.read] at *; simp_all⟩

/-- Executable constructor including proof that the returned physical counts
give a feasible integral optimum; all chosen LP calls are ordinary values. -/
def construct (hr : 0 < r) (B : (H : Network 2 r) → (Fin H.nE → Nat) → Answer H)
    (ok : ∀ H d, (B H d).check d = true) (G : Network 2 r) (c : Fin G.nE → Nat)
    (normal : UnitFour G c) :
    {ps : Counts G // Optimal G c (interpret 1 ps) ∧ OnGrid 1 (interpret 1 ps)} :=
  match e : solve B G c with
  | some ps => ⟨ps,solve_sound hr B G c e⟩
  | none => False.elim (by obtain ⟨_,found⟩ := solve_total hr B ok G c normal; rw [e] at found; contradiction)

end Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver
