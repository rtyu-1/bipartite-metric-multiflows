import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticSparseEnergy

/-! The sparse rational constraints have exactly the price of the fifteen
free terminal pairs. Positive data flow from a free packing gives the lower
bound; an optimal pinned Γ-map gives a feasible rational LP optimum. -/
namespace Multiflow.AlgorithmArithmeticSparse
open AlgorithmPrice Gamma

def Feasible (G : Instance) (x : Vec (dimension G)) : Prop :=
  ∀ c∈constraints G,0≤slack c x

private theorem geometry_mem {G : Instance} {k : Fin 15} {c : Constraint (dimension G)}
    (h : c∈separate G k :: (List.finRange G.nE).flatMap fun e=>[lip G k e false,lip G k e true]) :
    c∈constraints G :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨k,List.mem_finRange _,h⟩)

private theorem lips_mem (G : Instance) (k : Fin 15) (e : Fin G.nE) (rev : Bool) : lip G k e rev∈constraints G := by
  refine geometry_mem (k:=k) (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,List.mem_finRange _,?_⟩))
  cases rev <;> simp

private theorem length_nonneg {G : Instance} {x : Vec (dimension G)} (h : Feasible G x) (e : Fin G.nE) :
    0≤x[(lenVar G e).val] := by
  have keep : lower (lenVar G e)∈constraints G := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨lenVar G e,List.mem_finRange _,List.mem_cons_self⟩)
  simpa using h _ keep

private theorem lengths_bound {G : Instance} {x : Vec (dimension G)} (h : Feasible G x) (k : Fin 15) :
    ∀ {v w : Fin G.nV} (steps),G.WalksTo v steps w →
      x[(potVar G k v).val]-x[(potVar G k w).val]≤
        (steps.map (fun z=>x[(lenVar G z.1).val])).sum := by
  intro v w steps
  induction steps generalizing v with
  | nil => intro ok; change v=w at ok;subst v;simp
  | cons a as ih =>
    obtain ⟨e,z⟩ := a
    rintro ⟨joins,path⟩
    have f := h _ (lips_mem G k e false)
    have b := h _ (lips_mem G k e true)
    simp only [lip_slack,Bool.false_eq_true,if_false,if_true] at f b
    have one : x[(potVar G k v).val]-x[(potVar G k z).val]≤x[(lenVar G e).val] := by
      rcases joins with hp|hp <;> simp only [hp] at f b <;> linarith
    have t := ih path
    simp only [List.map_cons,List.sum_cons];linarith

private def index (b : Bool) (i : Fin 3) : Fin 6 := ⟨i.val+(if b then 3 else 0),by cases b <;> simp <;> omega⟩

private theorem pin_index (G : Instance) (b : Bool) (i : Fin 3) :
    terminal G (index b i)=G.terminal b i ∧ arm (index b i)=naturalLabel b i := by
  have bb : decide (3≤(index b i).val)=b := by cases b <;> simp [index]
  have ii : (⟨(index b i).val%3,Nat.mod_lt _ (by decide)⟩ : Fin 3)=i := by
    apply Fin.ext; cases b <;> simp [index]
  constructor
  · unfold terminal; rw [bb,ii]
  · apply Fin.ext; cases b <;> simp [index,arm,naturalLabel] <;> omega

private theorem samePair (G : Instance) (c : Commodity) :
    ∃ k : Fin 15,source G k=G.source c ∧ target G k=G.target c ∧ metric k=4 := by
  let a := index c.side c.pair.left
  let b := index c.side c.pair.right
  have lt : a<b := by
    have h : c.pair.left<c.pair.right := by cases c.pair <;> decide
    change c.pair.left.val+_ < c.pair.right.val+_; exact Nat.add_lt_add_right h _
  obtain ⟨k,eq,_⟩ := pairTable_valid.2 _ _ lt
  refine ⟨k,?_,?_,?_⟩
  · simpa only [source,eq] using (pin_index G c.side c.pair.left).1
  · simpa only [target,eq] using (pin_index G c.side c.pair.right).1
  · simp only [metric,eq,a,b,(pin_index G _ _).2]
    obtain ⟨s,t⟩ := c
    cases s <;> cases t <;> decide

private theorem crossPair (G : Instance) (a b : Fin 3) :
    ∃ k : Fin 15,source G k=G.terminal false a ∧ target G k=G.terminal true b ∧ metric k=2 := by
  have lt : index false a < index true b := by change a.val+0<b.val+3;omega
  obtain ⟨k,eq,_⟩ := pairTable_valid.2 _ _ lt
  refine ⟨k,?_,?_,?_⟩ <;> simp only [source,target,metric,eq,(pin_index G _ _).1,(pin_index G _ _).2]
  have tab : ∀ a b : Fin 3,dist (naturalLabel false a) (naturalLabel true b)=2 := by decide
  exact tab a b

private theorem walk_price {G : Instance} {x : Vec (dimension G)} (feas : Feasible G x) {r : FreeRoute G}
    (k : Fin 15) (reward : r.reward=metric k)
    (steps : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo (source G k) steps (target G k))
    (simple : (source G k :: steps.map Prod.snd).Nodup)
    (uses : ∀ e,r.uses e = (steps.map Prod.fst).contains e) :
    (r.reward:ℚ)≤∑ e : Fin G.nE,if r.uses e then x[(lenVar G e).val] else 0 := by
  have first := feas _ (geometry_mem (k:=k) List.mem_cons_self)
  rw [separate_slack] at first
  have dist := lengths_bound feas k steps walk
  have used : Finset.univ.filter (fun e =>r.uses e=true)=(steps.map Prod.fst).toFinset := by
    ext e;simp [uses,List.contains_iff_mem]
  rw [←Finset.sum_filter,used,List.sum_toFinset _ (edges_nodup _ walk simple),List.map_map]
  rw [reward]
  change _≤(steps.map fun z=>x[(lenVar G z.1).val]).sum
  linarith

theorem free_route_price {G : Instance} {x : Vec (dimension G)} (h : Feasible G x) (r : FreeRoute G) :
    (r.reward:ℚ) ≤ ∑ e : Fin G.nE,if r.uses e then x[(lenVar G e).val] else 0 := by
  cases r with
  | same p =>
    obtain ⟨k,s,t,m⟩ := samePair G p.commodity
    exact walk_price h k m.symm _ (s.symm ▸ t.symm ▸ p.walksTo) (s.symm ▸ p.simple) (fun _=>rfl)
  | cross p =>
    obtain ⟨k,s,t,m⟩ := crossPair G p.a p.b
    exact walk_price h k m.symm _ (s.symm ▸ t.symm ▸ p.walksTo) (s.symm ▸ p.simple) (fun _=>rfl)

theorem free_value_le (L : FreeLP) {G : Instance} (c : Fin G.nE→ℚ) (nn : ∀ e,0≤c e)
    {x : Vec (dimension G)} (h : Feasible G x) : L.value G c ≤ objective G c x := by
  obtain ⟨⟨F,valid,price⟩,_⟩ := L.maximum G c nn
  let len (e : Fin G.nE) : ℝ := x[(lenVar G e).val]
  have pay (T : FreeStock G) (positive : ∀ v∈T,0≤v.2) : Gamma.objective T≤∑ e,freeLoad T e*len e := by
    induction T with
    | nil => simp [Gamma.objective,freeLoad]
    | cons v T ih =>
      have tail := ih (fun a ha=>positive a (List.mem_cons_of_mem _ ha))
      have rr : (v.1.reward:ℝ)≤ ∑ e : Fin G.nE,if v.1.uses e then len e else 0 := by
        have casted := Rat.cast_le (K:=ℝ) |>.2 (free_route_price h v.1)
        have coe (e : Fin G.nE) : ((if v.1.uses e then x[(lenVar G e).val] else 0 : ℚ) : ℝ) =
            if v.1.uses e then len e else 0 := by split <;> rename_i eqn <;> simp [len,eqn]
        simpa only [Rat.cast_natCast,Rat.cast_sum,coe] using casted
      have hp := mul_le_mul_of_nonneg_left rr (positive v List.mem_cons_self)
      rw [Finset.mul_sum] at hp
      have ex : ∑ e, (if v.1.uses e then v.2 else 0)*len e =
          ∑ e,v.2*(if v.1.uses e then len e else 0) := by
        apply Finset.sum_congr rfl;intro e _;split <;> simp
      simpa only [Gamma.objective,freeLoad,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ex]
        using add_le_add hp tail
  have len0 (e) : 0≤len e := by dsimp [len];exact_mod_cast length_nonneg h e
  have bound := (pay F valid.1).trans (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (valid.2 e) (len0 e)))
  rw [price] at bound
  unfold objective
  dsimp only [len] at bound
  exact_mod_cast bound

end Multiflow.AlgorithmArithmeticSparse
