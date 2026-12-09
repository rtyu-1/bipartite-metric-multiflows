import Multiflow.Model.Networks.Model
import Multiflow.Model.Networks.ChangeData
import Multiflow.Existence.Splitting.PositiveEdges
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Split a positive supply edge into genuine parallel physical edges; path
multiplicities on the half grid are integral after the usual doubling. -/
namespace Multiflow.UnitCopies

def split (G : Instance) (e : Fin G.nE) : Instance where
  nV := G.nV
  nE := G.nE + 1
  edge := Fin.lastCases (G.edge e) G.edge
  capacity := Fin.lastCases 1 (fun x => if x = e then G.capacity e - 1 else G.capacity x)
  terminal := G.terminal
  terminal_injective := G.terminal_injective
  demand := G.demand

@[simp] theorem cap_old (G : Instance) (e x : Fin G.nE) :
    (split G e).capacity x.castSucc = if x=e then G.capacity e - 1 else G.capacity x := by
  simp only [split, Fin.lastCases_castSucc]
@[simp] theorem cap_new (G : Instance) (e : Fin G.nE) :
    (split G e).capacity (Fin.last G.nE) = 1 := by simp [split]

private def alt {G : Instance} (e x : Fin G.nE) : Fin (G.nE+1) :=
  if x = e then Fin.last G.nE else x.castSucc

private def collapse {G : Instance} (e : Fin G.nE) : Fin (G.nE+1) → Fin G.nE :=
  Fin.lastCases e id

theorem old_edge (G : Instance) (e x : Fin G.nE) :
    (split G e).edge x.castSucc = G.edge x := by simp [split]

theorem new_edge (G : Instance) (e : Fin G.nE) :
    (split G e).edge (Fin.last G.nE) = G.edge e := by simp [split]

private theorem alt_edge (G : Instance) (e x : Fin G.nE) :
    (split G e).edge (alt e x) = G.edge x := by
  by_cases hx : x=e <;> simp [alt,hx,new_edge,old_edge]

private theorem collapse_edge (G : Instance) (e : Fin G.nE) (x : Fin (G.nE+1)) :
    G.edge (collapse e x) = (split G e).edge x :=
  Fin.lastCases (motive := fun x => G.edge (collapse e x) = (split G e).edge x)
    (by simp [collapse,new_edge]) (fun i => by simp [collapse,old_edge]) x

private def changeIds {V E D : Nat} (f : Fin E → Fin D) (xs : List (Fin E × Fin V)) :=
  xs.map fun p => (f p.1,p.2)

private theorem lift_walk {G : Instance} {e : Fin G.nE} {f : Fin G.nE → Fin (G.nE+1)}
    (h : ∀ i, (split G e).edge (f i) = G.edge i) {u v xs} (hw : G.WalksTo u xs v) :
    (split G e).WalksTo u (changeIds f xs) v := by
  induction xs generalizing u with
  | nil => exact hw
  | cons x xs ih =>
    obtain ⟨i,w⟩ := x
    obtain ⟨hj,ht⟩ := hw
    exact ⟨by simpa only [Instance.Joins,h] using hj,ih ht⟩

private def liftRoute {G : Instance} {e : Fin G.nE} (p : Route G)
    (f : Fin G.nE → Fin (G.nE+1)) (h : ∀ i, (split G e).edge (f i) = G.edge i) : Route (split G e) where
  commodity := p.commodity
  steps := changeIds f p.steps
  walksTo := lift_walk h p.walksTo
  simple := by simpa [changeIds,List.map_map,Function.comp_def,Instance.source,split] using p.simple

private def keep {G : Instance} (e : Fin G.nE) (p : Route G) := liftRoute p Fin.castSucc (old_edge G e)
private def move {G : Instance} (e : Fin G.nE) (p : Route G) := liftRoute p (alt e) (alt_edge G e)

private theorem project_walk {G : Instance} {e : Fin G.nE} {u v xs}
    (hw : (split G e).WalksTo u xs v) : G.WalksTo u (changeIds (collapse e) xs) v := by
  induction xs generalizing u with
  | nil => exact hw
  | cons x xs ih =>
    obtain ⟨i,w⟩ := x
    obtain ⟨hj,ht⟩ := hw
    exact ⟨by simpa only [Instance.Joins,collapse_edge] using hj,ih ht⟩

private def project {G : Instance} {e : Fin G.nE} (p : Route (split G e)) : Route G where
  commodity := p.commodity
  steps := changeIds (collapse e) p.steps
  walksTo := project_walk p.walksTo
  simple := by simpa [changeIds,List.map_map,Function.comp_def,Instance.source,split] using p.simple

private theorem cast_ne_last {n : Nat} (x : Fin n) : x.castSucc ≠ Fin.last n := by
  intro h
  have h' := congrArg Fin.val h
  change x.val = n at h'
  omega

private theorem used_map {G H : Instance} {p : Route G} {q : Route H}
    (f : Fin G.nE → Fin H.nE) (edges : q.steps.map Prod.fst = (p.steps.map Prod.fst).map f)
    (j : Fin H.nE) : q.uses j = true ↔ ∃ i, p.uses i = true ∧ f i = j := by
  simp only [Route.uses,List.contains_iff_mem,edges,List.mem_map]

private theorem lift_used {G : Instance} {e : Fin G.nE} (p : Route G)
    (f : Fin G.nE → Fin (G.nE+1)) (h : ∀ i, (split G e).edge (f i) = G.edge i) (j) :
    (liftRoute p f h).uses j ↔ ∃ i, p.uses i ∧ f i = j :=
  used_map f (by simp [liftRoute,changeIds,List.map_map,Function.comp_def]) j

@[simp] private theorem keep_uses {G : Instance} (e : Fin G.nE) (p : Route G) (i : Fin G.nE) :
    (keep e p).uses i.castSucc = p.uses i := by
  apply Bool.eq_iff_iff.mpr
  simp [keep,lift_used,(Fin.castSucc_injective _).eq_iff]

@[simp] private theorem keep_last {G : Instance} (e : Fin G.nE) (p : Route G) :
    (keep e p).uses (Fin.last G.nE) = false := by
  apply Bool.eq_false_iff.mpr
  simp [keep,lift_used,cast_ne_last]

@[simp] private theorem move_last {G : Instance} (e : Fin G.nE) (p : Route G) :
    (move e p).uses (Fin.last G.nE) = p.uses e := by
  apply Bool.eq_iff_iff.mpr
  simp only [move,lift_used,alt]
  constructor
  · rintro ⟨i,hu,hi⟩
    split at hi
    · rename_i h; exact h ▸ hu
    · exact False.elim (cast_ne_last _ hi)
  · intro h; exact ⟨e,h,by simp⟩

@[simp] private theorem move_uses {G : Instance} (e : Fin G.nE) (p : Route G) (i : Fin G.nE) :
    (move e p).uses i.castSucc = (if i=e then false else p.uses i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [move,lift_used,alt]
  constructor
  · rintro ⟨j,hu,hj⟩
    split at hj
    · exact False.elim (cast_ne_last _ hj.symm)
    · rename_i hn
      obtain rfl := Fin.castSucc_injective _ hj
      simp [hn,hu]
  · split
    · simp
    · rename_i hn
      intro h; exact ⟨i,h,by simp [hn]⟩

private theorem project_uses {G : Instance} {e : Fin G.nE} (p : Route (split G e)) (i : Fin G.nE) :
    (project p).uses i = (p.uses i.castSucc || (decide (i=e) && p.uses (Fin.last G.nE))) := by
  apply Bool.eq_iff_iff.mpr
  rw [used_map (p:=p) (q:=project p) (collapse e) (by simp [project,changeIds,List.map_map,Function.comp_def])]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hi⟩
    revert hj hi
    exact Fin.lastCases (motive := fun j => p.uses j → collapse e j = i →
      p.uses i.castSucc = true ∨ i=e ∧ p.uses (Fin.last G.nE) = true)
      (by simp [collapse]; intro h hi; exact Or.inr ⟨hi.symm,h⟩)
      (by intro x h hi; simp only [collapse,Fin.lastCases_castSucc,id_eq] at hi; exact Or.inl (hi ▸ h)) j
  · rintro (hh | ⟨rfl,hh⟩)
    · exact ⟨_,hh,by simp [collapse]⟩
    · exact ⟨_,hh,by simp [collapse]⟩


private def retag {G H : Instance} {W : Type} (f : Route G → Route H) (F : Stock G W) : Stock H W :=
  F.map fun x => (f x.1,x.2)

private def glue {G : Instance} {W : Type} (e : Fin G.nE) (A B : Stock G W) : Stock (split G e) W :=
  retag (keep e) A ++ retag (move e) B

private theorem wt_retag {G H : Instance} {W : Type} [AddCommMonoid W] (f : Route G → Route H)
    (F : Stock G W) (P : Route H → Bool) :
    Stock.weightWhere (retag f F) P = Stock.weightWhere F (fun p => P (f p)) :=
  Stock.weightWhere_map F f id rfl (fun _ _ => rfl) P

private theorem wt_append {G : Instance} {W : Type} [AddCommMonoid W] (F H : Stock G W)
    (P : Route G → Bool) :
    Stock.weightWhere (F++H) P = Stock.weightWhere F P + Stock.weightWhere H P := by
  induction F with
  | nil => simp [Stock.weightWhere]
  | cons x xs ih => obtain ⟨_,_⟩ := x; simp [Stock.weightWhere,ih,add_assoc]

private theorem wt_false {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock G W) :
    Stock.weightWhere F (fun _ => false) = 0 := by
  induction F with
  | nil => rfl
  | cons x xs ih => obtain ⟨_,_⟩ := x; simp [Stock.weightWhere,ih]

private theorem wt_glue {G : Instance} {W : Type} [AddCommMonoid W] (e : Fin G.nE) (A B : Stock G W)
    (P : Route (split G e) → Bool) :
    Stock.weightWhere (glue e A B) P = Stock.weightWhere A (fun p => P (keep e p)) +
      Stock.weightWhere B (fun p => P (move e p)) := by simp [glue,wt_append,wt_retag]

private theorem load_keep {G : Instance} {W : Type} [AddCommMonoid W] (e : Fin G.nE) (A B : Stock G W) :
    Stock.load (glue e A B) e.castSucc = Stock.load A e := by
  simp [Stock.load,wt_glue,wt_false]

private theorem load_move {G : Instance} {W : Type} [AddCommMonoid W] (e : Fin G.nE) (A B : Stock G W) :
    Stock.load (glue e A B) (Fin.last G.nE) = Stock.load B e := by
  simp [Stock.load,wt_glue,wt_false]

private theorem load_other {G : Instance} {W : Type} [AddCommMonoid W] (e i : Fin G.nE)
    (A B : Stock G W) (hne : i ≠ e) :
    Stock.load (glue e A B) i.castSucc = Stock.load A i + Stock.load B i := by
  simp [Stock.load,wt_glue,hne]

private theorem glue_amount {G : Instance} {W : Type} [AddCommMonoid W] (e : Fin G.nE)
    (A B : Stock G W) (k : Commodity) :
    Stock.amount (glue e A B) k = Stock.amount A k + Stock.amount B k :=
  wt_glue e A B _

private theorem nn_retag {G H : Instance} {W : Type} [LE W] [Zero W] (f : Route G → Route H)
    (F : Stock G W) (hn : ∀ x ∈ F, 0 ≤ x.2) : ∀ x ∈ retag f F, 0 ≤ x.2 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact hn y hy

private theorem nn_glue {G : Instance} {W : Type} [LE W] [Zero W] (e : Fin G.nE) (A B : Stock G W)
    (ha : ∀ x ∈ A, 0 ≤ x.2) (hb : ∀ x ∈ B, 0 ≤ x.2) : ∀ x ∈ glue e A B, 0 ≤ x.2 := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact nn_retag _ A ha _ hx
  · exact nn_retag _ B hb _ hx

private theorem union_le {G : Instance} {W : Type} [AddCommMonoid W] [PartialOrder W]
    [IsOrderedAddMonoid W] (F : Stock G W) (P Q : Route G → Bool) (hn : ∀ x ∈ F, 0 ≤ x.2) :
    Stock.weightWhere F (fun p => P p || Q p) ≤ Stock.weightWhere F P + Stock.weightWhere F Q := by
  induction F with
  | nil => simp [Stock.weightWhere]
  | cons x xs ih =>
    obtain ⟨p,w⟩ := x
    have hw : 0 ≤ w := hn (p,w) List.mem_cons_self
    have htail := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    have hfirst : (if P p || Q p then w else 0) ≤
        (if P p then w else 0) + (if Q p then w else 0) := by
      cases hp : P p <;> cases hq : Q p <;> simp [hp,hq,hw]
      exact le_add_of_nonneg_right hw
    simpa only [Stock.weightWhere,add_assoc,add_left_comm,add_comm] using add_le_add hfirst htail

private theorem project_amount {G : Instance} {W : Type} [AddCommMonoid W] {e : Fin G.nE}
    (F : Stock (split G e) W) (k) : Stock.amount (retag project F) k = Stock.amount F k :=
  wt_retag project F _

private theorem project_same {G : Instance} {W : Type} [AddCommMonoid W] {e : Fin G.nE}
    (F : Stock (split G e) W) (i : Fin G.nE) (hne : i≠e) :
    Stock.load (retag project F) i = Stock.load F i.castSucc := by
  simp [Stock.load,wt_retag,project_uses,hne]

private theorem project_merge {G : Instance} {W : Type} [AddCommMonoid W] [PartialOrder W]
    [IsOrderedAddMonoid W] {e : Fin G.nE} (F : Stock (split G e) W) (hn : ∀ x ∈ F, 0 ≤ x.2) :
    Stock.load (retag project F) e ≤ Stock.load F e.castSucc + Stock.load F (Fin.last G.nE) := by
  simp only [Stock.load,wt_retag,project_uses,decide_true,Bool.true_and]
  exact union_le _ _ _ hn

/-- Split doubled integer path counts into two stocks. Up to `b` half-units
using `e` go to the second stock; all filtered path counts sum back exactly. -/
private theorem partition_nat {G : Instance} (F : NatStock G) (e : Fin G.nE) (b : Nat) :
    ∃ A B : NatStock G, (∀ P, Stock.weightWhere A P + Stock.weightWhere B P =
      Stock.weightWhere F P) ∧ B.load e = min b (F.load e) := by
  induction F with
  | nil => exact ⟨[],[],fun _ => rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,w⟩ := x
    obtain ⟨A,B,hs,hb⟩ := ih
    let moved := if p.uses e then min w (b - B.load e) else 0
    have hm : moved ≤ w := by unfold moved; split <;> omega
    refine ⟨(p,w-moved)::A,(p,moved)::B,?_,?_⟩
    · intro P
      have := hs P
      simp only [Stock.weightWhere]
      by_cases hp : P p <;> simp [hp] <;> omega
    · change (if p.uses e then moved else 0) + B.load e =
        min b ((if p.uses e then w else 0) + NatStock.load xs e)
      unfold moved
      cases hp : p.uses e <;> simp only [hp,Bool.false_eq_true,if_false,if_true,Nat.zero_add] <;> omega

private noncomputable def scale {G : Instance} (a : ℝ) (F : RealStock G) : RealStock G :=
  F.map fun x => (x.1,a*x.2)

private theorem wt_scale {G : Instance} (a : ℝ) (F : RealStock G) (P : Route G → Bool) :
    Stock.weightWhere (scale a F) P = a * Stock.weightWhere F P :=
  Stock.weightWhere_map F id (fun x => a*x) (mul_zero _) (mul_add _) P

private theorem nn_scale {G : Instance} (a : ℝ) (F : RealStock G) (ha : 0 ≤ a)
    (hf : ∀ x ∈ F, 0 ≤ x.2) : ∀ y ∈ scale a F, 0 ≤ y.2 := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg ha (hf x hx)


private theorem lift_nat {G : Instance} (e : Fin G.nE) (b : Nat) (F : NatStock G)
    (hc : ∀ i, F.load i ≤ b * G.capacity i) :
    ∃ N : NatStock (split G e), (∀ k, N.amount k = F.amount k) ∧
      ∀ i, N.load i ≤ b * (split G e).capacity i := by
  obtain ⟨A,B,hs,hb⟩ := partition_nat F e b
  refine ⟨glue e A B,fun k => (glue_amount e A B k).trans (hs _),?_⟩
  intro i
  refine Fin.lastCases (motive := fun i => Stock.load (glue e A B) i ≤ b * (split G e).capacity i)
    ?_ ?_ i
  · change Stock.load (glue e A B) (Fin.last G.nE) ≤ b * (split G e).capacity (Fin.last G.nE)
    rw [load_move e A B,cap_new,Nat.mul_one]
    exact hb.le.trans (min_le_left _ _)
  · intro j
    by_cases hj : j=e
    · subst j
      rw [load_keep,cap_old,if_pos rfl,Nat.mul_sub,Nat.mul_one]
      have ha : A.load e + B.load e = F.load e := hs _
      have ht := hc e
      change A.load e ≤ _
      omega
    · rw [load_other e j A B hj, cap_old,if_neg hj]
      exact (hs _).le.trans (hc j)

private theorem down_nat {G : Instance} (e : Fin G.nE) (he : 0 < G.capacity e) (b : Nat)
    (F : NatStock (split G e)) (hc : ∀ i, F.load i ≤ b * (split G e).capacity i) :
    ∃ N : NatStock G, (∀ k, N.amount k = F.amount k) ∧ ∀ i, N.load i ≤ b * G.capacity i := by
  refine ⟨retag project F, project_amount F,?_⟩
  intro i
  by_cases hi : i=e
  · subst i
    have h₁ := hc e.castSucc
    have h₂ := hc (Fin.last G.nE)
    rw [cap_new,Nat.mul_one] at h₂
    rw [cap_old,if_pos rfl] at h₁
    have hh : b*(G.capacity e-1)+b = b*G.capacity e := by
      rw [← Nat.mul_add_one]
      congr 1
      omega
    exact (project_merge F (fun _ _ => Nat.zero_le _)).trans
      ((add_le_add h₁ h₂).trans hh.le)
  · rw [NatStock.load,project_same F i hi]
    simpa [cap_old,hi] using hc i.castSucc

private theorem lift_real {G : Instance} (e : Fin G.nE) (he : 0 < G.capacity e) (F : RealStock G)
    (hn : ∀ x ∈ F, 0 ≤ x.2) (hc : ∀ i, F.load i ≤ (G.capacity i : ℝ)) :
    ∃ N : RealStock (split G e), (∀ x ∈ N, 0 ≤ x.2) ∧ (∀ k, N.amount k = F.amount k) ∧
      ∀ i, N.load i ≤ ((split G e).capacity i : ℝ) := by
  let r : ℝ := 1 / (G.capacity e : ℝ)
  have hp : (0:ℝ) < G.capacity e := by exact_mod_cast he
  have h1 : (1:ℝ) ≤ G.capacity e := by exact_mod_cast he
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hl : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hp).mpr h1)
  have hrmul : r * (G.capacity e : ℝ) = 1 := div_mul_cancel₀ _ hp.ne'
  have hsub : ((G.capacity e - 1 : Nat) : ℝ) = (G.capacity e : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ G.capacity e), Nat.cast_one]
  let A := scale (1-r) F
  let B := scale r F
  have hs (P : Route G → Bool) : Stock.weightWhere A P + Stock.weightWhere B P = Stock.weightWhere F P := by
    simp only [A,B,wt_scale,sub_mul,one_mul,sub_add_cancel]
  refine ⟨glue e A B,nn_glue _ _ _ (nn_scale _ _ hl hn) (nn_scale _ _ hr hn),
    fun k => (glue_amount e A B k).trans (hs _),?_⟩
  intro i
  refine Fin.lastCases (motive := fun i => Stock.load (glue e A B) i ≤ ((split G e).capacity i : ℝ))
    ?_ ?_ i
  · change Stock.load (glue e A B) (Fin.last G.nE) ≤ ((split G e).capacity (Fin.last G.nE) : ℝ)
    rw [load_move e A B,cap_new,Nat.cast_one,Stock.load,show Stock.weightWhere B _ = _ from wt_scale _ F _]
    exact (mul_le_mul_of_nonneg_left (hc e) hr).trans hrmul.le
  · intro j
    by_cases hj : j=e
    · subst j
      rw [load_keep,cap_old,if_pos rfl,hsub,Stock.load,show Stock.weightWhere A _ = _ from wt_scale _ F _]
      apply (mul_le_mul_of_nonneg_left (hc e) hl).trans
      rw [sub_mul,one_mul,hrmul]
    · rw [load_other e j A B hj,cap_old,if_neg hj]
      exact (hs _).le.trans (hc j)

private theorem down_real {G : Instance} (e : Fin G.nE) (he : 0 < G.capacity e)
    (F : RealStock (split G e)) (hn : ∀ x ∈ F, 0 ≤ x.2)
    (hc : ∀ i, F.load i ≤ ((split G e).capacity i : ℝ)) :
    ∃ N : RealStock G, (∀ x ∈ N, 0 ≤ x.2) ∧ (∀ k, N.amount k = F.amount k) ∧
      ∀ i, N.load i ≤ (G.capacity i : ℝ) := by
  refine ⟨retag project F,nn_retag _ _ hn,project_amount F,?_⟩
  intro i
  by_cases hi : i=e
  · subst i
    have h₁ := hc e.castSucc
    have h₂ := hc (Fin.last G.nE)
    rw [cap_new,Nat.cast_one] at h₂
    rw [cap_old,if_pos rfl,Nat.cast_sub (by omega : 1 ≤ G.capacity e),Nat.cast_one] at h₁
    exact (project_merge F hn).trans (by linarith)
  · rw [RealStock.load,project_same F i hi]
    simpa [cap_old,hi] using hc i.castSucc

/-- Splitting a capacity into its integer remainder and a new unit parallel
preserves the fractional and half-grid feasibility predicates, with exact
individual commodity quotas. -/
theorem split_iff {G : Instance} (e : Fin G.nE) (he : 0 < G.capacity e) :
    ((split G e).FractionallyFeasible ↔ G.FractionallyFeasible) ∧
    ((split G e).HalfIntegrallyFeasible ↔ G.HalfIntegrallyFeasible) := by
  constructor
  · constructor
    · rintro ⟨F,hn,hq,hc⟩
      obtain ⟨N,hh,ha,hl⟩ := down_real e he F hn hc
      exact ⟨N,hh,fun k => (ha k).trans (hq k),hl⟩
    · rintro ⟨F,hn,hq,hc⟩
      obtain ⟨N,hh,ha,hl⟩ := lift_real e he F hn hc
      exact ⟨N,hh,fun k => (ha k).trans (hq k),hl⟩
  · constructor
    · rintro ⟨F,hq,hc⟩
      obtain ⟨N,ha,hl⟩ := down_nat e he 2 F hc
      exact ⟨N,fun k => (ha k).trans (hq k),hl⟩
    · rintro ⟨F,hq,hc⟩
      obtain ⟨N,ha,hl⟩ := lift_nat e 2 F hc
      exact ⟨N,fun k => (ha k).trans (hq k),hl⟩

theorem split_enlarged_iff {G : Instance} (e : Fin G.nE) (he : 0 < G.capacity e) :
    (Enlarged.FractionallyFeasible (split G e) ↔ Enlarged.FractionallyFeasible G) ∧
    (Enlarged.HalfIntegrallyFeasible (split G e) ↔ Enlarged.HalfIntegrallyFeasible G) := by
  constructor
  · constructor
    · rintro ⟨F,hn,hq,hc⟩
      obtain ⟨N,hh,ha,hl⟩ := down_real e he F hn hc
      exact ⟨N,hh,fun k => (congrArg (2*·) (ha k)).trans (hq k),hl⟩
    · rintro ⟨F,hn,hq,hc⟩
      obtain ⟨N,hh,ha,hl⟩ := lift_real e he F hn hc
      exact ⟨N,hh,fun k => (congrArg (2*·) (ha k)).trans (hq k),hl⟩
  · constructor
    · rintro ⟨F,hq,hc⟩
      obtain ⟨N,ha,hl⟩ := down_nat e he 2 F hc
      exact ⟨N,fun k => (ha k).trans (hq k),hl⟩
    · rintro ⟨F,hq,hc⟩
      obtain ⟨N,ha,hl⟩ := lift_nat e 2 F hc
      exact ⟨N,fun k => (ha k).trans (hq k),hl⟩


theorem one_change {n : Nat} (e : Fin n) {f g : Fin n → Nat} (z : Nat)
    (hf : ∀ i, f i = g i + (if i=e then z else 0)) :
    ((List.finRange n).map g).sum + z = ((List.finRange n).map f).sum := by
  simp only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  simp_rw [hf,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single e]
  · simp
  · intro i _ hi; simp [hi]
  · simp

private def contribution {V : Nat} (uv : Fin V × Fin V) (v : Fin V) (c : Nat) :=
  (if uv.1=v then c else 0) + (if uv.2=v then c else 0)

/-- The sum of incident capacity at every single vertex is preserved, also for loops. -/
theorem supplyDegree {G : Instance} (e : Fin G.nE) (he : 0 < G.capacity e) (v : Fin G.nV) :
    (split G e).supplyDegree v = G.supplyDegree v := by
  change ((List.finRange (G.nE+1)).map fun x => contribution ((split G e).edge x) v
    ((split G e).capacity x)).sum = ((List.finRange G.nE).map fun x => contribution (G.edge x) v
      (G.capacity x)).sum
  rw [List.finRange_succ_last]
  simp only [List.map_append,List.map_map,Function.comp_def,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,old_edge,cap_old,new_edge,cap_new]
  apply one_change e
  intro i
  by_cases h : i=e
  · subst i
    simp only [if_true]
    unfold contribution
    by_cases h₁ : (G.edge e).1=v <;> by_cases h₂ : (G.edge e).2=v <;> simp [h₁,h₂] <;> omega
  · simp [h]

private theorem euler_iff {G : Instance} (e : Fin G.nE) (he : 0 < G.capacity e) :
    (split G e).JointEuler ↔ G.JointEuler := by
  unfold Instance.JointEuler
  simp only [supplyDegree e he]
  rfl

private theorem enlarged_euler_iff {G : Instance} (e : Fin G.nE) (he : 0 < G.capacity e) :
    Enlarged.JointEuler (split G e) ↔ Enlarged.JointEuler G := by
  unfold Enlarged.JointEuler
  simp only [supplyDegree e he]
  rfl

/-- The number of unit-copy separations still needed in the positive support. -/
def surplus (G : Instance) := ((List.finRange G.nE).map fun e => G.capacity e - 1).sum

private theorem surplus_step {G : Instance} (e : Fin G.nE) (he : 1 < G.capacity e) :
    surplus (split G e) + 1 = surplus G := by
  unfold surplus
  change ((List.finRange (G.nE+1)).map _).sum + 1 = _
  rw [List.finRange_succ_last]
  simp only [List.map_append,List.map_map,Function.comp_def,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,cap_old,cap_new,Nat.sub_self]
  apply one_change e
  intro i
  by_cases h : i=e
  · subst i
    simp only [if_true]
    omega
  · simp [h]

/-- A witness records the actual physical operations leading to the unit graph:
discard zero-capacity edges or peel a unit parallel off an edge of capacity at least two. -/
inductive Expansion : Instance → Instance → Prop where
  | done (G : Instance) : Expansion G G
  | filter {G H} (tail : Expansion (PositiveEdges.graph G) H) : Expansion G H
  | peel {G H} (e : Fin G.nE) (he : 1 < G.capacity e) (tail : Expansion (split G e) H) : Expansion G H

private theorem positive_split {G : Instance} (h : ∀ e, 0 < G.capacity e)
    (e : Fin G.nE) (he : 1 < G.capacity e) : ∀ i, 0 < (split G e).capacity i := by
  intro i
  refine Fin.lastCases (motive := fun i => 0 < (split G e).capacity i) ?_ ?_ i
  · change 0 < (split G e).capacity (Fin.last G.nE)
    rw [cap_new]; decide
  · intro j
    rw [cap_old]
    split <;> first | omega | exact h j

private theorem normalize_positive (G : Instance) (hp : ∀ e, 0 < G.capacity e) :
    ∃ H, Expansion G H ∧ ∀ e, H.capacity e = 1 := by
  classical
  by_cases h : ∀ e, G.capacity e = 1
  · exact ⟨G,.done G,h⟩
  · obtain ⟨e,hn⟩ := not_forall.mp h
    have he : 1 < G.capacity e := by have := hp e; omega
    obtain ⟨H,hp',hu⟩ := normalize_positive (split G e) (positive_split hp e he)
    exact ⟨H,.peel e he hp',hu⟩
termination_by surplus G
decreasing_by have hh := surplus_step e he; omega

theorem exists_unit_expansion (G : Instance) : ∃ H, Expansion G H ∧ ∀ e, H.capacity e = 1 := by
  obtain ⟨H,hex,hu⟩ := normalize_positive (PositiveEdges.graph G) (PositiveEdges.positive G)
  exact ⟨H,.filter hex,hu⟩

/-- Both scales of the existence argument are preserved along the *same* physical expansion. -/
theorem Expansion.preserves {G H : Instance} (h : Expansion G H) :
    (H.JointEuler ↔ G.JointEuler) ∧ (H.FractionallyFeasible ↔ G.FractionallyFeasible) ∧
    (H.HalfIntegrallyFeasible ↔ G.HalfIntegrallyFeasible) ∧
    (Enlarged.IntegralDegrees H ↔ Enlarged.IntegralDegrees G) ∧
    (Enlarged.JointEuler H ↔ Enlarged.JointEuler G) ∧
    (Enlarged.FractionallyFeasible H ↔ Enlarged.FractionallyFeasible G) ∧
    (Enlarged.HalfIntegrallyFeasible H ↔ Enlarged.HalfIntegrallyFeasible G) := by
  induction h with
  | done G => exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩
  | @filter G H _ ih =>
    obtain ⟨a,b,c,d,e,f,g⟩ := ih
    exact ⟨a.trans (PositiveEdges.euler_iff G),b.trans (PositiveEdges.fractional_iff G),
      c.trans (PositiveEdges.half_iff G),d,e.trans (PositiveEdges.enlarged_euler_iff G),
      f.trans (PositiveEdges.enlarged_fractional_iff G),g.trans (PositiveEdges.enlarged_half_iff G)⟩
  | @peel G H i hi _ ih =>
    obtain ⟨a,b,c,d,e,f,g⟩ := ih
    have hj : 0 < G.capacity i := by omega
    obtain ⟨fr,ha⟩ := split_iff i hj
    obtain ⟨fr',ha'⟩ := split_enlarged_iff i hj
    exact ⟨a.trans (euler_iff i hj),b.trans fr,c.trans ha,d,e.trans (enlarged_euler_iff i hj),
      f.trans fr',g.trans ha'⟩

theorem existence_iff_unit : DoubleTriangleExistence ↔
    ∀ G : Instance, (∀ e, G.capacity e = 1) → G.JointEuler →
      G.FractionallyFeasible → G.HalfIntegrallyFeasible := by
  constructor
  · exact fun h G _ => h G
  · intro h G he hf
    obtain ⟨H,hs,hu⟩ := exists_unit_expansion G
    obtain ⟨ej,fr,ha,_⟩ := hs.preserves
    exact ha.mp (h H hu (ej.mpr he) (fr.mpr hf))

theorem enlarged_existence_iff_unit : Enlarged.Existence ↔
    ∀ G : Instance, (∀ e, G.capacity e = 1) → Enlarged.IntegralDegrees G → Enlarged.JointEuler G →
      Enlarged.FractionallyFeasible G → Enlarged.HalfIntegrallyFeasible G := by
  constructor
  · exact fun h G _ => h G
  · intro h G hi he hf
    obtain ⟨H,hs,hu⟩ := exists_unit_expansion G
    obtain ⟨_,_,_,hdeg,ej,fr,ha⟩ := hs.preserves
    exact ha.mp (h H hu (hdeg.mpr hi) (ej.mpr he) (fr.mpr hf))

end Multiflow.UnitCopies
