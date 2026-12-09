import Multiflow.Results.Fractionality.DoubleCliqueScaling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The nine-edge sharpness tree. Vertices 0–5 are terminal leaves, 6–8
are their three parents, and 9 is the center. Columns 0–5 are same-part
pairs, 6–8 are local cross pairs, and 9–14 are nonlocal cross pairs.
The cut argument applies to every physical path stock, including repeated
records and either orientation. -/
namespace Multiflow.DoubleClique.NineEdge

set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192

abbrev T := Terminal 3 3
abbrev V := Fin 10
abbrev E := Fin 9
abbrev P := Fin 15
abbrev Weights := P → ℝ

private def idx : T → Fin 3
  | .inl i | .inr i => i

private def leaf : T → V
  | .inl i => ⟨i.val, by omega⟩
  | .inr i => ⟨3+i.val, by omega⟩

private def ends (e : E) : V × V :=
  if h : e.val < 6 then (⟨e.val, by omega⟩, ⟨6 + e.val % 3, by omega⟩)
  else (⟨e.val, by omega⟩, 9)

def network : Network 3 3 where
  nV := 10
  nE := 9
  edge := ends
  terminal := leaf
  terminal_injective := by
    intro s t
    exact (by decide : ∀ s t : T, leaf s = leaf t → s = t) s t

private def tips (r : P) : T × T :=
  match r.val with
  | 0 => (.inl 0, .inl 1)
  | 1 => (.inl 0, .inl 2)
  | 2 => (.inl 1, .inl 2)
  | 3 => (.inr 0, .inr 1)
  | 4 => (.inr 0, .inr 2)
  | 5 => (.inr 1, .inr 2)
  | 6 => (.inl 0, .inr 0)
  | 7 => (.inl 1, .inr 1)
  | 8 => (.inl 2, .inr 2)
  | 9 => (.inl 0, .inr 1)
  | 10 => (.inl 0, .inr 2)
  | 11 => (.inl 1, .inr 0)
  | 12 => (.inl 1, .inr 2)
  | 13 => (.inl 2, .inr 0)
  | _ => (.inl 2, .inr 1)

private def label (s t : T) : P :=
  let a := min (leaf s).val (leaf t).val
  let b := max (leaf s).val (leaf t).val
  match a, b with
  | 0, 1 => 0
  | 0, 2 => 1
  | 1, 2 => 2
  | 3, 4 => 3
  | 3, 5 => 4
  | 4, 5 => 5
  | 0, 3 => 6
  | 1, 4 => 7
  | 2, 5 => 8
  | 0, 4 => 9
  | 0, 5 => 10
  | 1, 3 => 11
  | 1, 5 => 12
  | 2, 3 => 13
  | 2, 4 => 14
  | _, _ => 0

private def arm (t : T) : E :=
  match t with
  | .inl i => ⟨i.val, by omega⟩
  | .inr i => ⟨3+i.val, by omega⟩

private def parent (t : T) : V := ⟨6+(idx t).val, by omega⟩
private def stem (t : T) : E := ⟨6+(idx t).val, by omega⟩

private def steps (r : P) : List (E × V) :=
  let (s,t) := tips r
  if idx s = idx t then [(arm s, parent s), (arm t, leaf t)]
  else [(arm s, parent s), (stem s, 9), (stem t, parent t), (arm t, leaf t)]

private def walksBool (v : V) : List (E × V) → V → Bool
  | [], t => decide (v = t)
  | (e,w)::rest, t => (ends e == (v,w) || ends e == (w,v)) && walksBool w rest t

private theorem walksBool_sound (v : V) (l : List (E × V)) (t : V)
    (h : walksBool v l t = true) : network.WalksTo v l t := by
  induction l generalizing v with
  | nil => simpa [walksBool,Network.WalksTo] using h
  | cons x xs ih =>
    rcases x with ⟨e,w⟩
    simp only [walksBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨h.1, ih _ h.2⟩

def path (r : P) : Route network where
  src := (tips r).1
  dst := (tips r).2
  distinct := (by decide : ∀ i : P, (tips i).1 ≠ (tips i).2) r
  steps := steps r
  walksTo := walksBool_sound _ _ _ ((by decide :
    ∀ i : P, walksBool (leaf (tips i).1) (steps i) (leaf (tips i).2) = true) r)
  simple := (by decide : ∀ i : P, (leaf (tips i).1 :: (steps i).map Prod.snd).Nodup) r
  interior := (by decide : ∀ (i : P) (v : V), v ∈ ((steps i).map Prod.snd).dropLast →
    ∀ t : T, v ≠ leaf t) r

/-- The terminal side of the cut obtained by deleting a physical edge. -/
private def cut (e : E) (v : V) : Bool :=
  if e.val < 6 then decide (v.val = e.val) else
    decide (v.val = e.val ∨ v.val + 3 = e.val ∨ v.val + 6 = e.val)

/-- Incidence rows of the nine cuts. -/
private def row (e : E) : List P :=
  match e.val with
  | 0 => [0,1,6,9,10]
  | 1 => [0,2,7,11,12]
  | 2 => [1,2,8,13,14]
  | 3 => [3,4,6,11,13]
  | 4 => [3,5,7,9,14]
  | 5 => [4,5,8,10,12]
  | 6 => [0,1,3,4,9,10,11,13]
  | 7 => [0,2,3,5,9,11,12,14]
  | _ => [1,2,4,5,10,12,13,14]

private theorem edge_cut (e f : E) (u w : V) (hj : network.Joins f u w)
    (hd : cut e u ≠ cut e w) : f = e := by
  have cert : ∀ (e f : E), cut e (ends f).1 ≠ cut e (ends f).2 → f = e := by decide
  rcases hj with h | h
  · exact cert e f (by change ends f = (u,w) at h; simpa [h] using hd)
  · exact cert e f (by change ends f = (w,u) at h; simpa [h] using Ne.symm hd)

private theorem crosses {u v : V} (l : List (E × V)) (h : network.WalksTo u l v)
    (e : E) (hd : cut e u ≠ cut e v) : e ∈ l.map Prod.fst := by
  induction l generalizing u with
  | nil => change u = v at h; exact False.elim (hd (congrArg _ h))
  | cons x xs ih =>
    rcases x with ⟨f,w⟩
    rcases h with ⟨hj,ht⟩
    by_cases eq : cut e u = cut e w
    · exact List.mem_cons.mpr (Or.inr (ih ht (by simpa [← eq] using hd)))
    · exact List.mem_cons.mpr (Or.inl (edge_cut _ _ _ _ hj eq).symm)

private theorem uses_of_mem (p : Route network) (e : E)
    (hm : label p.src p.dst ∈ row e) : p.uses e = true := by
  have table : ∀ (s t : T) (e : E), s ≠ t → label s t ∈ row e →
    cut e (leaf s) ≠ cut e (leaf t) := by decide
  exact List.contains_iff_mem.mpr (crosses p.steps p.walksTo e
    (table _ _ _ p.distinct hm))

private noncomputable def sumAt (l : List P) (x : Weights) : ℝ :=
  ∑ i ∈ l.toFinset, x i

private noncomputable def rowLoad (x : Weights) (e : E) : ℝ := sumAt (row e) x

private def same : List P := [0,1,2,3,4,5]
private def cross : List P := [6,7,8,9,10,11,12,13,14]
private noncomputable def reward (x : Weights) : ℝ := 2 * sumAt same x + sumAt cross x

private noncomputable def bump (r : P) (w : ℝ) (x : Weights) : Weights :=
  fun i => (if i = r then w else 0) + x i

private theorem sum_bump (l : List P) (r : P) (w : ℝ) (x : Weights) :
    sumAt l (bump r w x) = (if r ∈ l then w else 0) + sumAt l x := by
  classical
  simp [sumAt,bump,Finset.sum_add_distrib]

private noncomputable def project : Stock network → Weights
  | [] => fun _ => 0
  | (p,w) :: rest => bump (label p.src p.dst) w (project rest)

private theorem project_nonneg (F : Stock network) (h : ∀ a ∈ F, 0 ≤ a.2) :
    ∀ i, 0 ≤ project F i := by
  induction F with
  | nil => exact fun _ => le_rfl
  | cons a F ih =>
    rcases a with ⟨p,w⟩
    intro i
    have hw := h (p,w) (by simp)
    have hF := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) i
    change 0 ≤ (if i = label p.src p.dst then w else 0) + project F i
    split <;> linarith

private theorem project_load (F : Stock network) (h : ∀ a ∈ F, 0 ≤ a.2) (e : E) :
    rowLoad (project F) e ≤ load F e := by
  induction F with
  | nil => simp [rowLoad,sumAt,project,load]
  | cons a F ih =>
    rcases a with ⟨p,w⟩
    have hw := h (p,w) (by simp)
    have old := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change sumAt (row e) (project F) ≤ load F e at old
    change 0 ≤ w at hw
    change sumAt (row e) (bump _ w (project F)) ≤
      (if p.uses e then w else 0) + load F e
    rw [sum_bump]
    by_cases hm : label p.src p.dst ∈ row e
    · simp only [hm,if_true,uses_of_mem p e hm]
      exact add_le_add_left old _
    · simp only [hm,if_false,zero_add]
      cases huse : p.uses e <;> simp [huse] <;> linarith

private theorem project_value (F : Stock network) : reward (project F) = value F := by
  induction F with
  | nil => simp [reward,project,value,sumAt]
  | cons a F ih =>
    rcases a with ⟨p,w⟩
    have price : (if label p.src p.dst ∈ same then 2 else 0) +
      (if label p.src p.dst ∈ cross then 1 else 0) = dist p.src p.dst :=
      (by decide : ∀ s t : T, s ≠ t →
        (if label s t ∈ same then 2 else 0) +
        (if label s t ∈ cross then 1 else 0) = dist s t) _ _ p.distinct
    change reward (bump _ w (project F)) = (dist p.src p.dst : ℝ) * w + value F
    rw [← ih]
    unfold reward
    rw [sum_bump,sum_bump]
    by_cases hs : label p.src p.dst ∈ same <;>
      by_cases hc : label p.src p.dst ∈ cross <;>
      simp [hs,hc] at price ⊢ <;> rw [← price] <;> norm_num <;> ring

private theorem project_grid (F : Stock network) {k : ℕ} (h : OnGrid k F) (i : P) :
    ∃ z : ℕ, (k : ℝ) * project F i = z := by
  induction F with
  | nil => exact ⟨0, by simp [project]⟩
  | cons a F ih =>
    rcases a with ⟨p,w⟩
    obtain ⟨z,hz⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    obtain ⟨u,hu⟩ := h (p,w) (by simp)
    change (k:ℝ) * w = (u:ℝ) at hu
    change ∃ z : ℕ, (k : ℝ) * ((if i = label p.src p.dst then w else 0) + project F i) = z
    by_cases eq : i = label p.src p.dst
    · exact ⟨u+z, by rw [if_pos eq,mul_add,hu,hz,Nat.cast_add]⟩
    · exact ⟨z, by simpa [eq] using hz⟩


private theorem sumAt_list (l : List P) (hl : l.Nodup) (x : Weights) :
    sumAt l x = (l.map x).sum := by
  induction l with
  | nil => simp [sumAt]
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha,hl⟩
    have hn : a ∉ l.toFinset := by simpa using ha
    simpa [sumAt,hn] using congrArg (fun z : ℝ => x a + z) (ih hl)

private theorem load_formula (x : Weights) (e : E) :
    rowLoad x e = match e.val with
    | 0 => x 0 + x 1 + x 6 + x 9 + x 10
    | 1 => x 0 + x 2 + x 7 + x 11 + x 12
    | 2 => x 1 + x 2 + x 8 + x 13 + x 14
    | 3 => x 3 + x 4 + x 6 + x 11 + x 13
    | 4 => x 3 + x 5 + x 7 + x 9 + x 14
    | 5 => x 4 + x 5 + x 8 + x 10 + x 12
    | 6 => x 0 + x 1 + x 3 + x 4 + x 9 + x 10 + x 11 + x 13
    | 7 => x 0 + x 2 + x 3 + x 5 + x 9 + x 11 + x 12 + x 14
    | _ => x 1 + x 2 + x 4 + x 5 + x 10 + x 12 + x 13 + x 14 := by
  rw [rowLoad, sumAt_list _ ((by decide : ∀ e : E, (row e).Nodup) e)]
  fin_cases e <;> simp [row] <;> ring

private theorem reward_formula (x : Weights) :
    reward x = 2 * (x 0 + x 1 + x 2 + x 3 + x 4 + x 5) +
      (x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14) := by
  rw [reward, sumAt_list same (by decide), sumAt_list cross (by decide)]
  simp [same,cross]
  ring

/-- The physical primal optimum: six same-part paths at capacity/4 and three
local cross paths at capacity/2. -/
noncomputable def candidate (c : ℕ) : Stock network :=
  [(path 0, (c:ℝ)/4),
   (path 1, (c:ℝ)/4),
   (path 2, (c:ℝ)/4),
   (path 3, (c:ℝ)/4),
   (path 4, (c:ℝ)/4),
   (path 5, (c:ℝ)/4),
   (path 6, (c:ℝ)/2),
   (path 7, (c:ℝ)/2),
   (path 8, (c:ℝ)/2)]

private theorem candidate_value (c : ℕ) :
    value (candidate c) = 9 * (c:ℝ) / 2 := by
  have price : ∀ i : P, dist (path i).src (path i).dst = if i.val < 6 then 2 else 1 := by decide
  simp (config := {decide := true}) [candidate,value,price]
  ring

private theorem candidate_load (c : ℕ) (e : E) : load (candidate c) e = c := by
  have cert : ∀ (i : P) (e : E), (path i).uses e = decide (i ∈ row e) := by decide
  fin_cases e <;> simp (config := {decide := true}) [candidate,load,cert,row] <;> ring

private theorem candidate_feasible (c : ℕ) : Feasible network (fun _ => c) (candidate c) := by
  constructor
  · intro a ha
    simp only [candidate,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> positivity
  · intro e
    exact (candidate_load c e).le

/-- Summing the nine unit-price edge loads counts the doubled objective plus
twice the six nonlocal cross weights. -/
private theorem balance (x : Weights) :
    rowLoad x 0 + rowLoad x 1 + rowLoad x 2 + rowLoad x 3 + rowLoad x 4 + rowLoad x 5 + rowLoad x 6 + rowLoad x 7 + rowLoad x 8 =
      2 * reward x + 2 * (x 9 + x 10 + x 11 + x 12 + x 13 + x 14) := by
  simp only [load_formula,reward_formula]
  ring

private theorem opt_ceiling (c : ℕ) {F : Stock network}
    (hf : Feasible network (fun _ => c) F) : value F ≤ 9 * (c:ℝ) / 2 := by
  let x := project F
  have cap (e : E) : rowLoad x e ≤ c := (project_load F hf.1 e).trans (hf.2 e)
  have nn (i : P) : 0 ≤ x i := project_nonneg F hf.1 i
  rw [← project_value]
  change reward x ≤ _
  linarith only [balance x,cap 0,cap 1,cap 2,cap 3,cap 4,cap 5,cap 6,cap 7,cap 8,nn 9,nn 10,nn 11,nn 12,nn 13,nn 14]

theorem candidate_optimal (c : ℕ) : Optimal network (fun _ => c) (candidate c) :=
  ⟨candidate_feasible c, fun _ hf => (opt_ceiling c hf).trans_eq (candidate_value c).symm⟩

/-- Total weight of one unordered terminal pair in the order given by
`tips`, aggregated over both orientations and all records. -/
noncomputable def pairWeight (F : Stock network) (i : P) : ℝ := project F i

/-- At every real optimum, all six same-part pairs have weight c/4, each
local cross pair has weight c/2 and each nonlocal cross pair has weight zero. -/
theorem optimal_pair_weight (c : ℕ) {F : Stock network}
    (hf : Optimal network (fun _ => c) F) (i : P) :
    4 * pairWeight F i = if i.val < 6 then (c:ℝ) else if i.val < 9 then 2*c else 0 := by
  let x := project F
  have cap (e : E) : rowLoad x e ≤ c := (project_load F hf.1.1 e).trans (hf.1.2 e)
  have nn (i : P) : 0 ≤ x i := project_nonneg F hf.1.1 i
  have optimal := hf.2 _ (candidate_feasible c)
  rw [candidate_value, ← project_value] at optimal
  change 9 * (c:ℝ) / 2 ≤ reward x at optimal
  have nofar : x 9 + x 10 + x 11 + x 12 + x 13 + x 14 = 0 := by
    linarith only [balance x, optimal,cap 0,cap 1,cap 2,cap 3,cap 4,cap 5,cap 6,cap 7,cap 8,nn 9,nn 10,nn 11,nn 12,nn 13,nn 14]
  have sat : rowLoad x 0 = c ∧
      rowLoad x 1 = c ∧
      rowLoad x 2 = c ∧
      rowLoad x 3 = c ∧
      rowLoad x 4 = c ∧
      rowLoad x 5 = c ∧
      rowLoad x 6 = c ∧
      rowLoad x 7 = c ∧
      rowLoad x 8 = c := by
    repeat' apply And.intro
    all_goals linarith only [balance x, optimal,nofar,cap 0,cap 1,cap 2,cap 3,cap 4,cap 5,cap 6,cap 7,cap 8]
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := sat
  have far : x 9 = 0 ∧ x 10 = 0 ∧ x 11 = 0 ∧ x 12 = 0 ∧ x 13 = 0 ∧ x 14 = 0 := by
    repeat' apply And.intro
    all_goals linarith only [nofar,nn 9,nn 10,nn 11,nn 12,nn 13,nn 14]
  obtain ⟨z9,z10,z11,z12,z13,z14⟩ := far
  simp only [load_formula] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  change 4 * x i = _
  have labels : ∀ i : P, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by decide
  rcases labels i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [if_true,if_false]
  all_goals linarith only [e0,e1,e2,e3,e4,e5,e6,e7,e8,z9,z10,z11,z12,z13,z14]

/-- Divisibility is forced by the aggregate weight of the a0--a1 commodity;
splitting it into arbitrarily many records cannot evade the obstruction. -/
theorem grid_divisibility {c k : ℕ} (h : GridOpt network (fun _ => c) k) :
    4 ∣ k*c := by
  obtain ⟨F,ho,hg⟩ := h
  obtain ⟨z,hz⟩ := project_grid F hg 0
  have hx := optimal_pair_weight c ho 0
  change 4 * project F 0 = (c:ℝ) at hx
  refine ⟨z, ?_⟩
  have he : (k:ℝ) * (c:ℝ) = 4*(z:ℝ) := by
    rw [← hx,← hz]
    ring
  exact_mod_cast he

/-- Complete grid spectrum of this physical network at uniform capacity c. -/
theorem gridOpt_iff (c k : ℕ) : GridOpt network (fun _ => c) k ↔ 4 ∣ k*c := by
  refine ⟨grid_divisibility, ?_⟩
  rintro ⟨z,hz⟩
  have eq : (k:ℝ) * (c:ℝ) = 4 * (z:ℝ) := by exact_mod_cast hz
  have q : (k:ℝ) * ((c:ℝ)/4) = z := by linarith only [eq]
  have h : (k:ℝ) * ((c:ℝ)/2) = ((2*z:ℕ):ℝ) := by
    push_cast
    linarith only [eq]
  refine ⟨candidate c, candidate_optimal c, ?_⟩
  intro a ha
  simp only [candidate,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨z,q⟩ | exact ⟨2*z,h⟩

theorem general_lower (k : ℕ) (h : GeneralBound 3 3 k) : 4 ∣ k := by
  simpa using grid_divisibility (c := 1) (h network (fun _ => 1))

theorem euler_lower (k : ℕ) (h : EulerBound 3 3 k) : 2 ∣ k := by
  have eu : InnerEuler network (fun _ => 2) :=
    innerEuler_doubleCapacity (G := network) (fun _ => 1)
  have hd := grid_divisibility (c := 2) (h network (fun _ => 2) eu)
  obtain ⟨z,hz⟩ := hd
  exact ⟨z, by omega⟩

end Multiflow.DoubleClique.NineEdge
