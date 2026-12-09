import Multiflow.Model.TerminalMetrics.DoubleCliquePadding
import Multiflow.Results.Fractionality.DoubleCliqueSmallWitness
import Mathlib.Tactic.FinCases

/-! The five-edge unit bridge for the exceptional small size (2,2).
Each unordered endpoint pair is a column. The five edge cuts certify its
required physical edge loads for arbitrary route stocks. -/

namespace Multiflow.DoubleClique.SmallBridge

abbrev T := Terminal 2 2
abbrev V := Fin 6
abbrev E := Fin 5
abbrev P := Fin 6

private def site : T → V
  | .inl i => ⟨2*i.val, by omega⟩
  | .inr i => ⟨2*i.val+1, by omega⟩

private def ends (e : E) : V × V :=
  if e.val < 4 then (⟨e.val, by omega⟩, if e.val < 2 then 4 else 5)
  else (4,5)

abbrev network : Network 2 2 where
  nV := 6
  nE := 5
  edge := ends
  terminal := site
  terminal_injective := by
    intro s t
    exact (by decide : ∀ s t : T, site s = site t → s = t) s t

private def col (s t : T) : P :=
  match min (site s).val (site t).val, max (site s).val (site t).val with
  | 0,1 => 0 | 2,3 => 1 | 0,2 => 2 | 1,3 => 3 | 0,3 => 4 | _,_ => 5

private def tips (i : P) : T × T :=
  match i.val with
  | 0 => (.inl 0, .inr 0) | 1 => (.inl 1, .inr 1)
  | 2 => (.inl 0, .inl 1) | 3 => (.inr 0, .inr 1)
  | 4 => (.inl 0, .inr 1) | _ => (.inr 0, .inl 1)

private def steps (i : P) : List (E × V) :=
  match i.val with
  | 0 => [(0,4),(1,1)] | 1 => [(2,5),(3,3)]
  | 2 => [(0,4),(4,5),(2,2)] | 3 => [(1,4),(4,5),(3,3)]
  | 4 => [(0,4),(4,5),(3,3)] | _ => [(1,4),(4,5),(2,2)]

private def path (i : P) : Route network where
  src := (tips i).1
  dst := (tips i).2
  distinct := (by decide : ∀ i : P, (tips i).1 ≠ (tips i).2) i
  steps := steps i
  walksTo := by
    fin_cases i <;>
      simp [network, tips, steps, site, Network.WalksTo, Network.Joins, ends] <;> decide
  simple := (by decide : ∀ i : P, (site (tips i).1 :: (steps i).map Prod.snd).Nodup) i
  interior := (by decide : ∀ (i : P) (v : V), v ∈ ((steps i).map Prod.snd).dropLast →
    ∀ t : T, v ≠ site t) i

private def cut (e : E) (v : V) : Bool :=
  if e.val < 4 then decide (v.val = e.val) else decide (v.val < 2 ∨ v.val = 4)

private def inc (e : E) (i : P) : Bool :=
  cut e (site (tips i).1) != cut e (site (tips i).2)

private theorem crosses (e : E) (u v : V) (xs : List (E × V)) (h : network.WalksTo u xs v)
    (hd : cut e u ≠ cut e v) : e ∈ xs.map Prod.fst := by
  induction xs generalizing u with
  | nil => change u = v at h; subst v; exact (hd rfl).elim
  | cons a xs ih =>
    rcases a with ⟨f,w⟩
    obtain ⟨hj,ht⟩ := h
    by_cases hsame : cut e u = cut e w
    · exact List.mem_cons.mpr (Or.inr (ih w ht (fun h => hd (hsame.trans h))))
    · have ht := (by decide : ∀ (e f : E) (u w : V),
        ends f = (u,w) ∨ ends f = (w,u) → cut e u ≠ cut e w → e = f) e f u w hj hsame
      exact List.mem_cons.mpr (Or.inl ht)

private theorem uses (r : Route network) (e : E) (h : inc e (col r.src r.dst) = true) :
    r.uses e = true := by
  have cert := (by decide : ∀ (s t : T) (e : E), s ≠ t → inc e (col s t) = true →
    cut e (site s) ≠ cut e (site t)) r.src r.dst e r.distinct h
  exact List.contains_iff_mem.mpr (crosses e _ _ _ r.walksTo cert)

private noncomputable def projected (F : Stock network) (i : P) : ℝ :=
  (F.map fun a => if i = col a.1.src a.1.dst then a.2 else 0).sum

private def row (e : E) (x : P → ℝ) : ℝ :=
  match e.val with
  | 0 => x 0 + x 2 + x 4 | 1 => x 0 + x 3 + x 5
  | 2 => x 1 + x 2 + x 5 | 3 => x 1 + x 3 + x 4
  | _ => x 2 + x 3 + x 4 + x 5

private noncomputable def stockLP (F : Stock network) : SmallWitness.Bridge :=
  ⟨projected F 0,projected F 1,projected F 2,projected F 3,projected F 4,projected F 5⟩

private theorem row_bump (e : E) (i : P) (w : ℝ) (x : P → ℝ) :
    row e (fun j => (if j = i then w else 0) + x j) = (if inc e i then w else 0) + row e x := by
  fin_cases e <;> fin_cases i <;> simp +decide [row,inc,cut,site,tips] <;> ring

private theorem load_bound (F : Stock network) (hn : ∀ a ∈ F, 0 ≤ a.2) (e : E) :
    row e (projected F) ≤ load F e := by
  induction F with
  | nil => fin_cases e <;> simp [row,projected,load]
  | cons a F ih =>
    obtain ⟨r,w⟩ := a
    have hw := hn (r,w) (by simp)
    change 0 ≤ w at hw
    have hh := ih (fun b hb => hn b (List.mem_cons_of_mem _ hb))
    change row e (fun j => (if j = col r.src r.dst then w else 0) + projected F j) ≤
      (if r.uses e then w else 0) + load F e
    rw [row_bump]
    cases hb : inc e (col r.src r.dst) with
    | true => simpa [hb, uses r e hb] using hh
    | false => cases hu : r.uses e <;> simp [hb,hu] <;> linarith

private theorem physical_feasible (F : Stock network) (hf : Feasible network (fun _ => 1) F) :
    (stockLP F).Feasible := by
  have nonneg (H : Stock network) (h : ∀ a ∈ H, 0 ≤ a.2) (i : P) : 0 ≤ projected H i := by
    induction H with
    | nil => simp [projected]
    | cons a H ih =>
      change 0 ≤ (if i = col a.1.src a.1.dst then a.2 else 0) + projected H i
      apply add_nonneg _ (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
      split <;> first | exact h a (by simp) | exact le_rfl
  have nn := nonneg F hf.1
  have hc (e : E) : row e (projected F) ≤ 1 :=
    (load_bound F hf.1 e).trans (by simpa using hf.2 e)
  exact ⟨nn 0,nn 1,nn 2,nn 3,nn 4,nn 5,hc 0,hc 1,hc 2,hc 3,hc 4⟩

private theorem physical_reward (F : Stock network) : (stockLP F).reward = value F := by
  induction F with
  | nil => simp [stockLP,SmallWitness.Bridge.reward,projected,value]
  | cons a F ih =>
    obtain ⟨r,w⟩ := a
    have hp : dist r.src r.dst = if col r.src r.dst = 2 ∨ col r.src r.dst = 3 then 2 else 1 :=
      (by decide : ∀ s t : T, s ≠ t → dist s t = if col s t = 2 ∨ col s t = 3 then 2 else 1)
        _ _ r.distinct
    simp only [stockLP,SmallWitness.Bridge.reward,projected,List.map_cons,List.sum_cons] at ih ⊢
    change _ = (dist r.src r.dst : ℝ)*w + value F
    rw [hp,← ih]
    generalize col r.src r.dst = i
    fin_cases i <;> simp +decide <;> ring

private theorem projected_grid (F : Stock network) (k : ℕ) (hg : OnGrid k F) (i : P) :
    ∃ z : ℕ, (k:ℝ) * projected F i = z := by
  induction F with
  | nil => exact ⟨0, by simp [projected]⟩
  | cons a F ih =>
    obtain ⟨r,w⟩ := a
    obtain ⟨s,hs⟩ := ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    obtain ⟨z,hz⟩ := hg (r,w) (by simp)
    change (k:ℝ) * w = z at hz
    change ∃ j : ℕ, (k:ℝ)*((if i = col r.src r.dst then w else 0) + projected F i) = j
    by_cases he : i = col r.src r.dst
    · exact ⟨z+s, by rw [if_pos he,mul_add,hz,hs,Nat.cast_add]⟩
    · exact ⟨s, by simp [he,hs]⟩

private noncomputable def candidate : Stock network :=
  [(path 0,1/2),(path 1,1/2),(path 2,1/2),(path 3,1/2)]

private theorem candidate_value : value candidate = 3 := by
  have h : ∀ i : P, dist (path i).src (path i).dst = if i = 2 ∨ i = 3 then 2 else 1 := by decide
  simp +decide [candidate,value,h]
  norm_num

private theorem candidate_feasible : Feasible network (fun _ => 1) candidate := by
  constructor
  · intro a ha
    simp only [candidate,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> norm_num
  · intro e
    change Fin 5 at e
    have cert : ∀ (i : P) (e : E), (path i).uses e = inc e i := by decide
    fin_cases e <;> norm_num [candidate,load,cert,inc,cut,site,tips]

theorem candidate_optimal : Optimal network (fun _ => 1) candidate := by
  refine ⟨candidate_feasible, fun F hf => ?_⟩
  rw [← physical_reward, candidate_value]
  exact SmallWitness.Bridge.value_le (physical_feasible F hf)

theorem general_lower {k : ℕ} (h : GeneralBound 2 2 k) : 2 ∣ k := by
  obtain ⟨F,ho,hg⟩ := h network (fun _ => 1)
  obtain ⟨s,hs⟩ := projected_grid F k hg 0
  have hl := ho.2 candidate candidate_feasible
  rw [candidate_value, ← physical_reward] at hl
  exact SmallWitness.Bridge.even_denominator (physical_feasible F ho.1) hl hs

end Multiflow.DoubleClique.SmallBridge
