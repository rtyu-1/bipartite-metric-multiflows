import Multiflow.Center.Configuration.DoubleCliqueCenterSplitInvoice

/-! Aggregate all physical route invoices, with arbitrary endpoint labels
and masses, into one simultaneous bound on the three child prices. -/
namespace Multiflow.DoubleClique.Island.CenterSplit
noncomputable section
open scoped Classical
open SplitMetric
open Multiflow.SplitLoss.Physical (left right)
open private weightedLength interchange from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} {G : Network n m}

local instance : Nonempty (Site n m) := ⟨.center⟩

def bill (F : Stock G) (k : Route G → ℝ) :=
  (F.map fun x => x.2 * k x.1).sum

theorem bill_mono {F : Stock G} (pos : ∀ x ∈ F, 0 ≤ x.2) {a b : Route G → ℝ}
    (h : ∀ p, a p ≤ b p) : bill F a ≤ bill F b := by
  induction F with
  | nil => exact le_rfl
  | cons t l ih =>
    rcases t with ⟨p,w⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (h p) (pos (p,w) (.head _))) (ih (fun x hx => pos _ (.tail _ hx)))

theorem bill_add (F : Stock G) (a b : Route G → ℝ) :
    bill F (fun p => a p + b p) = bill F a + bill F b := by
  simp [bill,mul_add,List.sum_map_add]

theorem bill_mul (F : Stock G) (a : Route G → ℝ) (k : ℝ) :
    bill F (fun p => a p*k) = bill F a * k := by
  induction F with
  | nil => simp [bill]
  | cons t l ih =>
    rcases t with ⟨p,w⟩
    change w*(a p*k) + bill l (fun q => a q*k) = (w*a p + bill l a)*k
    rw [ih]; ring

theorem bill_const (F : Stock G) (k : ℝ) : bill F (fun _ => k) = (F.map Prod.snd).sum * k := by
  induction F with
  | nil => simp [bill]
  | cons t l ih => rcases t with ⟨p,w⟩; change w*k + bill l (fun _ => k) = (w + (l.map Prod.snd).sum)*k; rw [ih]; ring

private def flag (k : Fin 6) (t : Option (Ticket n m)) : ℝ :=
  if t.map Prod.fst = some k then 1 else 0

private def triple (i : Fin 4) : Fin 6 × Fin 6 × Fin 6 :=
  match i with | 0 => (0,2,4) | 1 => (0,3,5) | 2 => (1,2,5) | _ => (1,3,4)

private theorem flags (t : Option (Ticket n m)) (i : Fin 4) :
    flag (triple i).1 t + flag (triple i).2.1 t + flag (triple i).2.2 t = if Uses t i then 1 else 0 := by
  cases t with
  | none => simp [flag,Uses]
  | some z =>
    rcases z with ⟨s,p⟩
    have h : ∀ (k : Fin 6) (j : Fin 4), flag (triple j).1 (some (k,p)) +
      flag (triple j).2.1 (some (k,p)) + flag (triple j).2.2 (some (k,p)) =
        if Uses (some (k,p)) j then 1 else 0 := by
      clear s i
      revert p
      suffices hc : ∀ (k : Fin 6) (i : Fin 4),
        ((if k = (triple i).1 then 1 else 0 : Nat) + (if k = (triple i).2.1 then 1 else 0) +
         (if k = (triple i).2.2 then 1 else 0)) = if i == left k || i == right k then 1 else 0 by
        intro p k i
        simpa only [flag,Uses,Option.map,Option.some.injEq,Nat.cast_add,Nat.cast_ite,
          Nat.cast_one,Nat.cast_zero] using congrArg (fun n : Nat => (n:ℝ)) (hc k i)
      decide +kernel
    exact h s i

private def measured (F : Stock G) (pick : Route G → Option (Ticket n m)) : Multiflow.SplitLoss.Amount :=
  let w := fun k => bill F (fun p => flag k (pick p))
  ⟨w 0,w 1,w 2,w 3,w 4,w 5⟩

theorem load_flag (F : Stock G) (e : Fin G.nE) :
    bill F (fun p => if p.uses e then 1 else 0) = load F e := by
  induction F with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,w⟩
    change w*(if p.uses e then 1 else 0) + bill xs (fun q => if q.uses e then 1 else 0) = (if p.uses e then w else 0)+load xs e
    cases p.uses e <;> simp [ih]

private theorem measured_fits (port : Fin 4 → Fin G.nE) (F : Stock G) (pos : ∀ x ∈ F, 0 ≤ x.2)
    (u : ℝ) (ports : ∀ i, load F (port i) ≤ u)
    (pick : Route G → Option (Ticket n m)) (pick_ok : ∀ p i, Uses (pick p) i = true → p.uses (port i) = true) :
    Multiflow.SplitLoss.Nonnegative (measured F pick) ∧ Multiflow.SplitLoss.Fits (measured F pick) u := by
  let w := fun k => bill F (fun p => flag k (pick p))
  have nn (k) : 0 ≤ w k := by
    have bound := bill_mono pos (a := fun _ => 0) (b := fun p => flag k (pick p)) (fun p => by change 0 ≤ (if _ then 1 else 0 : ℝ); split <;> norm_num)
    simpa only [bill_const,mul_zero] using bound
  have by_port (i : Fin 4) : w (triple i).1 + w (triple i).2.1 + w (triple i).2.2 ≤ u := by
    have hv (p : Route G) : flag (triple i).1 (pick p)+flag (triple i).2.1 (pick p)+flag (triple i).2.2 (pick p)
        ≤ (if p.uses (port i) then 1 else 0 : ℝ) := by
      rw [flags]; cases h : Uses (pick p) i with
      | true => simp [pick_ok p i h]
      | false => cases p.uses (port i) <;> norm_num
    have h := bill_mono pos hv
    simp only [bill_add,load_flag] at h
    exact h.trans (ports i)
  exact ⟨⟨nn 0,nn 1,nn 2,nn 3,nn 4,nn 5⟩,by_port 0,by_port 1,by_port 2,by_port 3⟩

private theorem split_term (f g h : Labels n m) (F : Stock G) (pick : Route G → Option (Ticket n m))
    (pos : ∀ x ∈ F, 0 ≤ x.2) (u : ℝ) (hn : Multiflow.SplitLoss.Nonnegative (measured F pick)) (fit : Multiflow.SplitLoss.Fits (measured F pick) u) :
    bill F (fun p => credit f (pick p) + credit g (pick p) + credit h (pick p)) ≤ u * limit f g h := by
  have maxPair (i j : Fin 4) : ∃ t, ∀ s, deficit f g h i j s ≤ deficit f g h i j t := by
    obtain ⟨t,_,hh⟩ := Finset.exists_max_image Finset.univ (deficit f g h i j) Finset.univ_nonempty
    exact ⟨t,fun s => hh s (Finset.mem_univ _)⟩
  choose t ht using maxPair
  let ends : Ends n m := ⟨t 0 1,t 2 3,t 0 2,t 1 3,t 0 3,t 1 2⟩
  let c := coefficients f g h ends
  let unitValue (s : Option (Ticket n m)) :=
    flag 0 s*c.a + flag 1 s*c.A + flag 2 s*c.b + flag 3 s*c.B + flag 4 s*c.c + flag 5 s*c.C
  have per (s) : credit f s + credit g s + credit h s ≤ unitValue s := by
    cases s with
    | none => simp [unitValue,flag,credit]
    | some entry =>
      obtain ⟨k,a,b⟩ := entry
      have hk := ht (left k) (right k) (a,b)
      fin_cases k <;> simp [credit,flag,unitValue,c,coefficients,ends,left,right,deficit] at hk ⊢ <;> linarith only [hk]
  have bound := bill_mono pos (fun p => per (pick p))
  simp only [unitValue,bill_add,bill_mul] at bound
  have main := turn_price_bound f g h ends (measured F pick) u hn fit
  simpa only [bill_add] using bound.trans main

/-- Summed local prices for any ticket assignment charged to four
actual edge IDs. The edge budget may be fractional. -/
theorem credits_le (edge : Fin 4 → Fin G.nE) (F : Stock G) (pos : ∀ x ∈ F, 0 ≤ x.2)
    (u : ℝ) (ports : ∀ i, load F (edge i) ≤ u)
    (pick : Route G → Option (Ticket n m)) (uses : ∀ p i, Uses (pick p) i = true → p.uses (edge i) = true)
    (f g h : Labels n m) :
    bill F (fun p => credit f (pick p) + credit g (pick p) + credit h (pick p)) ≤ u * limit f g h := by
  obtain ⟨nn,fit⟩ := measured_fits edge F pos u ports pick uses
  exact split_term f g h F pick pos u nn fit

private theorem bill_reward (F : Stock G) :
    bill F (fun p => 2*(dist p.src p.dst : ℝ)) = 2*value F := by
  unfold bill value
  induction F with
  | nil => simp
  | cons z F ih => simp only [List.map_cons,List.sum_cons,mul_add]; rw [ih]; ring

theorem raw_three_split_real (P : Ports G) (c : Fin G.nE → ℝ)
    (all : ∀ e w, G.Joins e P.center w → e ∈ Set.range P.edge)
    (inner : ∀ t, G.terminal t ≠ P.center)
    (F : Stock G) (pos : ∀ z ∈ F, 0 ≤ z.2) (cap : ∀ e, load F e ≤ c e)
    (u : ℝ) (ports : ∀ i, load F (P.edge i) ≤ u)
    (f g h : Fin G.nV → Site n m)
    (pf : ∀ t, f (G.terminal t) = natural t)
    (pg : ∀ t, g (G.terminal t) = natural t)
    (ph : ∀ t, h (G.terminal t) = natural t) :
    6 * value F ≤
      (∑ e, c e * toll P f e) + (∑ e, c e * toll P g e) +
      (∑ e, c e * toll P h e) +
      u * limit (fun i => f (P.neighbor i)) (fun i => g (P.neighbor i)) (fun i => h (P.neighbor i)) := by
  choose pick ok using invoice_exists P all inner
  have pay (k) (pk : ∀ t, k (G.terminal t) = natural t) := bill_mono pos (fun p => (ok p).2 k pk)
  have fd := pay f pf
  have gd := pay g pg
  have hd := pay h ph
  simp only [bill_reward,bill_add] at fd gd hd
  have sl := credits_le P.edge F pos u ports pick (fun p => (ok p).1)
    (fun i => f (P.neighbor i)) (fun i => g (P.neighbor i)) (fun i => h (P.neighbor i))
  have paid (k : Fin G.nV → Site n m) : bill F (exteriorLength P k) ≤ ∑ e, c e*toll P k e := by
    have report : bill F (exteriorLength P k) = weightedLength (toll P k) F := by
      unfold bill weightedLength
      congr 1
      apply List.map_congr_left
      intro z _
      rw [pathLength_eq_steps]
      simp [exteriorLength,List.map_map,Function.comp_def,mul_comm]
    rw [report,interchange]
    apply Finset.sum_le_sum
    intro e _
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right (cap e)
    unfold toll
    split <;> first | exact le_rfl | exact Nat.cast_nonneg _
  simp only [bill_add] at sl
  linarith only [fd,gd,hd,sl,paid f,paid g,paid h]

theorem raw_three_split_loss (P : Ports G) (c : Fin G.nE → ℕ)
    (all : ∀ e w, G.Joins e P.center w → e ∈ Set.range P.edge)
    (inner : ∀ t, G.terminal t ≠ P.center)
    (F : Stock G) (pos : ∀ z ∈ F, 0 ≤ z.2) (cap : ∀ e, load F e ≤ (c e : ℝ))
    (u : ℝ) (ports : ∀ i, load F (P.edge i) ≤ u)
    (f g h : Fin G.nV → Site n m)
    (pf : ∀ t, f (G.terminal t) = natural t)
    (pg : ∀ t, g (G.terminal t) = natural t)
    (ph : ∀ t, h (G.terminal t) = natural t) :
    6 * value F ≤
      (∑ e, (c e : ℝ) * toll P f e) + (∑ e, (c e : ℝ) * toll P g e) +
      (∑ e, (c e : ℝ) * toll P h e) +
      u * limit (fun i => f (P.neighbor i)) (fun i => g (P.neighbor i)) (fun i => h (P.neighbor i)) :=
  raw_three_split_real P (fun e => (c e : ℝ)) all inner F pos cap u ports f g h pf pg ph

end
end Multiflow.DoubleClique.Island.CenterSplit
