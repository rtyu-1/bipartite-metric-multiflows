import Multiflow.Model.Networks.DirectEdge
import Multiflow.Model.Networks.Components

/-! Positive supply edges between two true terminals, including terminal loops,
are excluded by enlarged-class minimality. -/
namespace Multiflow.Minimum
open Finset SaturatedTerminals UnitSplit

private theorem nonLoop_step {G : Instance} {a z : Fin G.nV} (es : List (Fin G.nE × Fin G.nV))
    (w : G.WalksTo a es z) (nd : (a :: es.map Prod.snd).Nodup) {e : Fin G.nE} (he : e ∈ es.map Prod.fst) :
    (G.edge e).1 ≠ (G.edge e).2 := by
  induction es generalizing a with
  | nil => simp at he
  | cons ew es ih =>
    rcases ew with ⟨j,b⟩
    rcases List.mem_cons.mp he with rfl | he
    · have ne : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
      rcases w.1 with hj | hj <;> simp [hj,ne,Ne.symm ne]
    · exact ih w.2 (List.nodup_cons.mp nd).2 he

theorem zero_loop_load {G : Instance} (F : RealStock G) (e : Fin G.nE)
    (eq : (G.edge e).1 = (G.edge e).2) : F.load e = 0 := by
  induction F with
  | nil => rfl
  | cons x xs ih =>
    have no : ¬ x.1.uses e = true := fun h => nonLoop_step _ x.1.walksTo x.1.simple (List.contains_iff_mem.mp h) eq
    change (if x.1.uses e then x.2 else 0) + RealStock.load xs e = 0
    simp [no,ih]

private theorem direct_strict {G : Instance} (e : Fin G.nE) (k : Commodity)
    (lt : (∑ f, (withoutDirect G e k).capacity f) < ∑ f, G.capacity f) :
    key (withoutDirect G e k) < key G := by
  let H := withoutDirect G e k
  have ls : ordinaryCapacity H (ordinary H) ≤ ordinaryCapacity G (ordinary G) := by
    change ((List.finRange G.nE).map (fun f => if ordinary G (G.edge f).1 && ordinary G (G.edge f).2 then
      (if f = e then 0 else G.capacity f) else 0)).sum ≤ _
    change _ ≤ ((List.finRange G.nE).map (fun f => if ordinary G (G.edge f).1 && ordinary G (G.edge f).2 then G.capacity f else 0)).sum
    rw [← List.sum_toFinset _ (List.nodup_finRange _),← List.sum_toFinset _ (List.nodup_finRange _)]
    apply sum_le_sum; intro f _; split <;> simp_all
    split <;> omega
  have smaller : physicalCapacity H < physicalCapacity G := by
    change ((List.finRange G.nE).map H.capacity).sum < ((List.finRange G.nE).map G.capacity).sum
    simpa only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using lt
  rcases lt_or_eq_of_le ls with h | h
  · exact Prod.Lex.left _ _ h
  · change toLex (ordinaryCapacity H (ordinary H), _) < toLex (ordinaryCapacity G (ordinary G), _)
    rw [h]; exact Prod.Lex.right _ (Prod.Lex.left _ _ smaller)

private theorem noCommodityDirect {G : Instance} (h : Minimal G) (e : Fin G.nE) (k : Commodity)
    (edge : G.Joins e (G.source k) (G.target k)) (pos : 0 < G.capacity e) : False := by
  obtain ⟨⟨norm,integral,euler,real,no⟩,minimal⟩ := h
  have sat (i j) : 2 * G.supplyDegree (G.terminal i j) = G.demandDegree (G.terminal i j) := by
    have := norm.1 i j; have := integral (G.terminal i j); omega
  obtain ⟨di,ei,rf,lt,lift⟩ := direct_descent e k edge pos (sat _ _) (sat _ _) integral euler real
  have bd := (delete_direct_fractional e k edge (sat _ _) (sat _ _) real).1
  let H := withoutDirect G e k
  have normH : Normalized H := by
    constructor
    · intro i j
      obtain ⟨hs,hd⟩ := degree_deltas e k edge bd (G.terminal i j)
      have h0 := sat i j
      change (withoutDirect G e k).supplyDegree (G.terminal i j) = (withoutDirect G e k).demandDegree (G.terminal i j) / 2
      omega
    · intro v hv
      have hs := (degree_deltas e k edge bd v).1
      have h0 := norm.2 v hv
      change (withoutDirect G e k).supplyDegree v ≤ 4; omega
  exact minimal _ (direct_strict e k lt) ⟨normH,di,ei,rf,fun x => no (lift x)⟩

/-- At least one endpoint of every positive edge is ordinary in the actual
minimum. Includes both same-colour and cross-colour terminal edges and loops. -/
theorem no_direct_terminals {G : Instance} (h : Minimal G) (e : Fin G.nE) (pos : 0 < G.capacity e) :
    ¬(Components.Terminal G (G.edge e).1 ∧ Components.Terminal G (G.edge e).2) := by
  rintro ⟨⟨i,j,ha⟩,⟨i',j',hb⟩⟩
  obtain ⟨norm,integ,_,real,_⟩ := h.1
  have sat (i j) : 2 * G.supplyDegree (G.terminal i j) = G.demandDegree (G.terminal i j) := by
    have := norm.1 i j; have := integ (G.terminal i j); omega
  have edge : G.Joins e (G.terminal i j) (G.terminal i' j') := Or.inl (by rw [ha,hb])
  by_cases hh : G.terminal i j = G.terminal i' j'
  · obtain ⟨F,nn,q,l⟩ := real
    have full := (saturation_real _ (sat i j) F nn q l).1 e (meets_first edge)
    have zero := zero_loop_load F e (ha.symm.trans (hh.trans hb))
    rw [zero] at full; exact (by exact_mod_cast Nat.ne_of_gt pos : (G.capacity e : ℝ) ≠ 0) full.symm
  · have same := direct_same_colour hh edge (sat i j) (sat i' j') pos real
    subst i'
    have ids : j ≠ j' := fun eq => hh (eq ▸ rfl)
    have classify (u v : Fin 3) : u ≠ v → ∃ p : Pair, (p.left = u ∧ p.right = v) ∨ (p.left = v ∧ p.right = u) := by
      have list_choice : ∀ (u v : Fin 3), u ≠ v → [Pair.p01, .p02, .p12].any (fun p =>
          (p.left == u && p.right == v) || (p.left == v && p.right == u)) = true := by decide
      intro ne
      obtain ⟨p,_,hv⟩ := List.any_eq_true.mp (list_choice u v ne)
      exact ⟨p,by simpa using hv⟩
    obtain ⟨p,hp | hp⟩ := classify j j' ids
    · apply noCommodityDirect h e ⟨i,p⟩ _ pos
      simpa [Instance.source,Instance.target,hp.1,hp.2] using edge
    · apply noCommodityDirect h e ⟨i,p⟩ _ pos
      simpa [Instance.source,Instance.target,hp.1,hp.2,Instance.Joins,or_comm] using edge

end Multiflow.Minimum
