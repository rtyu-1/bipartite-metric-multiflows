import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueLaneClass
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueOptimalTightCone
import Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes

/-! A compact physical system on those oriented class arcs that are tight
for an optimal pinned label. All coordinates use actual supply edges. -/
namespace Multiflow.DoubleClique.CompactTightSystem
open Finset Island Island.EdgePriceQuery CapacityRays
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
variable {n m : ℕ} {G : Network n m}

abbrev Axis (n m : ℕ) := Fin (LaneClass.count n m)
abbrev V (G : Network n m) := Fin G.nV
abbrev E (G : Network n m) := Fin G.nE
abbrev Row (G : Network n m) := E G ⊕ (Axis n m × V G)
abbrev Arc (G : Network n m) := E G ⊕ E G
abbrev Col (G : Network n m) := E G ⊕ (Axis n m × Arc G)

private def tip (i : Axis n m) (s : Terminal n m) (p : Site n m) : ℤ :=
  2*LaneClass.score i s + siteDist (natural s) p

private def inhabitedRoots (hn : 0<n) : (univ : Finset (Terminal n m)).Nonempty :=
  ⟨.inl ⟨0,hn⟩,mem_univ _⟩

/-- Integer McShane extension on the doubled site metric. -/
def potential (hn : 0<n) (i : Axis n m) (p : Site n m) : ℤ :=
  univ.inf' (inhabitedRoots hn) fun s => tip i s p

theorem potential_pin (hn : 0<n) (i : Axis n m) (s : Terminal n m) :
    potential hn i (natural s) = 2*LaneClass.score i s := by
  apply le_antisymm
  · exact (inf'_le (fun t => tip i t (natural s)) (mem_univ s)).trans
      (by simp [tip,natural_self])
  · apply le_inf'
    intro t _
    have le := LaneClass.score_lipschitz i t s
    simp only [tip,natural_distance,Nat.cast_mul,Nat.cast_ofNat]
    linarith

theorem potential_lip (hn : 0<n) (i : Axis n m) (p q : Site n m) :
    potential hn i q - potential hn i p ≤ siteDist p q := by
  obtain ⟨s,_,hs⟩ := exists_mem_eq_inf' (s := (univ : Finset (Terminal n m))) (inhabitedRoots hn)
    (fun t => tip i t p)
  have hq := inf'_le (fun t => tip i t q) (mem_univ s)
  have tri : (siteDist (natural s) q : ℤ) ≤ (siteDist (natural s) p : ℤ) + siteDist p q := by
    exact_mod_cast siteDist_triangle (natural s) p q
  change potential hn i p = _ at hs
  change potential hn i q ≤ _ at hq
  dsimp only [tip] at hs hq
  omega

def edge (a : Arc G) : E G := a.elim id id
def tail (a : Arc G) : V G := a.elim (fun e => (G.edge e).1) (fun e => (G.edge e).2)
def head (a : Arc G) : V G := a.elim (fun e => (G.edge e).2) (fun e => (G.edge e).1)

def oriented (e : E G) (u : V G) : Arc G := if (G.edge e).1=u then .inl e else .inr e

private theorem ends (e : E G) (u v : V G) (j : G.Joins e u v) :
    edge (oriented e u) = e ∧ tail (oriented e u) = u ∧ head (oriented e u) = v := by
  rcases j with j|j
  · simp [oriented,tail,head,edge,j]
  · by_cases eq : v=u
    · subst v; simp [oriented,tail,head,edge,j]
    · simp [oriented,tail,head,edge,j,eq]

private def ordinary (v : V G) : Bool := decide (∀ t : Terminal n m, G.terminal t ≠ v)

def allowed (hn : 0<n) (f : Pinned G) (i : Axis n m) (a : Arc G) : Bool :=
  decide (potential hn i (f.val (head a))-potential hn i (f.val (tail a)) = edgeLength f (edge a))

private def incidence (a : Arc G) (v : V G) : ℤ :=
  (if head a = v then 1 else 0) - (if tail a = v then 1 else 0)

/-- Terminal balance rows vanish. A disabled arc or slack has a zero column. -/
def entry (hn : 0<n) (f : Pinned G) : Row G → Col G → ℤ
  | .inl e,.inl j => if edgeLength f j = 0 ∧ e = j then 1 else 0
  | .inr _,.inl _ => 0
  | .inl e,.inr (i,a) => if allowed hn f i a && decide (e=edge a) then 1 else 0
  | .inr (k,v),.inr (i,a) => if allowed hn f i a && ordinary v && decide (k=i) then incidence a v else 0

theorem entry_bound (hn : 0<n) (f : Pinned G) (i : Row G) (j : Col G) : |entry hn f i j| ≤ 1 := by
  cases i with
  | inl e => cases j <;> simp only [entry] <;> split <;> decide
  | inr kv =>
    obtain ⟨k,v⟩ := kv
    cases j with
    | inl _ => change |(0:ℤ)| ≤ 1; decide
    | inr ia => obtain ⟨i,a⟩ := ia; simp only [entry,incidence]; split_ifs <;> decide

def rowCount (G : Network n m) := G.nE + LaneClass.count n m * G.nV
def colCount (G : Network n m) := G.nE + LaneClass.count n m * (G.nE+G.nE)

def rowNumber (G : Network n m) : Row G ≃ Fin (rowCount G) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def colNumber (G : Network n m) : Col G ≃ Fin (colCount G) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

def matrix (hn : 0<n) (f : Pinned G) : Matrix (Fin (rowCount G)) (Fin (colCount G)) ℤ :=
  fun i j => entry hn f ((rowNumber G).symm i) ((colNumber G).symm j)

def target (G : Network n m) (c : E G → ℕ) (i : Fin (rowCount G)) : ℚ :=
  ((rowNumber G).symm i).elim (fun e => c e) (fun _ => 0)

private def possible : Col G → Finset (Row G)
  | .inl j => {Sum.inl j}
  | .inr (k,a) => {Sum.inl (edge a),Sum.inr (k,head a),Sum.inr (k,tail a)}

theorem support_subset (hn : 0<n) (f : Pinned G) (j : Col G) :
    (univ.filter fun i => entry hn f i j ≠ 0) ⊆ possible j := by
  intro i hi
  have nz := (mem_filter.mp hi).2
  cases i with
  | inl e => cases j with
    | inl j => by_cases h : e=j <;> simp_all [entry,possible]
    | inr z => obtain ⟨k,a⟩ := z; by_cases h : e=edge a <;> simp_all [entry,possible]
  | inr z =>
    obtain ⟨k,v⟩ := z
    cases j with
    | inl _ => simp [entry] at nz
    | inr z =>
      obtain ⟨i,a⟩ := z
      by_cases kx : k=i
      · subst i
        by_cases vh : v=head a
        · simp [possible,vh]
        · by_cases vt : v=tail a
          · simp [possible,vt]
          · simp [entry,incidence,Ne.symm vh,Ne.symm vt] at nz
      · simp [entry,kx] at nz

theorem column_sparse (hn : 0<n) (f : Pinned G) (j : Col G) :
    (univ.filter fun i => entry hn f i j ≠ 0).card ≤ 3 := by
  apply (card_le_card (support_subset hn f j)).trans
  cases j with
  | inl e => simp [possible]
  | inr z =>
    obtain ⟨k,a⟩ := z
    exact (card_insert_le ..).trans ((Nat.add_le_add_right (card_insert_le ..) _).trans (by simp))


private def walkArcs (u : V G) : PhysicalSteps G → List (Arc G)
  | [] => []
  | (e,v)::xs => oriented e u :: walkArcs v xs

private theorem walkData (hn : 0<n) (f : Pinned G) (k : Axis n m) {u v : V G}
    (xs : PhysicalSteps G) (walk : G.WalksTo u xs v) :
    (walkArcs u xs).map edge = xs.map Prod.fst ∧
    (potential hn k (f.val v)-potential hn k (f.val u) ≤ (siteCost f.val xs : ℤ)) ∧
    ((potential hn k (f.val v)-potential hn k (f.val u) = (siteCost f.val xs : ℤ)) →
      ∀ a ∈ walkArcs u xs, allowed hn f k a = true) ∧
    ∀ x, ((walkArcs u xs).map (fun a => incidence a x)).sum =
      (if v=x then (1:ℤ) else 0) - (if u=x then 1 else 0) := by
  induction xs generalizing u with
  | nil =>
    change u=v at walk
    subst u
    simp [walkArcs,siteCost]
  | cons z xs ih =>
    obtain ⟨e,y⟩ := z
    obtain ⟨joins,rest⟩ := walk
    obtain ⟨ofs,low,eqv,inc⟩ := ih rest
    obtain ⟨ed,tl,hd⟩ := ends e u y joins
    let diff := potential hn k (f.val y)-potential hn k (f.val u)
    have rate : diff ≤ (edgeLength f e : ℤ) := by
      have h := potential_lip hn k (f.val u) (f.val y)
      rcases joins with j|j
      · simpa [diff,edgeLength,j] using h
      · simpa [diff,edgeLength,j,siteDist_symm (f.val y) (f.val u)] using h
    have price : (siteCost f.val ((e,y)::xs) : ℤ) = (edgeLength f e : ℤ) + siteCost f.val xs := by
      simp [siteCost,edgeLength]
    refine ⟨by simp [walkArcs,ed,ofs],?_,?_,?_⟩
    · rw [price]
      dsimp only [diff] at rate
      omega
    · intro eq a ha
      rw [price] at eq
      rcases List.mem_cons.mp ha with rfl|tail
      · unfold allowed
        apply decide_eq_true
        rw [tl,hd,ed]
        dsimp only [diff] at rate
        omega
      · exact eqv (by dsimp only [diff] at rate; omega) a tail
    · intro x
      simp only [walkArcs,List.map_cons,List.sum_cons,inc]
      simp only [incidence,hd,tl]
      omega

private theorem path_allowed (hn : 0<n) (f : Pinned G) (p : Route G)
    (tight : (Ray.path p).Tight (lengthOf (G:=G) f.val)) :
    ∀ a ∈ walkArcs (G.terminal p.src) p.steps, allowed hn f (LaneClass.choose p.src p.dst) a = true := by
  let k := LaneClass.choose p.src p.dst
  apply (walkData hn f k p.steps p.walksTo).2.2.1
  change pathLength _ p = (dist p.src p.dst:ℝ) at tight
  rw [pathLength_eq_steps] at tight
  have h := twice_prices f.val p.steps
  rw [tight] at h
  have price : (siteCost f.val p.steps:ℤ) = 2 * (dist p.src p.dst:ℤ) := by exact_mod_cast h
  rw [f.property,f.property,potential_pin,potential_pin,price,←mul_sub]
  exact congrArg (2*·) (LaneClass.choose_score ..)

private def rayCols : Ray G → List (Col G)
  | .slack e => [.inl e,.inl e]
  | .path p => (walkArcs (G.terminal p.src) p.steps).map
      (fun a => Sum.inr (LaneClass.choose p.src p.dst,a))

private def lifted (r : Ray G) : Row G → ℤ :=
  Sum.elim (fun e => (r.column e : ℤ)) (fun _ => 0)

private theorem sumEdge (e : E G) (as : List (Arc G)) :
    (as.map (fun a => if e=edge a then (1:ℤ) else 0)).sum = ((as.map edge).count e : ℤ) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    by_cases h : e=edge a
    · subst e; simp [ih,add_comm]
    · simp [h,Ne.symm h,ih]

private theorem rayCols_spec (hn : 0<n) (f : Pinned G) (r : Ray G)
    (tight : r.Tight (lengthOf (G:=G) f.val)) (v : Row G) :
    ((rayCols r).map (entry hn f v)).sum = lifted r v := by
  cases r with
  | slack j =>
    change lengthOf f.val j = 0 at tight
    have zero : edgeLength f j = 0 := by
      have eq : (edgeLength f j : ℝ) / 2 = 0 := tight
      exact_mod_cast (show (edgeLength f j : ℝ) = 0 by linarith)
    cases v with
    | inr _ => rfl
    | inl e =>
      by_cases eq : e=j
      · subst e; simp [rayCols,entry,lifted,Ray.column,zero]
      · simp [rayCols,entry,lifted,Ray.column,zero,eq,Ne.symm eq]
  | path p =>
    let k := LaneClass.choose p.src p.dst
    let as := walkArcs (G.terminal p.src) p.steps
    have ok := path_allowed hn f p tight
    obtain ⟨edges,_,_,inc⟩ := walkData hn f k p.steps p.walksTo
    cases v with
    | inl e =>
      change ((as.map (fun a => Sum.inr (k,a))).map (entry hn f (Sum.inl e))).sum = _
      rw [List.map_map]
      have eq : as.map (entry hn f (.inl e) ∘ fun a => Sum.inr (k,a)) =
          as.map (fun a => if e=edge a then (1:ℤ) else 0) :=
        List.map_congr_left (fun a ha => by simp [Function.comp_def,entry,k,ok a ha])
      rw [eq,sumEdge,show as.map edge = p.steps.map Prod.fst from edges,
        List.count_eq_of_nodup (edges_nodup _ p.walksTo p.simple)]
      simp [lifted,Ray.column,Route.uses]
    | inr kv =>
      obtain ⟨i,v⟩ := kv
      change ((as.map (fun a => Sum.inr (k,a))).map (entry hn f (.inr (i,v)))).sum = 0
      rw [List.map_map]
      by_cases active : ordinary v = true ∧ i=k
      · obtain ⟨hv,rfl⟩ := active
        have absent := of_decide_eq_true hv
        change ∀ t, G.terminal t ≠ v at absent
        have eq : as.map (entry hn f (.inr (k,v)) ∘ fun a => Sum.inr (k,a)) =
            as.map (fun a => incidence a v) := List.map_congr_left (fun a ha => by
          simp [Function.comp_def,entry,hv,show allowed hn f k a = true from ok a ha])
        rw [eq,show (as.map (fun a => incidence a v)).sum = _ from inc v]
        simp [absent]
      · have z : ∀ a : Arc G, entry hn f (.inr (i,v)) (.inr (k,a)) = 0 := by
          intro a
          by_cases hv : ordinary v = true <;> by_cases eq : i=k <;> simp_all [entry]
        simp [Function.comp_def,z]

private def occurrences (xs : List (Col G)) (j : Col G) :=
  xs.countP (fun a => decide (a=j))

private theorem count_action (hn : 0<n) (f : Pinned G) (v : Row G) (xs : List (Col G)) :
    (∑ j, (occurrences xs j : ℤ)*entry hn f v j) = (xs.map (entry hn f v)).sum := by
  induction xs with
  | nil => simp [occurrences]
  | cons a xs ih =>
    have step (j : Col G) : (occurrences (a::xs) j : ℤ)*entry hn f v j =
        (occurrences xs j:ℤ)*entry hn f v j + (if j=a then entry hn f v j else 0) := by
      by_cases eq : j=a
      · subst j; simp [occurrences,List.countP_cons,add_mul]
      · simp [occurrences,List.countP_cons,eq,Ne.symm eq]
    simp_rw [step]
    rw [Finset.sum_add_distrib,ih,Finset.sum_ite_eq' _ _ _,if_pos (mem_univ _),List.map_cons,List.sum_cons,add_comm]

/-- A tight physical column is represented by a nonnegative integer flow in
the compact matrix. A slack ray contributes two units to its actual edge. -/
theorem physical_column (hn : 0<n) (f : Pinned G) (r : Ray G)
    (tight : r.Tight (lengthOf (G:=G) f.val)) :
    ∀ i : Row G, ∑ j, (occurrences (rayCols r) j : ℤ)*entry hn f i j = lifted r i :=
  fun i => (count_action hn f i _).trans (rayCols_spec hn f r tight i)

/-- Map an arbitrary signed physical combination into the compact affine
system. Positivity of input coefficients is needed only for the sign
conclusion, so this construction also initializes the signed repair. -/
def lift {a : ℕ} (r : Fin a → Ray G) (w : Fin a → ℚ) (j : Fin (colCount G)) : ℚ :=
  ∑ k, w k * (occurrences (rayCols (r k)) ((colNumber G).symm j) : ℚ)

theorem lift_nonnegative {a : ℕ} (r : Fin a → Ray G) (w : Fin a → ℚ) (nn : ∀ k, 0 ≤ w k) :
    ∀ j, 0 ≤ lift r w j :=
  fun _ => Finset.sum_nonneg (fun _ _ => mul_nonneg (nn _) (Nat.cast_nonneg _))

theorem lift_equations (hn : 0<n) (f : Pinned G) {a : ℕ} (r : Fin a → Ray G) (w : Fin a → ℚ)
    (tight : ∀ k, (r k).Tight (lengthOf (G:=G) f.val)) (c : E G → ℕ)
    (rep : ∀ e, ∑ k, w k*((r k).column e:ℚ) = c e) :
    ((matrix hn f).map (Int.castRingHom ℚ)).mulVec (lift r w) = target G c := by
  funext q
  let i := (rowNumber G).symm q
  change (∑ j, ((entry hn f i ((colNumber G).symm j):ℤ):ℚ) *
    (∑ k, w k*(occurrences (rayCols (r k)) ((colNumber G).symm j):ℚ))) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have cell (k : Fin a) :
      (∑ j, (entry hn f i ((colNumber G).symm j):ℚ) *
        (w k*(occurrences (rayCols (r k)) ((colNumber G).symm j):ℚ))) = w k * (lifted (r k) i:ℚ) := by
    rw [(colNumber G).symm.sum_comp (fun j => (entry hn f i j:ℚ) * (w k*(occurrences (rayCols (r k)) j:ℚ)))]
    have h : (∑ j, (occurrences (rayCols (r k)) j:ℚ) * (entry hn f i j:ℚ)) = (lifted (r k) i:ℚ) := by
      exact_mod_cast physical_column hn f (r k) (tight k) i
    rw [←h,Finset.mul_sum]
    apply sum_congr rfl
    intro _ _
    ring
  simp_rw [cell]
  change (∑ k, w k * (lifted (r k) i:ℚ)) = i.elim (fun e => (c e:ℚ)) (fun _ => 0)
  cases i with
  | inl e => simpa only [lifted,Sum.elim_inl,Int.cast_natCast] using rep e
  | inr _ => simp [lifted]

/-- The compact nonnegative affine system is feasible at every optimal
pinned label. The witness uses only the existence theorem for its physical
tight capacity cone. -/
theorem feasible (hn : 0<n) (hm : 0<m) (c : E G → ℕ) (f : Pinned G) (best : f ∈ minimizers G c) :
    ∃ x : Fin (colCount G) → ℚ, (∀ j, 0 ≤ x j) ∧
      ((matrix hn f).map (Int.castRingHom ℚ)).mulVec x = target G c := by
  obtain ⟨S⟩ := OptimalTightCone.of_minimizer hn hm c f best
  exact ⟨lift S.ray S.weight,lift_nonnegative _ _ (fun i => (S.positive i).le),
    lift_equations hn f S.ray S.weight S.tight c S.capacity⟩

/-- Closed formulas for the matrix dimensions. Each class is one of two
signs of a terminal bit coordinate. -/
theorem dimensions (G : Network n m) :
    let k := 2*(3+n.log2+m.log2)
    rowCount G = G.nE+k*G.nV ∧ colCount G = G.nE+k*(2*G.nE) := by
  have h : LaneClass.count n m = 2*(3+n.log2+m.log2) := by
    unfold LaneClass.count OptimizedPricing.SparseNewton.k
    omega
  simp [rowCount,colCount,h,two_mul]

theorem nnz_bound (hn : 0<n) (f : Pinned G) :
    (∑ j : Col G, (univ.filter fun i => entry hn f i j ≠ 0).card) ≤ 3*colCount G := by
  have b := sum_le_sum (s:=univ) (fun j _ => column_sparse hn f j)
  simpa only [sum_const,card_univ,smul_eq_mul,Fintype.card_congr (colNumber G),Fintype.card_fin,
    Nat.mul_comm] using b

/-- Form the starting point from the signed coefficients retained by
original pricing. No nonnegativity test is needed here. -/
def liftPool (rs : Pool G) := lift (fun i : Fin rs.length => (rs.get i).1) (fun i => (rs.get i).2)

theorem liftPool_equations (hn : 0<n) (f : Pinned G) (c : E G → ℕ) (rs : Pool G)
    (tight : ∀ z ∈ rs, z.1.Tight (lengthOf (G:=G) f.val)) (rep : ∀ e, represented rs e = c e) :
    ((matrix hn f).map (Int.castRingHom ℚ)).mulVec (liftPool rs) = target G c := by
  apply lift_equations hn f _ _ (fun i => tight _ (List.get_mem ..))
  intro e
  rw [←rep e]
  unfold represented
  rw [←List.ofFn_getElem_eq_map,Fin.sum_ofFn]
  rfl

end Multiflow.DoubleClique.CompactTightSystem
