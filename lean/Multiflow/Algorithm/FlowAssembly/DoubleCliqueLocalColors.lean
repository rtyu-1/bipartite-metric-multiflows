import Multiflow.Existence.InternalEdges.DoubleCliqueIslandRows
import Multiflow.Existence.Splitting.DoubleCliqueSleeveMatching
import Multiflow.Optimization.FlowRecovery.DoubleCliqueSaturation

/-! Pure midpoint endpoint pairings. Each index is a physical stub, even
when several stubs have the same pooled role. The transportation statement
describes endpoint marginals at a star. Interior supply capacities of a
general island must additionally be respected by the chosen paths. -/

namespace Multiflow.DoubleClique.Island

variable {A F B H W : Type*} [Fintype A] [Fintype F] [Fintype B] [Fintype H]

/-- The three allowed classes at a pure midpoint, indexed by actual stubs.
`A,B` are owner stubs and `F,H` are nonowner stubs of the respective colors. -/
structure PurePairing [AddCommMonoid W] [Preorder W]
    (p : A → W) (f : F → W) (q : B → W) (g : H → W) where
  red : A → F → W
  blue : B → H → W
  cross : A → B → W
  red_nn : ∀ a i, 0 ≤ red a i
  blue_nn : ∀ b j, 0 ≤ blue b j
  cross_nn : ∀ a b, 0 ≤ cross a b
  red_owner : ∀ a, (∑ i, red a i) + ∑ b, cross a b = p a
  red_other : ∀ i, ∑ a, red a i = f i
  blue_owner : ∀ b, (∑ j, blue b j) + ∑ a, cross a b = q b
  blue_other : ∀ j, ∑ b, blue b j = g j

private def Transport (W I J : Type*) [AddCommMonoid W] [Preorder W] [Fintype I] [Fintype J] :=
  ∀ (p : I → W) (f : J → W), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ f j) →
  (∑ i, p i) = ∑ j, f j → ∃ x : I → J → W,
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = p i) ∧ ∀ j, ∑ i, x i j = f j

private theorem nat_transport (I J : Type*) [Fintype I] [Fintype J] : Transport ℕ I J := by
  intro p f _ _ h
  obtain ⟨x,row,col,_⟩ := Sewing.integral_coupling (fun _ => ()) (fun _ => ()) p f
    (by intro k; cases k; simpa [Sewing.bankMass] using h)
  exact ⟨x, fun _ _ => Nat.zero_le _, row, col⟩

private theorem real_transport (I J : Type*) [Fintype I] [Fintype J] : Transport ℝ I J := by
  intro p f hp hf h
  obtain ⟨x,nn,row,col,_⟩ := Sewing.real_coupling (fun _ => ()) (fun _ => ()) p f hp hf
    (by intro k; cases k; simpa [Sewing.bankMass] using h)
  exact ⟨x, nn, row, col⟩

private theorem split_owner [AddCommMonoid W] [Preorder W] (T : Transport W A (F ⊕ Unit))
    (p : A → W) (f : F → W) (r : W) (hp : ∀ a, 0 ≤ p a)
    (hf : ∀ i, 0 ≤ f i) (hr : 0 ≤ r) (hs : (∑ a, p a) = (∑ i, f i) + r) :
    ∃ (s : A → F → W) (c : A → W), (∀ a i, 0 ≤ s a i) ∧ (∀ a, 0 ≤ c a) ∧
      (∀ a, (∑ i, s a i) + c a = p a) ∧ (∀ i, ∑ a, s a i = f i) ∧ (∑ a, c a) = r := by
  let v : F ⊕ Unit → W := Sum.elim f (fun _ => r)
  have hv (j : F ⊕ Unit) : 0 ≤ v j := by cases j with
    | inl i => exact hf i
    | inr _ => exact hr
  obtain ⟨x,nn,row,col⟩ := T p v hp hv (by simpa [Fintype.sum_sum_type,v] using hs)
  refine ⟨fun a i => x a (.inl i), fun a => x a (.inr ()),
    fun a i => nn a (.inl i), fun a => nn a (.inr ()), ?_,
    fun i => col (.inl i), col (.inr ())⟩
  intro a
  simpa [Fintype.sum_sum_type] using row a

private theorem pure_of_surplus [AddCommMonoid W] [Preorder W]
    (ta : Transport W A (F ⊕ Unit)) (tb : Transport W B (H ⊕ Unit)) (tc : Transport W A B)
    (p : A → W) (f : F → W) (q : B → W) (g : H → W) (hp : ∀ a, 0 ≤ p a)
    (hf : ∀ i, 0 ≤ f i) (hq : ∀ b, 0 ≤ q b) (hg : ∀ j, 0 ≤ g j)
    (r : W) (hr : 0 ≤ r) (ha : (∑ a, p a) = (∑ i, f i) + r)
    (hb : (∑ b, q b) = (∑ j, g j) + r) : Nonempty (PurePairing p f q g) := by
  obtain ⟨red,ca,rnn,ann,ao,af,ar⟩ := split_owner ta p f r hp hf hr ha
  obtain ⟨blue,cb,bnn,cnn,bo,bg,br⟩ := split_owner tb q g r hq hg hr hb
  obtain ⟨cross,xnn,xrow,xcol⟩ := tc ca cb ann cnn (ar.trans br.symm)
  exact ⟨⟨red,blue,cross,rnn,bnn,xnn,by simpa only [xrow] using ao,af,
    by simpa only [xcol] using bo,bg⟩⟩

/-- Both sides have the same surplus, which equals the actual cross mass. -/
theorem PurePairing.surplus [AddCommMonoid W] [Preorder W]
    {p : A → W} {f : F → W} {q : B → W} {g : H → W} (s : PurePairing p f q g) :
    (∑ a, p a) = (∑ i, f i) + ∑ a, ∑ b, s.cross a b ∧
    (∑ b, q b) = (∑ j, g j) + ∑ a, ∑ b, s.cross a b := by
  constructor
  · simp_rw [← s.red_owner, Finset.sum_add_distrib, ← s.red_other]
    rw [Finset.sum_comm (f := s.red)]
  · simp_rw [← s.blue_owner, Finset.sum_add_distrib, ← s.blue_other]
    rw [Finset.sum_comm (f := s.blue), Finset.sum_comm (f := s.cross)]

/-- Exact integral transportation for fixed stub marginals. Multiplying
weights by any common denominator reduces grid pairing to this statement. -/
theorem pure_nat_iff (p : A → ℕ) (f : F → ℕ) (q : B → ℕ) (g : H → ℕ) :
    Nonempty (PurePairing p f q g) ↔ ∃ r : ℕ, (∑ a, p a) = (∑ i, f i) + r ∧
      (∑ b, q b) = (∑ j, g j) + r := by
  constructor
  · rintro ⟨s⟩
    exact ⟨_,s.surplus⟩
  · rintro ⟨r,ha,hb⟩
    exact pure_of_surplus (nat_transport _ _) (nat_transport _ _) (nat_transport _ _)
      p f q g (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) r (Nat.zero_le _) ha hb

/-- The nine constant tests characterize real stub pairings at a pure
midpoint. Every physical owner and nonowner keeps its own prescribed mass. -/
theorem pure_real_iff_constant (p : A → ℝ) (f : F → ℝ) (q : B → ℝ) (g : H → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ i, 0 ≤ f i) (hq : ∀ b, 0 ≤ q b) (hg : ∀ j, 0 ≤ g j) :
    Nonempty (PurePairing p f q g) ↔
      ∀ s : Site 2 2, cost ![∑ a, p a, ∑ i, f i] ![∑ b, q b, ∑ j, g j] (.midpoint 0 0)
        ≤ cost ![∑ a, p a, ∑ i, f i] ![∑ b, q b, ∑ j, g j] s := by
  rw [pure_constant_feasible]
  change _ ↔ (∑ a, p a) - (∑ i, f i) = (∑ b, q b) - (∑ j, g j) ∧
    0 ≤ (∑ a, p a) - ∑ i, f i
  constructor
  · rintro ⟨s⟩
    obtain ⟨ha,hb⟩ := s.surplus
    have hnn : 0 ≤ ∑ a, ∑ b, s.cross a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => s.cross_nn a b
    constructor <;> linarith
  · rintro ⟨eq,nn⟩
    exact pure_of_surplus (real_transport _ _) (real_transport _ _) (real_transport _ _)
      p f q g hp hf hq hg _ nn (by linarith) (by linarith)

/-- The four pooled roles of the midpoint are the terminals of its
`K₂,₂`. In each part index zero is the owner. -/
def midpointPrice : Terminal 2 2 → ℕ
  | .inl i | .inr i => if i = 0 then 1 else 3

def midpointCompatible : Terminal 2 2 → Terminal 2 2 → Bool
  | .inl i, .inl j | .inr i, .inr j => i != j
  | .inl i, .inr j | .inr i, .inl j => (i == 0) && (j == 0)

private theorem price_table : ∀ s t : Terminal 2 2,
    2 * dist s t ≤ midpointPrice s + midpointPrice t ∧
    (2 * dist s t = midpointPrice s + midpointPrice t ↔ midpointCompatible s t = true) := by
  decide

variable {n m : ℕ} {G : Network n m}

/-- Objective of a physical island stock after relabeling its terminal
stubs. Each path stays in the original graph, with reward in Γ units. -/
noncomputable def pooledValue (role : Terminal n m → Terminal 2 2) (S : Stock G) : ℝ :=
  (S.map fun z => ((2 * dist (role z.1.src) (role z.1.dst) : ℕ) : ℝ) * z.2).sum

noncomputable def midpointTarget (role : Terminal n m → Terminal 2 2)
    (cap : Terminal n m → ℝ) : ℝ := ∑ t, (midpointPrice (role t) : ℝ) * cap t

private noncomputable def endpointCost (role : Terminal n m → Terminal 2 2) (S : Stock G) : ℝ :=
  (S.map fun z =>
    ((midpointPrice (role z.1.src) + midpointPrice (role z.1.dst) : ℕ) : ℝ) * z.2).sum

private theorem endpointCost_eq (role : Terminal n m → Terminal 2 2) (S : Stock G) :
    endpointCost role S = midpointTarget role (terminalLoad S) := by
  induction S with
  | nil => simp [endpointCost,midpointTarget,terminalLoad]
  | cons z S ih =>
    let p (t : Terminal n m) : ℝ := midpointPrice (role t)
    have one (t : Terminal n m) : p t * terminalLoad (z :: S) t =
        ((if t = z.1.src then p t * z.2 else 0) +
        (if t = z.1.dst then p t * z.2 else 0)) + p t * terminalLoad S t := by
      change p t * (((((if z.1.src = t then 1 else 0) +
        (if z.1.dst = t then 1 else 0) : ℕ) : ℝ) * z.2) + terminalLoad S t) = _
      by_cases hs : t = z.1.src <;> by_cases hd : t = z.1.dst <;>
        simp [hs, hd, eq_comm, z.1.distinct, z.1.distinct.symm, mul_add]
    change ((midpointPrice (role z.1.src) + midpointPrice (role z.1.dst) : ℕ) : ℝ) * z.2 +
      endpointCost role S = ∑ t, p t * terminalLoad (z :: S) t
    simp_rw [one, Finset.sum_add_distrib]
    simp [ih, midpointTarget, p, add_mul]

private theorem pooled_le_endpointCost (role : Terminal n m → Terminal 2 2) (S : Stock G)
    (nn : ∀ z ∈ S, 0 ≤ z.2) :
    pooledValue role S ≤ endpointCost role S ∧ (pooledValue role S = endpointCost role S ↔
      ∀ z ∈ S, 0 < z.2 → midpointCompatible (role z.1.src) (role z.1.dst) = true) := by
  induction S with
  | nil => simp [pooledValue,endpointCost]
  | cons z S ih =>
    obtain ⟨tail,teq⟩ := ih (fun w hw => nn w (List.mem_cons_of_mem _ hw))
    let reward : ℕ := 2 * dist (role z.1.src) (role z.1.dst)
    let price : ℕ := midpointPrice (role z.1.src) + midpointPrice (role z.1.dst)
    have hz := nn z List.mem_cons_self
    obtain ⟨le,eq⟩ := price_table (role z.1.src) (role z.1.dst)
    have le' : (reward : ℝ) ≤ (price : ℝ) := by exact_mod_cast le
    have head := mul_le_mul_of_nonneg_right le' hz
    change (reward : ℝ) * z.2 + pooledValue role S ≤ (price : ℝ) * z.2 + endpointCost role S ∧
      ((reward : ℝ) * z.2 + pooledValue role S = (price : ℝ) * z.2 + endpointCost role S ↔ _)
    rw [List.forall_mem_cons]
    refine ⟨add_le_add head tail, ?_⟩
    constructor
    · intro h
      refine ⟨fun pos => eq.mp ?_, teq.mp (by linarith)⟩
      have h' : (reward : ℝ) = (price : ℝ) :=
        mul_right_cancel₀ pos.ne' (by linarith : (reward : ℝ) * z.2 = (price : ℝ) * z.2)
      exact_mod_cast h'
    · rintro ⟨h,ht⟩
      rw [teq.mpr ht]
      rcases hz.eq_or_lt with zero | pos
      · simp [← zero]
      · have e : reward = price := eq.mpr (h pos)
        rw [e]

private theorem midpointPrice_pos (s : Terminal 2 2) : 0 < (midpointPrice s : ℝ) := by
  cases s <;> simp [midpointPrice] <;> split <;> norm_num

theorem pooledValue_le_target (role : Terminal n m → Terminal 2 2) (cap : Terminal n m → ℝ)
    (S : Stock G) (nn : ∀ z ∈ S, 0 ≤ z.2) (bound : ∀ t, terminalLoad S t ≤ cap t) :
    pooledValue role S ≤ midpointTarget role cap := by
  apply (pooled_le_endpointCost role S nn).1.trans
  rw [endpointCost_eq]
  exact Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (bound t) (midpointPrice_pos _).le)

/-- On an island of arbitrary interior topology, attaining the midpoint
target is equivalent to exhausting every physical stub and using exclusively
the three allowed pairs on positive paths. Capacities may be real and many
physical stubs may map to one role. -/
theorem pooled_target_iff (role : Terminal n m → Terminal 2 2) (cap : Terminal n m → ℝ)
    (S : Stock G) (nn : ∀ z ∈ S, 0 ≤ z.2) (bound : ∀ t, terminalLoad S t ≤ cap t) :
    pooledValue role S = midpointTarget role cap ↔ (∀ t, terminalLoad S t = cap t) ∧
    ∀ z ∈ S, 0 < z.2 → midpointCompatible (role z.1.src) (role z.1.dst) = true := by
  obtain ⟨lower,exactly⟩ := pooled_le_endpointCost role S nn
  have positive (t : Terminal n m) := midpointPrice_pos (role t)
  have one t := mul_le_mul_of_nonneg_left (bound t) (positive t).le
  have upper : midpointTarget role (terminalLoad S) ≤ midpointTarget role cap :=
    Finset.sum_le_sum (fun t _ => one t)
  rw [← endpointCost_eq] at upper
  constructor
  · intro eq
    have full : endpointCost role S = midpointTarget role cap := by linarith
    refine ⟨fun t => ?_, exactly.mp (by linarith)⟩
    rw [endpointCost_eq] at full
    have e := (Finset.sum_eq_sum_iff_of_le (fun i _ => one i)).mp full t (Finset.mem_univ t)
    exact mul_left_cancel₀ (positive t).ne' e
  · rintro ⟨full,comp⟩
    rw [exactly.mpr comp, endpointCost_eq, funext full]

theorem pooledValue_id {J : Network 2 2} (S : Stock J) :
    pooledValue id S = 2 * value S := by
  induction S with
  | nil => simp [pooledValue,value]
  | cons z S ih =>
    change ((2 * dist z.1.src z.1.dst : ℕ) : ℝ) * z.2 + pooledValue id S =
      2 * ((dist z.1.src z.1.dst : ℝ) * z.2 + value S)
    rw [ih]
    push_cast
    ring

/-- In the pooled physical `K₂,₂` network a real stock attaining the pure
target forces *any* grid optimum to saturate all four roles with permitted
pairs. The interior edges and the grid of the optimum are retained. -/
theorem midpoint_grid_of_gridOpt {J : Network 2 2} {c : Fin J.nE → ℕ} {k : ℕ}
    (realizable : ∃ S : Stock J, Feasible J c S ∧ pooledValue id S =
      midpointTarget id (fun t => (degree J c (J.terminal t) : ℝ)))
    (optimal : GridOpt J c k) : ∃ S : Stock J, Feasible J c S ∧ OnGrid k S ∧
      (∀ t, terminalLoad S t = (degree J c (J.terminal t) : ℝ)) ∧
      ∀ z ∈ S, 0 < z.2 → midpointCompatible z.1.src z.1.dst = true := by
  obtain ⟨R,fr,target⟩ := realizable
  obtain ⟨S,⟨fs,best⟩,grid⟩ := optimal
  have le := best R fr
  have upper := pooledValue_le_target id _ S fs.1 (terminalLoad_le fs)
  have eq : pooledValue id S = midpointTarget id (fun t => (degree J c (J.terminal t) : ℝ)) := by
    apply le_antisymm upper
    rw [← target, pooledValue_id, pooledValue_id]
    linarith
  exact ⟨S,fs,grid,(pooled_target_iff id _ S fs.1 (terminalLoad_le fs)).mp eq⟩

/-- Apply small-side Eulerian integrality to a pooled pure midpoint.
Every individual physical terminal arm of the resulting stock is full,
even when multiple arms have been attached to the same pooled terminal. -/
theorem midpoint_integral_of_two (two : EulerBound 2 2 1) {J : Network 2 2}
    (c : Fin J.nE → ℕ) (euler : InnerEuler J c)
    (realizable : ∃ R : Stock J, Feasible J c R ∧ pooledValue id R =
      midpointTarget id (fun t => (degree J c (J.terminal t) : ℝ))) :
    ∃ S : Stock J, Feasible J c S ∧ OnGrid 1 S ∧
      pooledValue id S = midpointTarget id (fun t => (degree J c (J.terminal t) : ℝ)) ∧
      (∀ t, terminalLoad S t = (degree J c (J.terminal t) : ℝ)) ∧
      (∀ t e, (J.edge e).1 = J.terminal t ∨ (J.edge e).2 = J.terminal t → load S e = (c e : ℝ)) ∧
      ∀ z ∈ S, 0 < z.2 → midpointCompatible z.1.src z.1.dst = true := by
  obtain ⟨S,fs,grid,full,pairs⟩ := midpoint_grid_of_gridOpt realizable (two J c euler)
  exact ⟨S,fs,grid,(pooled_target_iff id _ S fs.1 (terminalLoad_le fs)).mpr ⟨full,pairs⟩,
    full,fun t => incident_full_of_terminalLoad fs t (full t),pairs⟩

/-- The mixed midpoint uses the ordinary saturated target of the same
four-role network. Here a positive path must join opposite roles of one
color; a cross path has distance one. -/
theorem mixed_integral_of_two (two : EulerBound 2 2 1) {J : Network 2 2}
    (c : Fin J.nE → ℕ) (euler : InnerEuler J c)
    (realizable : ∃ R : Stock J, Feasible J c R ∧ SaturatedPairing J c R) :
    ∃ S : Stock J, Feasible J c S ∧ OnGrid 1 S ∧ SaturatedPairing J c S ∧
      ∀ t e, (J.edge e).1 = J.terminal t ∨ (J.edge e).2 = J.terminal t →
        load S e = (c e : ℝ) := by
  obtain ⟨S,fs,sat,grid⟩ := saturatedGrid_of_gridOpt realizable (two J c euler)
  exact ⟨S,fs,grid,sat,fun t => incident_full_of_terminalLoad fs t (sat.1 t)⟩

end Multiflow.DoubleClique.Island
