import Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits
import Multiflow.Optimization.FlowRecovery.DoubleCliqueGridPeelWork

/-! The integral flow on one quantized axis is decomposed by repeated
reverse searches. Each successful search removes its minimum edge amount
and the final search certifies zero imbalance. -/
namespace Multiflow.DoubleClique.GridPeelingBits
open GeneratorAssembly RawPaths LineFlow LeakDecomposition
open ThreeTerminal ThreeTerminal.Paths AlgorithmFlow OptimizedPricing SparseNewton
open private directed DirectedResult DirectedResult.rows Imbalance firstRoute Proper Proper.route minimum
  from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
open private ReverseSupport.balances ReverseSupport.net ReverseSupport.addAt ReverseSupport.balances_get ReverseSupport.addAt_get
  from Multiflow.Optimization.SupportReduction.DoubleCliqueReverseSupport
variable {n m : ℕ} {G : Network n m}

/-- The exact successive residual tables used for the support search. A
successful search certifies its emitted row and bottleneck. A flat search
is still recorded at the end. -/
inductive Searches (tail head : E G → V G) (joins : ∀ e, G.Joins e (tail e) (head e)) :
    (E G → ℕ) → Counts G → Prop where
  | stop {c} (ord) (last : ((ReverseSupport.finder G).run tail head c ord).val.1 = none) :
      Searches tail head joins c []
  | next {c} (ord) (hit : SupportPath G tail head c)
      (found : ((ReverseSupport.finder G).run tail head c ord).val.1 = some hit)
      {p : Route G} (selected : p = Proper.route (firstRoute (Prepared.owners G) rfl tail head joins hit))
      {z : ℕ} (attained : ∃ e ∈ p.steps.map Prod.fst, c e=z)
      (least : ∀ e ∈ p.steps.map Prod.fst, z≤c e) {rest}
      (more : Searches tail head joins ((ReverseSupport.finder G).subtract c (p.steps.map Prod.fst) z) rest) :
      Searches tail head joins c ((p,z)::rest)

private theorem and_rec {A B : Prop} {V : Sort u} (f : A → B → V) (h : A ∧ B) :
    And.rec f h = f h.1 h.2 := by cases h; rfl

private theorem directed_searches (tail head : E G → V G) (joins : ∀ e,G.Joins e (tail e) (head e))
    (c : E G → ℕ) (ord) :
    Searches tail head joins c (DirectedResult.rows (directed (ReverseSupport.finder G) (Prepared.owners G) rfl tail head joins c ord)) := by
  fun_induction directed (ReverseSupport.finder G) (Prepared.owners G) rfl tail head joins c ord with
  | case1 c ord search pick flat =>
    rw [directed]
    dsimp only
    split
    · exact Searches.stop ord pick
    · rename_i other chosen
      exact False.elim (Option.noConfusion (pick.symm.trans chosen))
  | case2 c ord search hit pick q es nonempty z tight fit ih =>
    rw [directed]
    dsimp only
    split
    · rename_i chosen
      exact False.elim (Option.noConfusion (chosen.symm.trans pick))
    · rename_i other chosen
      have same : other = hit := Option.some.inj (chosen.symm.trans pick)
      subst other
      simp only [and_rec,id_eq]
      exact Searches.next ord hit pick rfl tight fit (ih fit)

private def orientation (G : Network n m) (j : E G → ℤ) (e : E G) :=
  if 0 ≤ j e then G.edge e else (G.edge e).swap

/-- A decomposition on signed edge inputs uses the orientation chosen by
their signs and starts at their absolute amounts. -/
def SignedSearches (G : Network n m) (j : E G → ℤ) (xs : Counts G) : Prop :=
  let tail := fun e => (orientation G j e).1
  let head := fun e => (orientation G j e).2
  ∃ joins : ∀ e,G.Joins e (tail e) (head e), Searches tail head joins (fun e => (j e).natAbs) xs

private theorem signed_searches (G : Network n m) (j : E G → ℤ) (h : Conserved G (fun e => (j e : ℝ))) :
    SignedSearches G j (peelWith G (ReverseSupport.finder G) j h).val := by
  let table := Vector.ofFn fun e : E G => (orientation G j e,(j e).natAbs)
  let t (e : E G) := table[e.val].1.1
  let u (e : E G) := table[e.val].1.2
  let c (e : E G) := table[e.val].2
  have align {t u : E G → V G} {c : E G → ℕ} {xs : Counts G} {joins}
      (atTail : t=fun e => (orientation G j e).1) (atHead : u=fun e => (orientation G j e).2)
      (amount : c=fun e => (j e).natAbs) (ok : Searches t u joins c xs) : SignedSearches G j xs := by
    subst t u c
    exact ⟨_,ok⟩
  have read (e : E G) : table[e.val]=(orientation G j e,(j e).natAbs) := Vector.getElem_ofFn e.isLt
  apply align (t:=t) (u:=u) (c:=c) (funext fun e => congrArg (fun z => z.1.1) (read e))
    (funext fun e => congrArg (fun z => z.1.2) (read e)) (funext fun e => congrArg Prod.snd (read e))
  exact directed_searches ..

private theorem decompose_searches (G : Network n m) (j : E G → ℤ) (h : Conserved G (fun e => (j e : ℝ))) :
    SignedSearches G j (ReverseSupport.decompose G j h).val := by
  let read (e : E G) := (Vector.ofFn j)[e.val]
  have eq : read=j := funext fun e => Vector.getElem_ofFn e.isLt
  have used := signed_searches G read (eq.symm ▸ h)
  change SignedSearches G j (peelWith G (ReverseSupport.finder G) read (eq.symm ▸ h)).val
  exact (congrArg (fun f => SignedSearches G f (peelWith G (ReverseSupport.finder G) read (eq.symm ▸ h)).val) eq) ▸ used

theorem prepared_searches (G : Network n m) (J : E G → ℤ) :
    SignedSearches (augment G) (extend G J) (GridProjection.rawWithWork G J).1.val := by
  let read (e : E (augment G)) := (GridAuxPrep.prepare G J).value[e.val]
  have eq : read = extend G J := funext (GridAuxPrep.prepare_get G J)
  have transfer {a b : E (augment G) → ℤ} (eq : a=b) {L} (d : SignedPeeling (augment G) a L)
      (ok : SignedSearches (augment G) a d.val) : SignedSearches (augment G) b (eq ▸ d).val := by
    subst b
    exact ok
  exact transfer eq _ (decompose_searches (augment G) read (eq.symm ▸ conserved G J))

def afterRows (c : E G → ℕ) : Counts G → (E G → ℕ)
  | [] => c
  | (p,z)::xs => afterRows ((ReverseSupport.finder G).subtract c (p.steps.map Prod.fst) z) xs

private theorem after_le (c : E G → ℕ) (xs : Counts G) (e : E G) : afterRows c xs e ≤ c e := by
  induction xs generalizing c with
  | nil => rfl
  | cons row xs ih =>
    apply (ih _).trans
    rw [(ReverseSupport.finder G).subtract_eq]
    split <;> omega

theorem Searches.after {tail head : E G → V G} {joins} {c : E G → ℕ} {xs : Counts G}
    (h : Searches tail head joins c xs) (k : ℕ) :
    Searches tail head joins (afterRows c (xs.take k)) (xs.drop k) := by
  induction k generalizing c xs with
  | zero => simpa [afterRows] using h
  | succ i ih =>
    cases h with
    | stop ord flat => simpa [afterRows] using (Searches.stop (joins:=joins) ord flat)
    | next _ _ _ _ _ _ more => simpa [afterRows] using ih more

/-- The vertex balance just before its two signed updates, the value between
those updates, and the final entry tested when deciding which vertices have a
deficit or surplus. The partialReads is taken in the actual edge enumeration. -/
structure BalanceReads (tail head : E G → V G) (c : E G → ℕ) (M : ℕ) : Prop where
  residual : ∀ e, c e≤M
  negated : ∀ e, (-(c e : ℤ)).natAbs≤M
  partialReads : ∀ k (v : V G),
    (ReverseSupport.balances tail head c ((List.finRange G.nE).take k) (Vector.replicate G.nV 0))[v.val].natAbs≤M
  middle : ∀ k (e : E G) (v : V G),
    let acc := ReverseSupport.balances tail head c ((List.finRange G.nE).take k) (Vector.replicate G.nV 0)
    (ReverseSupport.addAt acc (tail e) (c e))[v.val].natAbs≤M
  final : ∀ v : V G, (ReverseSupport.net tail head c)[v.val].natAbs≤M

private theorem add_bound {v : ℕ} (acc : Vector ℤ v) (u w : Fin v) (z : ℤ) :
    (ReverseSupport.addAt acc u z)[w.val].natAbs ≤ acc[w.val].natAbs + z.natAbs := by
  rw [ReverseSupport.addAt_get]
  split
  · exact Int.natAbs_add_le .. 
  · simp

private theorem balances_bound (tail head : E G → V G) (c : E G → ℕ) (M : ℕ) (bound : ∀ e,c e ≤ M)
    (xs : List (E G)) (acc : Vector ℤ G.nV) (A : ℕ) (initial : ∀ v : V G,acc[v.val].natAbs≤A)
    (v : V G) : (ReverseSupport.balances tail head c xs acc)[v.val].natAbs ≤ A+xs.length*(2*M) := by
  induction xs generalizing acc A with
  | nil => simpa [ReverseSupport.balances] using initial v
  | cons e xs ih =>
    let mid := ReverseSupport.addAt acc (tail e) (c e)
    let next := ReverseSupport.addAt mid (head e) (-(c e:ℤ))
    have hin (u : V G) : mid[u.val].natAbs≤A+M :=
      (add_bound acc (tail e) u _).trans (Nat.add_le_add (initial u) (by simpa only [Int.natAbs_natCast] using bound e))
    have hout (u : V G) : next[u.val].natAbs≤A+M+M :=
      (add_bound mid (head e) u _).trans (Nat.add_le_add (hin u) (by simpa using bound e))
    have step := ih next (A+M+M) hout
    change (ReverseSupport.balances tail head c xs next)[v.val].natAbs ≤ _
    exact step.trans_eq (by rw [List.length_cons]; ring)

private theorem balance_reads (tail head : E G → V G) (c : E G → ℕ) {M W : ℕ} (bound : ∀ e,c e≤M)
    (room : G.nE*(2*M)+M≤W) : BalanceReads tail head c W := by
  let zero := Vector.replicate G.nV (0:ℤ)
  have initial (v : V G) : zero[v.val].natAbs≤0 := by simp [zero]
  have scan (xs : List (E G)) (len : xs.length≤G.nE) (v : V G) :
      (ReverseSupport.balances tail head c xs zero)[v.val].natAbs≤G.nE*(2*M) :=
    (balances_bound tail head c M bound xs zero 0 initial v).trans (by simpa using Nat.mul_le_mul_right (2*M) len)
  have partialReads (k) := scan ((List.finRange G.nE).take k) (by simp)
  exact ⟨fun e => (bound e).trans (by omega),fun e => by simpa using (bound e).trans (by omega : M≤W),
    fun k v => (partialReads k v).trans (by omega), fun k e v =>
      (add_bound _ (tail e) v (c e)).trans ((Nat.add_le_add (partialReads k v) (by simpa using bound e)).trans room),
    fun v => (scan (List.finRange G.nE) (by simp) v).trans (by omega)⟩

private def edgeTerm (G : Network n m) (J : E G → ℤ) (v : V G) (e : E G) : ℤ :=
  ((if (G.edge e).2=v then 1 else 0) - (if (G.edge e).1=v then 1 else 0))*J e

private theorem edgeTerm_bound (G : Network n m) (J : E G → ℤ) (v : V G) (e : E G) :
    (edgeTerm G J v e).natAbs ≤ (J e).natAbs := by
  unfold edgeTerm
  split <;> split <;> simp

private theorem imbalance_part (G : Network n m) (J : E G → ℤ) {B : ℕ} (bound : ∀e,(J e).natAbs≤B)
    (v : V G) (s : Finset (E G)) : (∑ e ∈ s, edgeTerm G J v e).natAbs ≤ s.card*B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_not_mem ha,Nat.succ_mul]
    exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add ((edgeTerm_bound G J v a).trans (bound a)) ih).trans_eq (Nat.add_comm ..))

/-- Every reverse search in the decomposition, including the last one.
At a successful search the minimum and subtraction refer to its emitted
physical route on the augmented graph, before the private leaves are removed. -/
def Registers (G : Network n m) (J : E G → ℤ) (W : ℕ) : Prop :=
  let H := augment G
  let j := extend G J
  let xs := (GridProjection.rawWithWork G J).1.val
  let tail := fun e => (orientation H j e).1
  let head := fun e => (orientation H j e).2
  SignedSearches H j xs ∧
    (∀ e : E H, (GridAuxPrep.prepare G J).value[e.val].natAbs ≤ W) ∧
    (∀ v : V G, ∀ s : Finset (E G), (∑ e ∈ s, edgeTerm G J v e).natAbs ≤ W) ∧
    ∀ i, let c := afterRows (fun e => (j e).natAbs) (xs.take i)
         BalanceReads tail head c W ∧
           ∀ (p : Route H) z rest, xs.drop i = (p,z)::rest →
             z≤W ∧ (∀ e : E H, ∀ ys : List (E H), (ys.map c).foldl min (c e) ≤ W) ∧
             (GridPeelWork.bottleneck (G:=H) c (p.steps.map Prod.fst)).1 = some z ∧
             ∀ e : E H, (GridPeelWork.residual (G:=H) c (p.steps.map Prod.fst) z)[e].1 ≤ W

private theorem registers_of_bound (G : Network n m) (J : E G → ℤ) (M : ℕ)
    (bounded : ∀ e,(extend G J e).natAbs ≤ M) {W : ℕ} (room : (augment G).nE*(2*M)+M≤W) :
    Registers G J W := by
  let H := augment G
  let j := extend G J
  let xs := (GridProjection.rawWithWork G J).1.val
  let start := fun e => (j e).natAbs
  have actual := prepared_searches G J
  have physical (e : E G) : (J e).natAbs ≤ M := by simpa using bounded (physicalEdge G e)
  have dim : G.nE ≤ H.nE := by change G.nE≤G.nE+G.nV; omega
  have minimum_scan (row : E H → ℕ) (ys : List (E H)) (start : ℕ) :
      (ys.map row).foldl min start ≤ start := by
    induction ys generalizing start with
    | nil => rfl
    | cons x xs ih => exact (ih _).trans (min_le_left ..)
  refine ⟨actual,fun e => (by rw [GridAuxPrep.prepare_get]; exact (bounded e).trans (by omega)),?_,?_⟩
  · intro v s
    have card : s.card≤G.nE := by simpa using s.card_le_univ
    have limit := Nat.mul_le_mul (card.trans dim) (show M≤2*M by omega)
    exact (imbalance_part G J physical v s).trans (limit.trans (by change H.nE*(2*M)+M≤W at room; omega))

  intro i
  let c := afterRows start (xs.take i)
  obtain ⟨joins,path⟩ := actual
  have later := path.after i
  have small (e : E H) : c e≤M := (after_le start (xs.take i) e).trans (bounded e)
  refine ⟨balance_reads _ _ c small room,?_⟩
  intro p z rest eq
  change xs.drop i = _ at eq
  change Searches _ _ joins c (xs.drop i) at later
  rw [eq] at later
  cases later with
  | next ord hit found selected hasEq least more =>
    obtain ⟨e,contains,equal⟩ := hasEq
    have zle : z≤M := equal ▸ small e
    let es := p.steps.map Prod.fst
    have ne : es≠[] := List.ne_nil_of_mem contains
    have hmin := (minimum c es ne).property
    obtain ⟨f,hf,feq⟩ := hmin.1
    have value : (minimum c es ne).val = z :=
      (hmin.2 e contains |>.trans_eq equal).antisymm ((least f hf).trans_eq feq)
    refine ⟨zle.trans (by omega),fun e ys => (minimum_scan c ys (c e)).trans ((small e).trans (by omega)),
      (GridPeelWork.bottleneck_spec (G:=H) c es ne).1.trans (congrArg some value),?_⟩
    intro a
    change (GridPeelWork.residual (G:=H) c es z)[a].1 ≤ W
    rw [(GridPeelWork.residual_spec (G:=H) c es z a).1]
    have nextle := after_le c [(p,z)] a
    change (ReverseSupport.finder H).subtract c _ z a ≤ c a at nextle
    exact nextle.trans ((small a).trans (by omega))

private theorem augmented (G : Network n m) (J : E G → ℤ) {B : ℕ} (bound : ∀ e,(J e).natAbs≤B)
    (e : E (augment G)) : (extend G J e).natAbs≤(G.nE+1)*B := by
  unfold extend
  split
  · exact (bound _).trans (by rw [Nat.succ_mul]; omega)
  · split
    · simp
    · exact (imbalance_part G J bound _ Finset.univ).trans (by simp [Nat.succ_mul])

open SparseNewton.RowDual
/-- Signed edge table passed to `completeAxes` by the rounded reply. -/
def axisInput (hn : 0<n) (hm : 0<m) (b : E G → ℕ) (i : Coordinate n m) (e : E G) :=
  let tab := GridPricing.integerTable G (GridArcs.denominator G) (BoundedQuery.upper b)
    (netTable G (RoundedGridReply.weights hn hm b)).value
  (tab[number i][e]).1

private theorem input_bound (hn : 0<n) (hm : 0<m) (b : E G → ℕ) (i : Coordinate n m) (e : E G) :
    (axisInput hn hm b i e).natAbs ≤ GridArcs.denominator G*(BoundedQuery.upper b+1) := by
  let K := GridArcs.denominator G
  let U := BoundedQuery.upper b
  let x := net G (RoundedGridReply.weights hn hm b) i e
  have cap : |x| ≤ (U:ℚ)+1 :=
    (RoundedGridReply.net_bound hn hm b i e).trans (add_le_add_right (by exact_mod_cast BoundedQuery.le_upper b e) 1)
  have close := (GridArcs.quantize_spec K U x (GridArcs.denominator_pos G) cap).1.trans cap
  have pos : 0<(K:ℚ) := by exact_mod_cast GridArcs.denominator_pos G
  simp only [GridArcs.rounded,abs_div,abs_of_pos pos] at close
  have cast : (((GridArcs.quantize K U x).1.natAbs:ℕ):ℚ) ≤ (↑(K*(U+1)) : ℚ) := by
    simpa [Int.cast_natAbs,mul_comm] using (div_le_iff₀ pos).mp close
  dsimp only [axisInput]
  rw [GridPricing.integerTable_get]
  change (GridArcs.quantize K U (netTable G (RoundedGridReply.weights hn hm b)).value[(number i).val][e.val]).1.natAbs ≤ _
  rw [netTable_get]
  exact_mod_cast cast

private def room (G : Network n m) :=
  let B := GridArcs.denominator G * ProjectionQueryBits.cap G
  let M := (G.nE+1)*B
  (G.nE+G.nV)*(2*M)+M

private def upper (s : ℕ) :=
  let K := 32*(1+(s+3)*(s+1))
  let D := (1+(s+3))*(1+s)
  let M := (s+1)*(K*(2^9*D^5))
  s*(2*M)+M

private theorem room_le (G : Network n m) : room G ≤ upper (G.nV+G.nE) := by
  have lane : k n m ≤ G.nV+G.nE+3 := by
    have := QueryBudget.terminal_count G
    have := Nat.log2_le_self n
    have := Nat.log2_le_self m
    unfold k; omega
  dsimp only [room,upper,GridArcs.denominator,ProjectionQueryBits.cap,QueryBudget.graphSize]
  rw [Nat.add_comm G.nE G.nV,Nat.add_assoc 1 G.nV G.nE]
  gcongr <;> omega

open private PolynomialWidths.Bounded PolynomialWidths.add PolynomialWidths.mul PolynomialWidths.const
  PolynomialWidths.pow from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

private theorem upper_polynomial : ∃ C k : ℕ, ∀ s, upper s ≤ C*(1+s)^k := by
  let size := fun s : ℕ => 1+s
  have base : PolynomialWidths.Bounded size (fun s => s) := ⟨1,1,by simp [size]⟩
  have large (s : ℕ) : 0<size s := by simp [size]
  change PolynomialWidths.Bounded size upper
  change PolynomialWidths.Bounded size (fun s => upper s)
  unfold upper
  repeat' first
    | with_reducible assumption
    | with_reducible apply PolynomialWidths.const
    | with_reducible apply PolynomialWidths.add large
    | with_reducible apply PolynomialWidths.mul
    | with_reducible apply PolynomialWidths.pow

/-- Each original price query bounds the integer magnitudes themselves by a
graph polynomial. Every residual is an actual search input, including the
one used for the unsuccessful terminal search. The same constants work
before and after the capacity doubling in the quarter-grid algorithm. -/
theorem outer_grid_polynomial :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : E G → ℕ),
      let W := C*(InputPolynomial.input G c)^k
      let d := StrongSparseSpectrum.doubledTable (G:=G) c
      (∀ a ∈ ProjectionSearchBits.sites hn hm c, ∀ i, Registers G (axisInput hn hm (ProjectionQueryBits.queryAt c a.rays) i) W) ∧
      (∀ a ∈ ProjectionSearchBits.sites hn hm d, ∀ i, Registers G (axisInput hn hm (ProjectionQueryBits.queryAt d a.rays) i) W) := by
  obtain ⟨C,k,poly⟩ := upper_polynomial
  refine ⟨C,k,?_⟩
  intro n m hn hm G c
  let W := C*(InputPolynomial.input G c)^k
  have roomFits : room G ≤ W :=
    (room_le G).trans ((poly _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show 1+(G.nV+G.nE)≤InputPolynomial.input G c by unfold InputPolynomial.input; omega) k)))
  have run (v : E G → ℕ) (a : ProjectionExecution.Visit G) (_ : a ∈ ProjectionSearchBits.sites hn hm v)
      (i : Coordinate n m) : Registers G (axisInput hn hm (ProjectionQueryBits.queryAt v a.rays) i) W := by
    let b := ProjectionQueryBits.queryAt v a.rays
    have bb := ProjectionQueryBits.upper_le b (ProjectionQueryBits.queryAt_legal v a.rays a.dimension)
    have edge (e : E G) := (input_bound hn hm b i e).trans (Nat.mul_le_mul_left (GridArcs.denominator G) bb)
    exact registers_of_bound G _ _ (augmented G _ edge) roomFits
  exact ⟨run c,run _⟩

end Multiflow.DoubleClique.GridPeelingBits
