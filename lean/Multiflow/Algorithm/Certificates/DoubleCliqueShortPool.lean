import Multiflow.Algorithm.Certificates.DoubleCliqueShortPivotOrders

/-! The pool of short quotient representatives used by cone descent.
Only the short coordinates are stored. Lifts and lattice membership are
proof data. A ray exchange drops new entries of relative order one;
unchanged suffix orders give a bound independent of the number of pivots. -/
namespace Multiflow.Algorithm.ArithmeticCone.ShortPool
open Matrix ShortResidues ShortLattice ShortPivotOrders ArithmeticDivision
open private base_le_prefix in_adjoin le_adjoin from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticShortLattice
variable {m : ℕ}

structure Entry (f : Frame m) where
  digits : IV m
  short : ∀ j,0≤digits j ∧ digits j<(f.d:ℤ)
  integral : ∃ v : IV m, f.A *ᵥ digits=(f.d:ℤ) • v

/-- A representative's lift is unique; the algorithm only reads its digits. -/
noncomputable def Entry.lift {f : Frame m} (e : Entry f) := e.integral.choose

theorem Entry.rep {f : Frame m} (e : Entry f) : f.A *ᵥ e.digits=(f.d:ℤ) • e.lift := e.integral.choose_spec

theorem Entry.lift_eq {f : Frame m} (e : Entry f) (v : IV m) (rep : f.A *ᵥ e.digits=(f.d:ℤ) • v) :
    e.lift=v := by
  funext j
  exact mul_left_cancel₀ (by exact_mod_cast f.positive.ne' : (f.d:ℤ)≠0) (congrFun (e.rep.symm.trans rep) j)

def ones (ns : List ℕ) := (ns.filter (·=1)).length

structure Pool (f : Frame m) where
  entries : List (Entry f)
  spans : tower (lattice f.A) (entries.map Entry.lift)=⊤
  roots : ones (orders (lattice f.A) (entries.map Entry.lift))≤m

theorem Pool.size {f : Frame m} (P : Pool f) : P.entries.length≤m+Nat.log 2 f.d := by
  simpa using basis_pool_length f (P.entries.map Entry.lift) P.spans P.roots

private theorem order_length (H : AddSubgroup (IV m)) (xs : List (IV m)) :
    (orders H xs).length=xs.length := by
  induction xs generalizing H with
  | nil => rfl
  | cons v vs ih => simp [orders,ih]

private theorem inside (H : AddSubgroup (IV m)) (xs : List (IV m)) (x : IV m) (hx : x∈xs) :
    x∈tower H xs := by
  induction xs generalizing H with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | rest
    · exact (base_le_prefix (adjoin H x) as) (in_adjoin H x)
    · exact ih _ rest

private def original (f : Frame m) (j : Fin m) : Entry f :=
  ⟨f.R.col j,(initial f j).1,by obtain ⟨v,k,rep,_⟩ := (initial f j).2; exact ⟨v,rep⟩⟩

/-- The pool initially contains exactly the short images of the unit vectors. -/
def start (f : Frame m) : Pool f := by
  let xs := List.ofFn (original f)
  let H := tower (lattice f.A) (xs.map Entry.lift)
  have shifts (j : Fin m) : ∃ k, (original f j).lift+f.A *ᵥ k=unitVector j := by
    obtain ⟨v,k,rep,eq⟩ := (initial f j).2
    exact ⟨k,((original f j).lift_eq v rep) ▸ eq⟩
  refine ⟨xs,?_,?_⟩
  · apply initial_generates f.A (fun j => (original f j).lift) (fun j => (shifts j).choose)
      (fun j => (shifts j).choose_spec) H (base_le_prefix _ _)
    intro j
    exact inside _ _ _ (List.mem_map.mpr ⟨original f j,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩)
  · exact (List.length_filter_le _ _).trans (by simp [order_length,xs])

/-- One retained entry, converted into the new basis through short numerators. -/
def transport {f g : Frame m} (a : IV m) (W : Fin m → ℕ) (i : Fin m)
    (live : 0<W i) (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a)
    (basis : g.A=f.A.updateCol i a) (index : g.d=W i) (e : Entry f) : Entry g × ℕ := by
  let ex := divisible_of_lift f a W i live e.digits e.lift dir e.rep
  let tab := update f.d i W e.digits ex
  let r : IV m := fun j => tab[j].value
  have spec := same_coset f a W i live e.digits e.lift dir e.rep ex
  have short : ∀j,0≤r j ∧ r j<(g.d:ℤ) := index ▸ spec.1
  have lift : ∃u : IV m,g.A *ᵥ r=(g.d:ℤ) • u := by
    obtain ⟨u,k,rep,_⟩ := spec.2
    exact ⟨u,by rw [basis,index]; exact rep⟩
  exact (⟨r,short,lift⟩, work tab)

private theorem transport_spec {f g : Frame m} (a : IV m) (W : Fin m → ℕ) (i : Fin m)
    (live : 0<W i) (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a)
    (basis : g.A=f.A.updateCol i a) (index : g.d=W i) (e : Entry f) :
    ∃ k,(transport a W i live dir basis index e).1.lift+g.A *ᵥ k=e.lift := by
  let x := (transport a W i live dir basis index e).1
  obtain ⟨u,k,rep,eq⟩ := (same_coset f a W i live e.digits e.lift dir e.rep
    (divisible_of_lift f a W i live e.digits e.lift dir e.rep)).2
  have h : x.lift=u := x.lift_eq u (by rw [basis,index];exact rep)
  exact ⟨k, by change x.lift+g.A *ᵥ k=e.lift; rw [h,basis];exact eq⟩

private def displaced {f g : Frame m} (a : IV m) (W : Fin m → ℕ) (i : Fin m)
    (live : 0<W i) (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a)
    (basis : g.A=f.A.updateCol i a) (index : g.d=W i) : Entry g × ℕ := by
  let tab := removed f.d i W
  let r : IV m := fun j => tab[j].value
  have spec := removed_same_coset f a W i live dir
  have short : ∀j,0≤r j ∧ r j<(g.d:ℤ) := index ▸ spec.1
  have lift : ∃u : IV m,g.A *ᵥ r=(g.d:ℤ) • u := by
    obtain ⟨u,k,rep,_⟩ := spec.2
    exact ⟨u,by rw [basis,index];exact rep⟩
  exact (⟨r,short,lift⟩,work tab)

private theorem displaced_spec {f g : Frame m} (a : IV m) (W : Fin m → ℕ) (i : Fin m)
    (live : 0<W i) (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a)
    (basis : g.A=f.A.updateCol i a) (index : g.d=W i) :
    ∃ k,(displaced a W i live dir basis index).1.lift+g.A *ᵥ k=f.A.col i := by
  let x := (displaced a W i live dir basis index).1
  obtain ⟨u,k,rep,eq⟩ := (removed_same_coset f a W i live dir).2
  have h : x.lift=u := x.lift_eq u (by rw [basis,index];exact rep)
  exact ⟨k,by change x.lift+g.A *ᵥ k=f.A.col i;rw [h,basis];exact eq⟩

private theorem suffix {X : Type} (B : Mat m) (H : AddSubgroup (IV m)) (xs : List X)
    (old new : X → IV m) (contained : lattice B≤H)
    (same : ∀x∈xs,∃k,new x+B *ᵥ k=old x) :
    tower H (xs.map new)=tower H (xs.map old) ∧ orders H (xs.map new)=orders H (xs.map old) := by
  induction xs generalizing H with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨k,rep⟩ := same x (by simp)
    have hx : adjoin H (old x)=adjoin H (new x) := adjoin_eq B H (fun z => contained ((lattice_iff ..).mpr ⟨z,rfl⟩)) _ _ _ rep
    have tail := ih (adjoin H (old x)) (contained.trans (le_adjoin ..))
      (fun z hz => same z (List.mem_cons_of_mem _ hz))
    simpa only [List.map_cons,tower,List.foldl_cons,orders,←hx,List.cons.injEq,true_and] using tail

private def keep {X : Type} (n : ℕ) (x : X) (xs : List X) := if n=1 then xs else x::xs

private theorem keep_spec {f : Frame m} (H : AddSubgroup (IV m)) (x : Entry f) (xs : List (Entry f))
    (n : ℕ) (rank : n=H.relindex (adjoin H x.lift)) :
    let K := adjoin H x.lift
    let values := (keep n x xs).map Entry.lift
    tower H values=tower K (xs.map Entry.lift) ∧ ones (orders H values)=ones (orders K (xs.map Entry.lift)) := by
  by_cases eq : n=1
  · have same : adjoin H x.lift=H := (discard_iff H x.lift).mp (rank.symm.trans eq)
    simp [keep,eq,same]
  · simp [keep,eq,orders,ones,←rank,tower]

/-- Exchange the first active representative. Both order-one tests use the
returned integers. Every remaining entry is updated once, without computing
any relative index of the suffix. -/
def advance {f g : Frame m} (P : Pool f) (e : Entry f) (es : List (Entry f)) (rows : P.entries=e::es)
    (a : IV m) (W : Fin m → ℕ) (i : Fin m) (live : 0<W i)
    (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a)
    (ray : ∃ t : ℤ,∃ q : IV m,a=t • e.lift+f.A *ᵥ q)
    (basis : g.A=f.A.updateCol i a) (index : g.d=W i) : Pool g × ℕ := by
  let shift := transport a W i live dir basis index
  let removed := displaced a W i live dir basis index
  let top := shift e
  let tail := es.map shift
  let ends := tail.map Prod.fst
  let old := columnOrder f.d e.digits
  let first := columnOrder (W i) removed.1.digits
  let second := natural (old.1*W i) (f.d*first.1)
  let entries := keep first.1 removed.1 (keep second.quot top.1 ends)
  let M := lattice g.A
  let K := adjoin M removed.1.lift
  let H := adjoin (lattice f.A) e.lift
  have data : tower H (es.map Entry.lift)=⊤ ∧ ones (orders H (es.map Entry.lift))≤m := by
    have span := P.spans
    have bound := P.roots
    rw [rows] at span bound
    refine ⟨span,?_⟩
    change ones ((lattice f.A).relindex H :: orders H (es.map Entry.lift))≤m at bound
    unfold ones at bound ⊢
    simpa only [List.filter_cons] using (show ((orders H (es.map Entry.lift)).filter (·=1)).length≤m by
      by_cases one : (lattice f.A).relindex H=1 <;> simp [one] at bound <;> omega)
  have sameK : adjoin M (f.A.col i)=K := by
    obtain ⟨k,rp⟩ := displaced_spec a W i live dir basis index
    exact adjoin_eq g.A M (fun x => (lattice_iff ..).mpr ⟨x,rfl⟩) _ _ _ rp
  have total : adjoin K top.1.lift=H := by
    obtain ⟨k,rp⟩ := displaced_spec a W i live dir basis index
    obtain ⟨z,tp⟩ := transport_spec a W i live dir basis index e
    obtain ⟨t,q,r⟩ := ray
    change adjoin (adjoin (lattice g.A) removed.1.lift) top.1.lift=H
    rw [basis]
    exact short_exchange f.A a e.lift removed.1.lift top.1.lift i t q k z r (basis ▸ rp) (basis ▸ tp)
  have htotal : M≤H := total ▸ (show M≤adjoin K top.1.lift from (le_adjoin ..).trans (le_adjoin ..))
  have rks : first.1=M.relindex K ∧ second.quot=K.relindex (adjoin K top.1.lift) := by
    obtain ⟨t,q,r⟩ := ray
    have rank := replacement_exact f a e.lift W i live dir t q r old.1
      (columnOrder_eq f.A f.Z f.d f.positive f.left e.digits e.lift (fun j => (e.short j).1) e.rep)
    change first.1=(lattice (f.A.updateCol i a)).relindex (adjoin (lattice (f.A.updateCol i a)) (f.A.col i)) ∧
      second.quot=(adjoin (lattice (f.A.updateCol i a)) (f.A.col i)).relindex H at rank
    rw [←basis] at rank
    change first.1=M.relindex (adjoin M (f.A.col i)) ∧ second.quot=(adjoin M (f.A.col i)).relindex H at rank
    rw [sameK] at rank
    exact ⟨rank.1,total ▸ rank.2⟩
  have suff : tower H (ends.map Entry.lift)=tower H (es.map Entry.lift) ∧
      orders H (ends.map Entry.lift)=orders H (es.map Entry.lift) := by
    simpa only [ends,tail,List.map_map,Function.comp_def] using suffix g.A H es Entry.lift
      (fun x : Entry f => (shift x).1.lift) htotal (fun x _ => transport_spec a W i live dir basis index x)
  have k1 := keep_spec M removed.1 (keep second.quot top.1 ends) first.1 rks.1
  have k2 := keep_spec K top.1 ends second.quot rks.2
  have span : tower M (entries.map Entry.lift)=⊤ :=
    k1.1.trans (k2.1.trans (total ▸ (suff.1.trans data.1)))
  have size : ones (orders M (entries.map Entry.lift))≤m := by
    calc
      _ = ones (orders (adjoin K top.1.lift) (ends.map Entry.lift)) := k1.2.trans k2.2
      _ = ones (orders H (es.map Entry.lift)) := by rw [total,suff.2]
      _ ≤ m := data.2
  exact (⟨entries,span,size⟩,old.2+removed.2+first.2+second.work+2+top.2+(tail.map Prod.snd).sum+2)

private theorem sum_map_le {X : Type} (xs : List X) (value : X→ℕ) (budget : ℕ)
    (cap : ∀x,value x≤budget) : (xs.map value).sum≤xs.length*budget := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (cap x) ih

theorem advance_work {f g : Frame m} (P : Pool f) (e : Entry f) (es : List (Entry f)) (rows : P.entries=e::es)
    (a : IV m) (W : Fin m → ℕ) (i : Fin m) (live : 0<W i)
    (dir : f.A *ᵥ (fun j => (W j:ℤ))=(f.d:ℤ) • a)
    (ray : ∃ t : ℤ,∃ q : IV m,a=t • e.lift+f.A *ᵥ q) (basis : g.A=f.A.updateCol i a)
    (index : g.d=W i) (small : ∀j,W j≤f.d) (K : ℕ) (bits : f.d<2^K) :
    (advance P e es rows a W i live dir ray basis index).2 ≤
      2*(64*(m+1)*(K+1)+m)+m*(22+6*dropBits f.d (W i))+(2+6*(K+K))+4+
      (m+Nat.log 2 f.d)*m*(25+6*dropBits f.d (W i)) := by
  let shift := transport a W i live dir basis index
  let old := columnOrder f.d e.digits
  have oldCost := columnOrder_work f.d K f.positive bits e.digits e.short
  have hc : old.1≤f.d := by
    change (columnOrder f.d e.digits).1≤f.d
    rw [columnOrder_eq f.A f.Z f.d f.positive f.left e.digits e.lift (fun j => (e.short j).1) e.rep,←frame_index f]
    exact Nat.le_of_dvd (frame_index f ▸ f.positive) (AddSubgroup.relindex_dvd_index_of_le le_sup_left)
  have pair := replacement_work f.d K i W old.1 live small bits hc
  have each (x : Entry f) : (shift x).2 ≤ m*(25+6*dropBits f.d (W i)) :=
    update_work f.d f.positive i W x.digits _ x.short live small
  have sums := sum_map_le (e::es) (fun x => (shift x).2) _ each
  have len := P.size
  rw [rows] at len
  have total := sums.trans (Nat.mul_le_mul_right _ len)
  simp only [List.map_cons,List.sum_cons] at total
  change old.2+_+_+_+2+(shift e).2+((es.map shift).map Prod.snd).sum+2 ≤ _
  rw [List.map_map]
  change old.2+_+_+_+2+(shift e).2+(es.map (fun x => (shift x).2)).sum+2 ≤ _
  unfold replacement at pair
  change old.2≤_ at oldCost
  dsimp only [displaced] at *
  rw [Nat.mul_assoc (m+Nat.log 2 f.d) m]
  dsimp only [old] at pair oldCost ⊢
  omega

structure Active (f : Frame m) where
  pool : Pool f
  first : Entry f
  rest : List (Entry f)
  ready : pool.entries=first::rest
  live : ∃j,0<first.digits j
  ops : ℕ

private def trim (f : Frame m) (large : 1<f.d) (xs : List (Entry f))
    (span : tower (lattice f.A) (xs.map Entry.lift)=⊤) (roots : ones (orders (lattice f.A) (xs.map Entry.lift))≤m) :
    {run : Active f // run.ops≤(m+1)*(xs.length+1)} := by
  cases xs with
  | nil =>
    change lattice f.A=⊤ at span
    have contra := frame_index f
    rw [span,AddSubgroup.index_top] at contra
    omega
  | cons x xs =>
    let yes := (List.finRange m).any (fun j => decide (0<x.digits j))
    by_cases ok : yes=true
    · have l : ∃j,0<x.digits j := by
        obtain ⟨j,_,good⟩ := List.any_eq_true.mp ok
        exact ⟨j,of_decide_eq_true good⟩
      exact ⟨⟨⟨x::xs,span,roots⟩,x,xs,rfl,l,m+1⟩,
        Nat.le_mul_of_pos_right _ (by omega)⟩
    · have zero : x.digits=0 := by
        funext j
        have nn := (x.short j).1
        by_contra! nz
        apply ok
        exact List.any_eq_true.mpr ⟨j,List.mem_finRange j,decide_eq_true (by change x.digits j≠0 at nz;omega)⟩
      have zlift : x.lift=0 := x.lift_eq 0 (by rw [zero];simp)
      have rem : adjoin (lattice f.A) x.lift=lattice f.A := by simp [adjoin,zlift]
      have sp : tower (lattice f.A) (xs.map Entry.lift)=⊤ := by
        change tower (adjoin (lattice f.A) x.lift) (xs.map Entry.lift)=⊤ at span
        rwa [rem] at span
      have ro : ones (orders (lattice f.A) (xs.map Entry.lift))≤m := by
        change ones ((lattice f.A).relindex (adjoin (lattice f.A) x.lift)::orders (adjoin (lattice f.A) x.lift) (xs.map Entry.lift))≤m at roots
        simp [rem,ones] at roots
        unfold ones; omega
      let next := trim f large xs sp ro
      exact ⟨{ next.val with ops := m+1+next.val.ops },by
        exact (Nat.add_le_add_left next.property (m+1)).trans_eq (by
          simp only [List.length_cons,Nat.mul_succ];omega)⟩
termination_by xs.length

def Pool.select {f : Frame m} (P : Pool f) (large : 1<f.d) :=
  (trim f large P.entries P.spans P.roots).val

theorem Pool.select_work {f : Frame m} (P : Pool f) (large : 1<f.d) :
    (P.select large).ops≤(m+1)*(m+Nat.log 2 f.d+1) :=
  (trim f large P.entries P.spans P.roots).property.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right P.size 1))

end Multiflow.Algorithm.ArithmeticCone.ShortPool
