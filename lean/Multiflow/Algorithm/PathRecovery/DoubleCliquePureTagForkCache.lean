import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitEdgeDecision

/-! Local use of stored failed-fork certificates across a pure tagged edit.
The only numerical compatibility test reads the two endpoint labels of
each old failed pairing; it does not solve a new value problem. -/
namespace Multiflow.DoubleClique.Island.PureTagForkCache
open EdgePriceQuery ForkValueScan OptimizedPricing
open private star chords bill_split from Multiflow.Complexity.Recursion.DoubleCliquePersistentScan
open private erase_sum from Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity
open private bank_fees from Multiflow.Existence.Splitting.DoubleCliqueSleeveTags
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV}

/-- The appended tag records only meet the endpoints of the tagged edge
and physical terminals. Other ordinary vertices retain their four arms. -/
def carry (Q : FourFork G c v) (e : Fin G.nE) (red : Bool→Fin n) (blue : Bool→Fin m)
    (r : Bool) (far : v≠(G.edge e).1 ∧ v≠(G.edge e).2) :
    FourFork (tagNetwork e red blue) (cornerCapacity c e r) v where
  ordinary := Q.ordinary
  arm := ⟨fun i => (Q.arm i).castAdd 4,fun _ _ h => Q.arm.injective (Fin.castAdd_inj.mp h)⟩
  neighbor := Q.neighbor
  live i := by
    have miss : Q.arm i≠e := by
      intro h
      rcases Q.joined i with a|a <;> rw [h] at a
      · exact far.1 (congrArg Prod.fst a).symm
      · exact far.2 (congrArg Prod.snd a).symm
    simp [cornerCapacity,miss,Q.live]
  away := Q.away
  joined i := by simpa [Network.Joins,tagNetwork] using Q.joined i
  cover i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro live inc
      by_cases erase : j=e
      · simp [cornerCapacity,erase] at live
      · obtain ⟨k,hit⟩ := Q.cover j (by simpa [cornerCapacity,erase] using live)
          (by simpa [tagNetwork] using inc)
        exact ⟨k,congrArg (Fin.castAdd 4) hit⟩
    · intro _ inc
      have roots (t) : G.terminal t ≠ v := (Q.ordinary t).symm
      fin_cases j <;> simp [tagNetwork,tagPair,far.1.symm,far.2.symm,roots] at inc

def tagFee (e : Fin G.nE) (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool)
    (f : Pinned G) :=
  let name (b : Bool) : Terminal n m := if r then .inl (red b) else .inr (blue b)
  siteDist (f.val (G.edge e).1) (natural (name false))+
    siteDist (f.val (G.edge e).2) (natural (name true))

private theorem bill_tag (e : Fin G.nE) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (r : Bool) (f : Pinned G) :
    bill (cornerCapacity c e r) (tagPin e red blue f)+edgeLength f e =
      bill c f+tagFee e red blue r f := by
  have kept := erase_sum e (fun j => c j*edgeLength f j)
  rw [one,one_mul] at kept
  unfold bill at *
  change (∑ j : Fin (G.nE+4), cornerCapacity c e r j*edgeLength (tagPin e red blue f) j)+edgeLength f e=_
  rw [Fin.sum_univ_add]
  simp only [cornerCapacity,Fin.addCases_left,Fin.addCases_right,ite_mul,zero_mul]
  have oldEdge (j) : edgeLength (tagPin e red blue f) (Fin.castAdd 4 j) = edgeLength f j := by simp [edgeLength,tagPin,tagNetwork]
  simp_rw [oldEdge]
  have pin (t) : f.val (G.terminal t)=natural t := f.property t
  cases r <;>
    simp [Fin.sum_univ_four,edgeLength,tagNetwork,tagPin,tagPair,pin,tagFee] at * <;> omega

/-- Store the three failed pairings' labels and an integer separator for
each pairing. The labels can be read from the original bounded solves. -/
structure Record (Q : FourFork G c v) (base : ℕ) where
  labels : Vector (Pinned G) 3
  strict : ∀ i : Fin 3, bill (queryCapacity (Q.permuted (permutation i))) labels[i] < base

private structure Read (P : FourFork G c v) where
  labels : Pinned G
  price : ℕ
  paid : price = bill (queryCapacity P) labels
  ops : ℕ

/-- This is the same label, bill and cost as one bounded scalar report.
The array of labels survives along with the bill. -/
private def read (hn : 0<n) (hm : 0<m) (P : FourFork G c v) : Read P :=
  let H := queryGraph P
  let d := queryCapacity P
  let ans := BoundedQuery.runPrices (G:=H) d (BoundedQuery.upper d) (BoundedQuery.le_upper d)
  let f := ans.value.witness hn hm d
  ⟨f,bill d f,rfl,ans.ops+128*(SparseNewton.QueryBudget.graphSize H)^2⟩

private theorem read_le (hn : 0<n) (hm : 0<m) (P : FourFork G c v) :
    (read hn hm P).price ≤ BoundedQuery.value hn hm c := by
  let W := fun H : Network n m => BoundedQuery.value (G:=H) hn hm
  exact (queryGraph_value P W (fun _ => BoundedQuery.exact_value hn hm)).le.trans
    (split_value_le W (fun _ => BoundedQuery.exact_value hn hm) P)

/-- The first successful pairing immediately returns. On the failed branch
all three labels were already computed by the required scalar calls and
are stored without re-solving. -/
def capture (hn : 0<n) (hm : 0<m) (Q : FourFork G c v) (base : ℕ)
    (old : BoundedQuery.value hn hm c=base) :
    Multiflow.AlgorithmArithmeticSparse.Work (Fin 3 ⊕ Record Q base) := by
  let P (i) := Q.permuted (permutation i)
  let a := read hn hm (P 0)
  if h0 : a.price=base then exact ⟨.inl 0,a.ops+1⟩ else
    let b := read hn hm (P 1)
    if h1 : b.price=base then exact ⟨.inl 1,a.ops+b.ops+2⟩ else
      let t := read hn hm (P 2)
      if h2 : t.price=base then exact ⟨.inl 2,a.ops+b.ops+t.ops+3⟩ else
        let labels := #v[a.labels,b.labels,t.labels]
        refine ⟨.inr ⟨labels,?_⟩,a.ops+b.ops+t.ops+3⟩
        intro i
        fin_cases i
        · exact a.paid ▸ lt_of_le_of_ne ((read_le hn hm (P 0)).trans_eq old) h0
        · exact b.paid ▸ lt_of_le_of_ne ((read_le hn hm (P 1)).trans_eq old) h1
        · exact t.paid ▸ lt_of_le_of_ne ((read_le hn hm (P 2)).trans_eq old) h2

/-- The extra work in the label-caching probe consists of the successful
prefix of at most three equality comparisons. -/
theorem capture_cost (hn : 0<n) (hm : 0<m) (Q : FourFork G c v) (base : ℕ)
    (old : BoundedQuery.value hn hm c=base) :
    let pay (i) := (BoundedQuery.scalarReport (G:=queryGraph (Q.permuted (permutation i))) hn hm
      (queryCapacity (Q.permuted (permutation i)))).ops
    (capture hn hm Q base old).ops ≤ pay 0+pay 1+pay 2+3 := by
  dsimp only
  let P (i) := Q.permuted (permutation i)
  change _ ≤ (read hn hm (P 0)).ops+(read hn hm (P 1)).ops+(read hn hm (P 2)).ops+3
  dsimp only [capture,P]
  split <;> (try split) <;> (try split) <;> dsimp only <;> omega

theorem capture_hit (hn : 0<n) (hm : 0<m) (Q : FourFork G c v) (base : ℕ)
    (old : BoundedQuery.value hn hm c=base) (j : Fin 3) (hit : (capture hn hm Q base old).value=.inl j) :
    queryScan (fun H => BoundedQuery.value (G:=H) hn hm) base Q=some j := by
  let q (i) := (read hn hm (Q.permuted (permutation i))).price
  change choose base q=some j
  by_cases h0 : q 0=base
  · simpa only [choose,h0,if_true,Option.some.injEq] using
      (show (0:Fin 3)=j by simpa only [capture,show (read hn hm (Q.permuted (permutation 0))).price=base from h0,dif_pos,Sum.inl.injEq] using hit)
  by_cases h1 : q 1=base
  · have eq : (1:Fin 3)=j := by
      change (read hn hm (Q.permuted (permutation 1))).price=base at h1
      change (read hn hm (Q.permuted (permutation 0))).price≠base at h0
      simpa only [capture,dif_neg h0,dif_pos h1,Sum.inl.injEq] using hit
    simp only [choose,h0,h1,if_true,if_false]; exact congrArg some eq
  by_cases h2 : q 2=base
  · have eq : (2:Fin 3)=j := by
      change (read hn hm (Q.permuted (permutation 2))).price=base at h2
      change (read hn hm (Q.permuted (permutation 1))).price≠base at h1
      change (read hn hm (Q.permuted (permutation 0))).price≠base at h0
      simpa only [capture,dif_neg h0,dif_neg h1,dif_pos h2,Sum.inl.injEq] using hit
    simp only [choose,h0,h1,h2,if_true,if_false]; exact congrArg some eq
  change (read hn hm (Q.permuted (permutation 2))).price≠base at h2
  change (read hn hm (Q.permuted (permutation 1))).price≠base at h1
  change (read hn hm (Q.permuted (permutation 0))).price≠base at h0
  simp only [capture,dif_neg h0,dif_neg h1,dif_neg h2,reduceCtorEq] at hit

/-- Checking a record costs endpoint reads for its three stored labels.
The tag fees at the two endpoints may raise the doubled bill by at most
four, the gain certified by the successful physical tag test. -/
def compatible {Q : FourFork G c v} {base} (R : Record Q base) (e : Fin G.nE)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) : Bool :=
  (List.finRange 3).all fun i =>
    decide (tagFee e red blue r R.labels[i] ≤ edgeLength R.labels[i] e+4)

/-- A certificate with the original physical bank shapes always passes
the numerical fee check, including both choices of pure color. -/
theorem bank_fee (e : Fin G.nE) (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool)
    (f : Pinned G) (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2)) :
    tagFee e red blue r f = edgeLength f e+4 := by
  obtain ⟨a,b⟩ := bank_fees red blue banks
  unfold gateFee at a b
  cases r
  · dsimp [tagFee,edgeLength]
    exact_mod_cast (show
      (siteDist (f.val (G.edge e).1) (natural (.inr (blue false))) : ℝ)+
      (siteDist (f.val (G.edge e).2) (natural (.inr (blue true))) : ℝ) =
      (siteDist (f.val (G.edge e).1) (f.val (G.edge e).2) : ℝ)+4 by linarith only [b])
  · dsimp [tagFee,edgeLength]
    exact_mod_cast (show
      (siteDist (f.val (G.edge e).1) (natural (.inl (red false))) : ℝ)+
      (siteDist (f.val (G.edge e).2) (natural (.inl (red true))) : ℝ) =
      (siteDist (f.val (G.edge e).1) (f.val (G.edge e).2) : ℝ)+4 by linarith only [a])

theorem compatible_of_banks {base} {Q : FourFork G c v} (R : Record Q base) (e : Fin G.nE)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool)
    (banks : ∀ i : Fin 3, TagRewards.BankShape red blue (R.labels[i].val (G.edge e).1)
      (R.labels[i].val (G.edge e).2)) : compatible R e red blue r=true := by
  apply List.all_eq_true.mpr
  intro i _
  exact decide_eq_true ((bank_fee e red blue r R.labels[i] (banks i)).le)

/-- Every pair of distinct core labels passes the tag check, independently
of the selected roots. A center label also passes against an equal center.
For a failed test between two core sites, the old labeling must have made
the edited edge monochromatic at a midpoint. -/
theorem core_fee (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) {u w : Site n m}
    (left : CoreSite u) (right : CoreSite w) (safe : u≠w ∨ u=.center) :
    let name (b : Bool) : Terminal n m := if r then .inl (red b) else .inr (blue b)
    siteDist u (natural (name false))+siteDist w (natural (name true)) ≤ siteDist u w+4 := by
  let name (b : Bool) : Terminal n m := if r then .inl (red b) else .inr (blue b)
  change siteDist u (natural (name false))+siteDist w (natural (name true)) ≤ siteDist u w+4
  have center (t : Terminal n m) : siteDist .center (natural t)=2 := by cases t <;> rfl
  have mid (a : Fin n) (b : Fin m) (t : Terminal n m) : siteDist (.midpoint a b) (natural t)≤3 := by
    cases t <;> simp only [natural,siteDist,leftPrice,rightPrice] <;> split <;> decide
  cases left with
  | center =>
    rw [center]
    cases right with
    | center => rw [center];change 2+2≤0+4;decide
    | midpoint a b => have h := mid a b (name true); change 2+_≤1+4;omega
  | midpoint a b =>
    have h := mid a b (name false)
    cases right with
    | center => rw [center]; change _+2≤1+4;omega
    | midpoint i j =>
      have g := mid i j (name true)
      have ne : ¬(a=i ∧ b=j) := by
        rintro ⟨rfl,rfl⟩
        rcases safe with z|z
        · exact z rfl
        · cases z
      rw [show siteDist (.midpoint a b) (.midpoint i j) = 2 from if_neg ne]
      omega

theorem compatible_of_core {base} {Q : FourFork G c v} (R : Record Q base) (e : Fin G.nE)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool)
    (safe : ∀ i : Fin 3, let f := R.labels[i]
      CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2) ∧
      (f.val (G.edge e).1 ≠ f.val (G.edge e).2 ∨ f.val (G.edge e).1=.center)) :
    compatible R e red blue r=true := by
  apply List.all_eq_true.mpr
  intro i _
  obtain ⟨l,h,eq⟩ := safe i
  exact decide_eq_true (core_fee red blue r l h eq)

/-- Following a passed pure-tag test, all three remote fork perturbations
still fail when their stored witnesses pass the endpoint check. -/
theorem retained (hn : 0<n) (hm : 0<m) (Q : FourFork G c v) (base : ℕ) (R : Record Q base)
    (e : Fin G.nE) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool)
    (far : v≠(G.edge e).1 ∧ v≠(G.edge e).2) (u w : Site n m)
    (passed : UnitEdgeDecision.test (G:=G) u w base (BoundedQuery.value (G:=tagNetwork e red blue) hn hm)
      c e r = true) (kept : compatible R e red blue r = true) :
    let H := tagNetwork e red blue
    let d := cornerCapacity c e r
    queryScan (fun T => BoundedQuery.value (G:=T) hn hm) (BoundedQuery.value (G:=H) hn hm d)
      (carry Q e red blue r far) = none := by
  obtain ⟨_,ge⟩ := Bool.and_eq_true_iff.mp passed
  have gain := of_decide_eq_true ge
  apply (choose_none _ _).mpr
  intro i
  let P := Q.permuted (permutation i)
  let A := (carry Q e red blue r far).permuted (permutation i)
  let f := R.labels[i]
  have strict := R.strict i
  have old := bill_split P f
  have new := bill_split A (tagPin e red blue f)
  have offset := bill_tag e one red blue r f
  have starEq : star A (tagPin e red blue f) = star P f := rfl
  have chordEq : chords A (tagPin e red blue f) = chords P f := rfl
  rw [starEq,chordEq] at new
  have localFee := of_decide_eq_true (List.all_eq_true.mp kept i (List.mem_finRange i))
  have cheap := (minimum_iff _ _).mp (BoundedQuery.labels_minimize (G:=queryGraph A) hn hm
    (queryCapacity A)) (tagPin e red blue f)
  change BoundedQuery.value (G:=queryGraph A) hn hm (queryCapacity A) ≤ _ at cheap
  change bill (queryCapacity P) f < base at strict
  change tagFee e red blue r f ≤ edgeLength f e+4 at localFee
  exact (by omega : BoundedQuery.value (G:=queryGraph A) hn hm (queryCapacity A) <
    BoundedQuery.value (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r)).ne

/-- A stored positive-edge witness also remains optimal after the tagged
edit if its two endpoint labels pass the same local fee check. The full
label is reused for every surviving edge it prices. -/
theorem positive_witness (hn : 0<n) (hm : 0<m) (f : Pinned G) (base : ℕ)
    (old : bill c f=base) (e : Fin G.nE) (one : c e=1) (red : Bool→Fin n)
    (blue : Bool→Fin m) (r : Bool) (u w : Site n m)
    (passed : UnitEdgeDecision.test (G:=G) u w base (BoundedQuery.value (G:=tagNetwork e red blue) hn hm)
      c e r = true) (fee : tagFee e red blue r f ≤ edgeLength f e+4) :
    tagPin e red blue f ∈ minimizers (tagNetwork e red blue) (cornerCapacity c e r) ∧
      ∀ j : Fin G.nE, edgeLength (tagPin e red blue f) (j.castAdd 4)=edgeLength f j := by
  obtain ⟨_,ge⟩ := Bool.and_eq_true_iff.mp passed
  have gain := of_decide_eq_true ge
  have eq := bill_tag e one red blue r f
  apply And.intro _ (fun j => by simp [edgeLength,tagPin,tagNetwork])
  apply (minimum_iff ..).mpr
  intro g
  have cheap := (minimum_iff _ _).mp (BoundedQuery.labels_minimize (G:=tagNetwork e red blue)
    hn hm (cornerCapacity c e r)) g
  change BoundedQuery.value (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r) ≤ _ at cheap
  omega

/-- Stored records are indexed by the physical vertex owning the fork. -/
abbrev Table (G : Network n m) (c : Fin G.nE→ℕ) (base : ℕ) :=
  (v : Fin G.nV) → Option (Σ Q : FourFork G c v, Record Q base)

def rejected {base} (tab : Table G c base) (e : Fin G.nE) (red : Bool→Fin n) (blue : Bool→Fin m)
    (r : Bool) : Finset (Fin G.nV) :=
  Finset.univ.filter fun v => (tab v).elim false (fun a => !(compatible a.2 e red blue r)) = true

def requeue {base} (tab : Table G c base) (pending : Finset (Fin G.nV)) (e : Fin G.nE)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) :=
  pending ∪ ({(G.edge e).1,(G.edge e).2} ∪ rejected tab e red blue r)

theorem requeue_card {base} (tab : Table G c base) (pending : Finset (Fin G.nV)) (e : Fin G.nE)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) :
    (requeue tab pending e red blue r).card ≤ pending.card+2+(rejected tab e red blue r).card := by
  have endpts := Finset.card_insert_le (G.edge e).1 ({(G.edge e).2} : Finset _)
  rw [Finset.card_singleton] at endpts
  have inner := Finset.card_union_le ({(G.edge e).1,(G.edge e).2} : Finset _) (rejected tab e red blue r)
  have outer := Finset.card_union_le pending (({(G.edge e).1,(G.edge e).2} : Finset _) ∪ rejected tab e red blue r)
  unfold requeue;omega

/-- Every stored record omitted from the actual updated queue still
certifies the three failures at the new base value. -/
theorem skip (hn : 0<n) (hm : 0<m) {base} (tab : Table G c base) (pending : Finset (Fin G.nV))
    (Q : FourFork G c v) (R : Record Q base) (stored : tab v=some ⟨Q,R⟩) (e : Fin G.nE)
    (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) (u w : Site n m)
    (passed : UnitEdgeDecision.test (G:=G) u w base (BoundedQuery.value (G:=tagNetwork e red blue) hn hm)
      c e r = true) (silent : v∉requeue tab pending e red blue r) :
    ∃ far : v≠(G.edge e).1 ∧ v≠(G.edge e).2,
      queryScan (fun H => BoundedQuery.value (G:=H) hn hm)
        (BoundedQuery.value (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r))
        (carry Q e red blue r far)=none := by
  have off : v∉({(G.edge e).1,(G.edge e).2} : Finset _) :=
    fun h => silent (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have ok : v∉rejected tab e red blue r :=
    fun h => silent (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have far : v≠(G.edge e).1 ∧ v≠(G.edge e).2 := by simpa using off
  have good : compatible R e red blue r=true := by
    simpa [rejected,stored] using ok
  exact ⟨far,retained hn hm Q base R e one red blue r far u w passed good⟩

end Multiflow.DoubleClique.Island.PureTagForkCache
