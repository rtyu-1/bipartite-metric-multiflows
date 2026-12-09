import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryProper

/-! Build a real assembly from matched copies, local middle records, and
their incoming and outgoing mass marginals. No original-network bank or
center walk is required as an input. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Sewing RealSewing Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {I J : Type}
  (base : I → Fin G.nV) (seg : (i : I) → Segment G (zeroComponent G c (base i)))
  (root : I → Terminal n m) (d : I → ℕ)

def Arm.terminalBank {U : Finset (Fin G.nV)} (a : Arm G U) : Segment G U :=
  ⟨a,a,.nil a.gate⟩

/-- A middle edge or a segment within a neutral island. At either end
the bank can meet the segment across a sleeve or at its own gate. -/
inductive CenterRecord (i j : I) (L : ℕ) where
  | seam (disj : Disjoint (zeroComponent G c (base i)) (zeroComponent G c (base j)))
      (same : (seg i).first.key = (seg j).first.key)
      (length : d i + Island.cutLength c (seg i).first.edge + d j = L)
  | neutral (v : Fin G.nV) (P : Segment G (zeroComponent G c v))
      (di : Disjoint (zeroComponent G c (base i)) (zeroComponent G c v))
      (dj : Disjoint (zeroComponent G c (base j)) (zeroComponent G c v))
      (mi : (seg i).first.key = P.first.key) (mj : (seg j).first.key = P.last.key)
      (length : d i + (Island.cutLength c (seg i).first.edge + Island.cutLength c (seg j).first.edge) + d j = L)
  | neutralLeft (v : Fin G.nV) (P : Segment G (zeroComponent G c v))
      (di : Disjoint (zeroComponent G c (base i)) (zeroComponent G c v))
      (mi : (seg i).first.key = P.first.key) (right : P.last.gate.val = (seg j).first.gate.val)
      (length : d i + Island.cutLength c (seg i).first.edge + d j = L)
  | neutralRight (v : Fin G.nV) (P : Segment G (zeroComponent G c v))
      (left : P.first.gate.val = (seg i).first.gate.val)
      (dj : Disjoint (zeroComponent G c (base j)) (zeroComponent G c v))
      (mj : (seg j).first.key = P.last.key)
      (length : d i + Island.cutLength c (seg j).first.edge + d j = L)
  | internal (v : Fin G.nV) (P : Segment G (zeroComponent G c v))
      (left : P.first.gate.val = (seg i).first.gate.val)
      (right : P.last.gate.val = (seg j).first.gate.val) (length : d i + d j = L)

noncomputable def CenterRecord.walk {i j : I} {L : ℕ} (z : CenterRecord base seg d i j L) :
    Walk G (seg i).first.gate.val (seg j).first.gate.val := by
  cases z with
  | seam disj same len => exact (seg i).first.across (seg j).first disj same
  | neutral v P di dj mi mj len =>
    exact (((seg i).first.across P.first di mi).append P.core.original).append
      ((seg j).first.across P.last dj mj).reverse
  | neutralLeft v P di mi right len =>
    exact (((seg i).first.across P.first di mi).append P.core.original).castEnd right
  | neutralRight v P left dj mj len =>
    exact (P.core.original.reverse.castEnd left).reverse.append
      ((seg j).first.across P.last dj mj).reverse
  | internal v P left right len => exact (P.core.original.reverse.castEnd left).reverse.castEnd right

theorem CenterRecord.price {i j : I} {L : ℕ} (z : CenterRecord base seg d i j L) :
    d i + (z.walk base seg d).price (Island.cutLength c) + d j = L := by
  cases z with
  | seam disj same len => simpa [walk] using len
  | neutral v P di dj mi mj len => simpa [walk,P.core.zero_price] using len
  | neutralLeft v P di mi right len => simpa [walk,P.core.zero_price] using len
  | neutralRight v P left dj mj len => simpa [walk,P.core.zero_price] using len
  | internal v P left right len => simpa [walk,P.core.zero_price] using len

private theorem across_zero {u v : Fin G.nV} (a : Arm G (zeroComponent G c u))
    (b : Arm G (zeroComponent G c v)) (disj : Disjoint (zeroComponent G c u) (zeroComponent G c v))
    (same : a.key = b.key) : (a.across b disj same).price (terminalFee G) = 0 := by
  simp [fee_join a.joins,(a.opposite b disj same).1,
    mark_ordinary (zeroComponent_ordinary G c a.gate.property),
    mark_ordinary (zeroComponent_ordinary G c b.gate.property)]

theorem CenterRecord.ordinary {i j : I} {L : ℕ} (z : CenterRecord base seg d i j L) :
    (z.walk base seg d).price (terminalFee G) = 0 := by
  cases z with
  | seam disj same len => exact across_zero _ _ disj same
  | neutral v P di dj mi mj len =>
    simp only [walk,Walk.price_append,Walk.price_reverse,across_zero,P.core.fee_zero,Nat.zero_add]
  | neutralLeft v P di mi right len =>
    simpa [walk,P.core.fee_zero] using across_zero (seg i).first P.first di mi
  | neutralRight v P left dj mj len =>
    simpa [walk,P.core.fee_zero] using across_zero (seg j).first P.last dj mj
  | internal v P left right len => simp [walk,P.core.fee_zero]

def PortMatch.target {i : I} (l : PortMatch base seg root d i) : Option I :=
  match l with | .terminal .. => none | .sleeve j .. => some j

variable [Fintype I] [DecidableEq I] [Fintype J] {A : I → Type} [∀ i, Fintype (A i)]
  (link : ∀ i, A i → PortMatch base seg root d i) (mass : I → ℝ) (pos : ∀ i, 0 < mass i)
  (share : (i : I) → A i → ℝ) (nn : ∀ i a, 0 ≤ share i a) (row : ∀ i, ∑ a, share i a = mass i)
  (N : ℕ) (left right : J → I) (weight : J → ℝ) (wnn : ∀ j, 0 ≤ weight j)
  (center : ∀ j, CenterRecord base seg d (left j) (right j) (N * dist (root (left j)) (root (right j))))
  (column : ∀ k, entrances left right weight k +
    (∑ i, ∑ a, if (link i a).target base seg root d = some k then share i a else 0) = mass k)

noncomputable def assemblyOfMatches :
    Assembly (realSystemOfMatches base seg root d link mass pos share nn row) J N where
  left := left
  right := right
  centerWeight := weight
  nonneg := wnn
  mass := mass
  middle j := (center j).walk base seg d
  tight j := (center j).price base seg d
  balance k := by
    rw [← column k]
    apply congrArg (_ + ·)
    apply Fintype.sum_congr
    intro i
    apply Fintype.sum_congr
    intro a
    have amount : mass i * (share i a / mass i) = share i a := by
      rw [mul_comm,div_mul_cancel₀ _ (pos i).ne']
    simp only [next,realSystemOfMatches,amount]
    cases link i a <;> simp [PortMatch.toStep,PortMatch.target]

theorem assemblyOfMatches_proper (different : ∀ j, root (left j) ≠ root (right j)) :
    let P := assemblyOfMatches base seg root d link mass pos share nn row N left right weight wnn center column
    ∀ z ∈ P.journeys, z.2.Proper := by
  apply Assembly.proper_of_banks _ (physical_banks_one_terminal base seg root d link mass pos share nn row)
  · exact fun j => (center j).ordinary base seg d
  · exact different

omit [Fintype I] [DecidableEq I] in
/-- A record always traverses its own internal walk and root-facing arm,
irrespective of which matched continuation is selected. -/
theorem physical_fragment_price (l : Fin G.nE → ℕ) (i : I) (a : A i) :
    fragmentPrice (realSystemOfMatches base seg root d link mass pos share nn row) l ⟨i,a⟩ =
      (seg i).toOutside.price l := by
  simp only [fragmentPrice,realSystemOfMatches]
  cases link i a <;> simp [PortMatch.toStep]

omit [Fintype I] [DecidableEq I] in
/-- Summing over continuations removes all dependence on the split of the
matching. This applies equally to the ordinary and red-colored edge bill. -/
theorem bank_bill (l : Fin G.nE → ℕ) (i : I) (mark : ℝ) :
    let S := realSystemOfMatches base seg root d link mass pos share nn row
    (∑ a, mass i * S.prob i a * (mark * (fragmentPrice S l ⟨i,a⟩ : ℝ))) =
      mass i * (mark * ((seg i).toOutside.price l : ℝ)) := by
  dsimp only
  simp_rw [physical_fragment_price base seg root d link mass pos share nn row l i]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  simp [System.total]

noncomputable def centerBankBill (l : Fin G.nE → ℕ) (mark : Terminal n m → ℝ) : ℝ :=
  (∑ j, weight j * (((center j).walk base seg d).price l * mark (root (left j)))) +
    ∑ i, mass i * (mark (root i) * ((seg i).toOutside.price l : ℝ))

/-- Every feasibility check reduces to the received local records once,
including the two physical arms of a neutral center. -/
theorem assemblyOfMatches_edgeMass (e : Fin G.nE) :
    let P := assemblyOfMatches base seg root d link mass pos share nn row N left right weight wnn center column
    P.edgeMass e = centerBankBill base seg root d mass N left right weight center
      (fun f => if f = e then 1 else 0) (fun _ => 1) := by
  let l := fun f : Fin G.nE => if f = e then 1 else 0
  simp only [Assembly.edgeMass,assemblyOfMatches,centerBankBill,mul_one,one_mul]
  apply congrArg (_ + ·)
  apply Fintype.sum_congr
  intro i
  simpa only [one_mul] using bank_bill base seg root d link mass pos share nn row l i 1

/-- The original positive sleeve red coordinate is determined just by the
weights, physical middle records and root-facing records. The coupling
matrix, path distribution and loop-erasure choices have disappeared. -/
theorem assemblyOfMatches_red (dual : PinnedDuality G) (hN : 0 < N)
    (adm : Admissible G (fun e => (Island.cutLength c e : ℝ) / N))
    (different : ∀ j, root (left j) ≠ root (right j))
    (cap : ∀ e, centerBankBill base seg root d mass N left right weight center
      (fun f => if f = e then 1 else 0) (fun _ => 1) ≤ c e)
    (full : ∀ e, 0 < Island.cutLength c e → centerBankBill base seg root d mass N left right weight center
      (fun f => if f = e then 1 else 0) (fun _ => 1) = c e)
    (e : Fin G.nE) (ord : Island.IsOrdinaryEdge G e) (posE : 0 < Island.cutLength c e)
    (core : ∀ f ∈ Island.minimizers G c,
      CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2)) :
    let P := assemblyOfMatches base seg root d link mass pos share nn row N left right weight wnn center column
    Island.tagColorLoad (routeStock P.journeys) e (fun r => Island.terminalBlue r.src) false =
      centerBankBill base seg root d mass N left right weight center (fun f => if f = e then 1 else 0)
        (fun s => if !Island.terminalBlue s then 1 else 0) := by
  let P := assemblyOfMatches base seg root d link mass pos share nn row N left right weight wnn center column
  have loads := assemblyOfMatches_edgeMass base seg root d link mass pos share nn row N left right weight wnn center column
  have proper := assemblyOfMatches_proper base seg root d link mass pos share nn row N left right weight wnn center column different
  have h := P.red_sleeve c dual rfl hN adm (fun e => (loads e).trans_le (cap e))
    (fun e he => (loads e).trans (full e he)) (fun z hz _ => proper z hz) e ord posE core
  dsimp only at h ⊢
  rw [h]
  unfold centerBankBill
  apply congrArg (_ + ·)
  apply Fintype.sum_congr
  intro i
  exact bank_bill base seg root d link mass pos share nn row (fun f => if f = e then 1 else 0) i _

private theorem CoreWalk.positive_edge_free {v : Fin G.nV} {u t : ↥(zeroComponent G c v)}
    (w : CoreWalk G _ u t) {e : Fin G.nE} (priced : 0 < Island.cutLength c e) :
    w.original.price (fun f => if f = e then 1 else 0) = 0 := by
  rw [w.price_original]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have ends := w.internal_key z hz
  have zero := zero_of_internal_edge G c v z.1 ends.1 ends.2
  have different : z.1 ≠ e := by
    intro equal
    exact priced.ne' (equal ▸ zero)
  simp [different]

theorem Segment.positive_edge_bill {v : Fin G.nV} (P : Segment G (zeroComponent G c v))
    {e : Fin G.nE} (priced : 0 < Island.cutLength c e) :
    P.toOutside.price (fun f => if f = e then 1 else 0) = if P.last.edge = e then 1 else 0 := by
  simp [toOutside,Walk.price,P.core.positive_edge_free priced]

/-- Only sides that cross a physical sleeve contribute to the sleeve bill.
The interior of every island contributes zero to positive sleeves. -/
noncomputable def CenterRecord.sleeveHits {i j : I} {L : ℕ} (z : CenterRecord base seg d i j L) (e : Fin G.nE) : ℕ :=
  match z with
  | .seam .. => if (seg i).first.edge = e then 1 else 0
  | .neutral .. =>
    (if (seg i).first.edge = e then 1 else 0) + (if (seg j).first.edge = e then 1 else 0)
  | .neutralLeft .. => if (seg i).first.edge = e then 1 else 0
  | .neutralRight .. => if (seg j).first.edge = e then 1 else 0
  | .internal .. => 0

omit [Fintype I] [DecidableEq I] in
theorem CenterRecord.positive_edge_bill {i j : I} {L : ℕ} (z : CenterRecord base seg d i j L)
    {e : Fin G.nE} (priced : 0 < Island.cutLength c e) :
    (z.walk base seg d).price (fun f => if f = e then 1 else 0) = z.sleeveHits base seg d e := by
  cases z <;> simp [walk,sleeveHits,CoreWalk.positive_edge_free _ priced]

omit [DecidableEq I] in
theorem centerBankBill_positive {e : Fin G.nE} (priced : 0 < Island.cutLength c e)
    (mark : Terminal n m → ℝ) :
    centerBankBill base seg root d mass N left right weight center (fun f => if f = e then 1 else 0) mark =
      (∑ j, weight j * (((center j).sleeveHits base seg d e : ℝ) * mark (root (left j)))) +
        ∑ i, mass i * (mark (root i) * (if (seg i).last.edge = e then 1 else 0)) := by
  simp [centerBankBill,CenterRecord.positive_edge_bill _ _ _ _ priced,
    Segment.positive_edge_bill _ priced,apply_ite (fun k : ℕ => (k : ℝ))]

end Multiflow.DoubleClique.CutParity.Recovery
