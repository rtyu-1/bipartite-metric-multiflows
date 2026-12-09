import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkPhaseSchedule
import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-! A common physical size for stable-ID four-arm splits and pure tags.
Both edits release at least two units even when dead slots remain allocated. -/
namespace Multiflow.DoubleClique.Island.ForkTagPotential
open ForkValueScan
open private erase_sum from Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV}

private def ordinary (G : Network n m) (v : Fin G.nV) : Bool :=
  decide (∀ t : Terminal n m, v≠G.terminal t)

def mass (G : Network n m) (c : Fin G.nE→ℕ) : ℕ :=
  ∑ e, if ordinary G (G.edge e).1 && ordinary G (G.edge e).2 then c e else 0

theorem mass_eq (G : Network n m) (c : Fin G.nE→ℕ) : mass G c=ordinaryMass G c := by
  classical
  unfold mass ordinaryMass
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : IsOrdinaryEdge G e <;>
    simp [IsOrdinaryEdge] at h <;> simp [ordinary,IsOrdinaryEdge,h]

/-- For a unit-capacity graph the weighted sum counts precisely the live
ordinary-to-ordinary physical edge IDs. -/
theorem unit_mass (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀ e,c e≤1) :
    mass G c = (Finset.univ.filter (fun e =>
      (ordinary G (G.edge e).1 && ordinary G (G.edge e).2) = true ∧ 0 < c e)).card := by
  rw [Finset.card_filter]
  unfold mass
  apply Finset.sum_congr rfl
  intro e _
  have cap := unit e
  by_cases h : (ordinary G (G.edge e).1 && ordinary G (G.edge e).2) = true
  · by_cases pos : 0 < c e <;> simp only [h,if_true,true_and,pos,if_false] <;> omega
  · simp [h]

/-- Ordinary-to-ordinary live capacity receives eight additional units
on top of the stable-ID fork-phase size. -/
def size (G : Network n m) (c : Fin G.nE→ℕ) := ForkPhaseSchedule.size G c+8*mass G c

theorem mass_le (G : Network n m) (c : Fin G.nE→ℕ) : mass G c≤∑ e,c e :=
  Finset.sum_le_sum (fun e _ => by split <;> omega)

theorem unit_bound (G : Network n m) (c : Fin G.nE→ℕ) (unit : ∀ e,c e≤1) :
    size G c ≤ 1+G.nV+11*G.nE := by
  have edges : ∑ e,c e ≤ G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => unit e)).trans_eq (by simp)
  have old := ForkPhaseSchedule.size_unit G c unit
  have ord := (mass_le G c).trans edges
  unfold size;omega

/-- Each new chord pays for one former ordinary-to-ordinary arm when
either of its ends is ordinary. Its other arm, if ordinary, accounts for
the live chord itself. -/
def ordinaryPairs (P : FourFork G c v) : ℕ :=
  ∑ j : Fin 2, if ordinary G (P.neighbor (j,false)) || ordinary G (P.neighbor (j,true)) then 1 else 0

theorem split_mass (P : FourFork G c v) :
    mass (queryGraph P) (queryCapacity P)+ordinaryPairs P=mass G c := by
  let flag (e : Fin G.nE) := ordinary G (G.edge e).1 && ordinary G (G.edge e).2
  let q (e : Fin G.nE) : ℕ := if flag e then 1 else 0
  have total : mass G c=∑ e,c e*q e := by simp [mass,q,flag,mul_ite]
  rw [total,←P.asRows.sum_partition q]
  change (∑ j : Fin (G.nE+2), if ordinary (queryGraph P) ((queryGraph P).edge j).1 &&
      ordinary (queryGraph P) ((queryGraph P).edge j).2 then queryCapacity P j else 0)+_=_
  rw [Fin.sum_univ_add,Nat.add_assoc]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro e _
    simp only [queryCapacity,queryGraph,Fin.addCases_left]
    change (if flag e then (if ForkRows.kept (v:=v) e then c e else 0) else 0)=
        (if ForkRows.kept (v:=v) e then c e*q e else 0)
    by_cases live : ForkRows.kept (v:=v) e <;> cases h : flag e <;> simp [q,live,h]
  · have arm (i) : q (P.arm i) = if ordinary G (P.neighbor i) then 1 else 0 := by
      have ord : ordinary G v=true := decide_eq_true P.ordinary
      rcases P.joined i with h|h <;> simp [q,flag,h,ord]
    change (_:ℕ)+_=∑ i,q (P.arm i)
    simp_rw [arm]
    rw [Fintype.sum_prod_type]
    unfold ordinaryPairs
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    simp only [queryGraph,queryCapacity,Fin.addCases_right]
    change (if (ordinary G (P.neighbor (j,false)) && ordinary G (P.neighbor (j,true))) then 1 else 0)+
      (if (ordinary G (P.neighbor (j,false)) || ordinary G (P.neighbor (j,true))) then 1 else 0)=_
    cases ordinary G (P.neighbor (j,false)) <;> cases ordinary G (P.neighbor (j,true)) <;> decide

theorem split_exact (P : FourFork G c v) :
    size (queryGraph P) (queryCapacity P)+2+8*ordinaryPairs P=size G c := by
  have drop := ForkPhaseSchedule.size_split P
  have massDrop := split_mass P
  unfold size;omega

theorem split_drop (P : FourFork G c v) :
    size (queryGraph P) (queryCapacity P)+2 ≤ size G c := by
  have := split_exact P;omega

/-- The two live unit tags replace one old capacity. The other two
appended tag slots are still present in the physical graph. -/
theorem tag_capacity (e : Fin G.nE) (r : Bool) :
    (∑ j,cornerCapacity c e r j)+c e=(∑ j,c j)+2 := by
  have old := erase_sum e c
  rw [Fin.sum_univ_add]
  cases r <;> simp only [cornerCapacity,Fin.addCases_left,Fin.addCases_right,if_true,if_false,
    Bool.false_eq_true,Fin.sum_univ_four] <;>
    change ((∑ i, if i=e then 0 else c i)+2)+c e=(∑ i,c i)+2 <;> omega

theorem tag_drop (e : Fin G.nE) (unit : c e=1) (ord : IsOrdinaryEdge G e)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) :
    size (tagNetwork e red blue) (cornerCapacity c e r)+2=size G c := by
  have cap := tag_capacity (c:=c) e r
  have old := corner_ordinary_mass c e ord red blue r
  rw [unit] at cap old
  unfold size
  rw [mass_eq,mass_eq]
  change (1+G.nV+(G.nE+4)+2*(∑ j,cornerCapacity c e r j))+
    8*ordinaryMass (tagNetwork e red blue) (cornerCapacity c e r)+2=
    (1+G.nV+G.nE+2*(∑ j,c j))+8*ordinaryMass G c
  omega

/-- A sequence of physical edits, indexed by its exact numbers of splits and
pure tags. Each successor state is the graph and capacities of that edit. -/
inductive Trace {n m : ℕ} : (G : Network n m) → (Fin G.nE → ℕ) →
    (H : Network n m) → (Fin H.nE → ℕ) → ℕ → ℕ → Type
  | stop {G c} : Trace G c G c 0 0
  | fork {G c H z v f t} (P : FourFork G c v)
      (next : Trace (queryGraph P) (queryCapacity P) H z f t) :
      Trace G c H z (f+1) t
  | tag {G c H z f t} (e : Fin G.nE) (unit : c e = 1) (ord : IsOrdinaryEdge G e)
      (red : Bool → Fin n) (blue : Bool → Fin m) (r : Bool)
      (next : Trace (tagNetwork e red blue) (cornerCapacity c e r) H z f t) :
      Trace G c H z f (t+1)

/-- Two units pay for each actual edit in an arbitrarily interleaved trace. -/
theorem Trace.edit_bound {H : Network n m} {z : Fin H.nE → ℕ} {f t : ℕ}
    (path : Trace G c H z f t) : size H z + 2*(f+t) ≤ size G c := by
  induction path with
  | stop => simp
  | fork P _ ih => have drop := split_drop P; omega
  | tag e unit ord red blue r _ ih => have drop := tag_drop e unit ord red blue r; omega

theorem Trace.unit_bound {H : Network n m} {z : Fin H.nE → ℕ} {f t : ℕ}
    (path : Trace G c H z f t) (unit : ∀ e,c e≤1) :
    2*(f+t) ≤ size G c ∧ size G c ≤ 1+G.nV+11*G.nE := by
  exact ⟨(Nat.le_add_left _ _).trans path.edit_bound, ForkTagPotential.unit_bound G c unit⟩

end Multiflow.DoubleClique.Island.ForkTagPotential
