import Multiflow.Algorithm.PathRecovery.DoubleCliquePairRowsRead

/-! Reconstruct grid counts on the stable physical IDs of a successful
four-way split. Each appended chord records its two parent arms. The
multiplicity of a child row is carried through all cuts without expansion. -/
namespace Multiflow.DoubleClique.Island.ForkCountRead
open GeneratorAssembly GeneratorChannels ForkValueScan EdgePriceQuery
open private preceding oriented oriented_walk oriented_cost cost cost_count stock_bill used_sum from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedRead
open private append_walk from Multiflow.Existence.Splitting.DoubleCliqueFourValentWiring
open private total total_mono value_packetStock load_packetStock from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagStock
open private optimal_value from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkValueScan
open private ticks degree_ticks from Multiflow.Existence.Splitting.DoubleCliqueForkRows

variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
variable (P : FourFork G c v)

private def leg (f : Fin (queryGraph P).nE) : Expansion G :=
  Fin.addCases (fun e => ⟨(G.edge e).1,(G.edge e).2,[(e,(G.edge e).2)],⟨.inl rfl,rfl⟩⟩)
    (fun i => ⟨P.neighbor (i,false),P.neighbor (i,true),
      [(P.arm (i,false),v),(P.arm (i,true),P.neighbor (i,true))],
      ⟨(P.joined _).symm,P.joined _,rfl⟩⟩) f

private theorem ends (f : Fin (queryGraph P).nE) :
    (queryGraph P).edge f = ((leg P f).src,(leg P f).dst) := by
  refine Fin.addCases (fun e => ?_) (fun i => ?_) f <;> simp [leg,queryGraph]

private abbrev Steps (H : Network n m) := List (Fin H.nE × Fin H.nV)

private def expand (xs : Steps (queryGraph P)) : Steps G :=
  xs.flatMap fun z => oriented G (leg P z.1) z.2

private theorem expand_walk {u t} {xs : Steps (queryGraph P)}
    (walk : (queryGraph P).WalksTo u xs t) : G.WalksTo u (expand P xs) t := by
  induction xs generalizing u with
  | nil => exact walk
  | cons z xs ih =>
    have join := walk.1
    unfold Network.Joins at join
    rw [ends] at join
    exact append_walk (oriented_walk G _ join) (ih walk.2)

private def legCost (e : Fin G.nE) (xs : Steps G) : ℕ :=
  (xs.map fun a => if a.1=e then 1 else 0).sum

private theorem expand_cost (xs : Steps (queryGraph P)) (e : Fin G.nE) :
    legCost e (expand P xs) = (xs.map fun z => (leg P z.1).bill G e).sum := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change legCost e (oriented G (leg P z.1) z.2 ++ expand P xs) = _
    have both (l r : Steps G) : legCost e (l++r)=legCost e l+legCost e r := by simp [legCost]
    have legPrice : legCost e (oriented G (leg P z.1) z.2)=(leg P z.1).bill G e :=
      oriented_cost G _ _ _
    rw [both,legPrice,ih]
    rfl

private theorem leg_capacity (e : Fin G.nE) :
    (∑ f : Fin (queryGraph P).nE, (queryCapacity P f)*(leg P f).bill G e)≤c e :=
  PairRowsRead.leg_capacity P.asRows e

def readWithWork (rows : Counts (queryGraph P)) : Counts G × ℕ := PairRowsRead.readWithWork P.asRows rows

def read (rows : Counts (queryGraph P)) : Counts G := (readWithWork P rows).1

theorem read_positive (rows : Counts (queryGraph P)) (h : ∀ a∈rows,0<a.2) :
    ∀ z∈read P rows,0<z.2 := PairRowsRead.read_positive P.asRows rows h

theorem read_work (hk : 0<k) (rows : Counts (queryGraph P)) (positive : ∀ a∈rows,0<a.2)
    (unit : ∀ e,c e≤1) (fit : Feasible _ (queryCapacity P) (interpret k rows)) :
    (readWithWork P rows).2 ≤ G.nV*(n+m)+(G.nV+15)*(k*(G.nE+2)) :=
  PairRowsRead.read_work P.asRows hk rows positive unit fit

theorem read_feasible (rows : Counts (queryGraph P)) (fit : Feasible _ (queryCapacity P) (interpret k rows)) :
    Feasible G c (interpret k (read P rows)) ∧ value (interpret k rows)≤value (interpret k (read P rows)) :=
  PairRowsRead.read_feasible P.asRows rows fit

/-- A successful scalar test and a particular child optimum yield the actual
grid counts on the parent, with their original physical edge identifiers. -/
def recover (W : (H : Network n m) → (Fin H.nE → ℕ) → ℕ) (exactW : ∀ H, ExactValue H (W H))
    (dual : ∀ H : Network n m, PinnedDuality H) (same : W (queryGraph P) (queryCapacity P)=W G c)
    (rows : Counts (queryGraph P)) (opt : Optimal _ (queryCapacity P) (interpret k rows)) :
    {out : Counts G // Optimal G c (interpret k out)} :=
  PairRowsRead.recover P.asRows W exactW dual same rows opt

theorem degree_at (x : Fin G.nV) : degree (queryGraph P) (queryCapacity P) x=if x=v then 0 else degree G c x :=
  PairRowsRead.degree_at P.asRows x

theorem innerEuler (even : InnerEuler G c) : InnerEuler (queryGraph P) (queryCapacity P) :=
  PairRowsRead.innerEuler P.asRows even

end Multiflow.DoubleClique.Island.ForkCountRead
