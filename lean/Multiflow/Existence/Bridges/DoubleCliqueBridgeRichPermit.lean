import Multiflow.Existence.Bridges.DoubleCliqueBridgeForkAllocation
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeMassOrder

/-! A permissive large tag can be certified before its solution is known.
When the small shore is rich, its saturated untagged table handles distinct
large endpoints, and an unchanged small tagged packet handles equal endpoints. -/
namespace Multiflow.DoubleClique.Island.BridgeRichPermit

open AlgorithmArithmeticSparse GeneratorAssembly ForkValueScan OptimizedPricing BridgeSew BridgeRouting
open BridgeSparseProbe BridgePacketRead BridgePacketTransfer
open private sameColor far_symm from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSchedule
open private fresh linkLeft from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
open private step disjoint from Multiflow.Existence.Bridges.DoubleCliqueBridgeForkPackets
open private incident_keep from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeRepair
open private arm slot from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeTagForkPrice
variable {n m : ℕ} {G : Network n m} {c a b : Fin G.nE→ℕ} {v x y : Fin G.nV} {P Q : Tight n m}

private theorem used_old (D : FourFork G c v) (r : Route G) (j : Fin G.nE) :
    (BridgeForkPackets.route D r).uses (j.castAdd 2)=r.uses j := by
  apply Bool.eq_iff_iff.mpr
  simp only [Route.uses,List.contains_iff_mem,BridgeForkPackets.route,List.map_map]
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨i,hi,Fin.castAdd_injective G.nE 2 eq⟩
  · intro h
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨i,hi,congrArg (Fin.castAdd 2) eq⟩

private theorem used_new (D : FourFork G c v) (r : Route G) (j : Fin 2) :
    (BridgeForkPackets.route D r).uses (j.natAdd G.nE)=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [Route.uses,BridgeForkPackets.route,List.map_map] at hit
  obtain ⟨i,_,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
  exact disjoint i.1 j eq

/-- Preserve the actual small bank rows through two new chord positions. -/
def moveFull (D : FourFork G c v) (F : Full G a) :
    Full (queryGraph D) (BridgeForkPackets.capacity D a) := by
  let rows := F.val.map fun z => (BridgeForkPackets.route D z.1,z.2)
  refine ⟨rows,⟨nonneg_interpret _ _,fun j => ?_⟩,?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have h := F.property.1.2 i
      rw [RawPaths.load_interpret] at h ⊢
      simpa only [rows,RawPaths.loadUnits,List.map_map,Function.comp_def,used_old,
        BridgeForkPackets.capacity,Fin.addCases_left] using h
    · simp [rows,RawPaths.load_interpret,RawPaths.loadUnits,List.map_map,Function.comp_def,used_new,
        BridgeForkPackets.capacity]
  · rw [BridgeForkPackets.ceiling_eq,←F.property.2,RawPaths.value_interpret,RawPaths.value_interpret]
    simp only [rows,RawPaths.rewardUnits,List.map_map,Function.comp_def,BridgeForkPackets.route]

/-- All transport is quantified on the physical fork, after the choice of
the large tag. Original tight-root predicates occur only on the small bank. -/
def Permit (c a b : Fin G.nE→ℕ) (e : Fin G.nE) (g : Bool) (t : Terminal n m) : Prop :=
  ∀ {v} (D : FourFork G c v),
    (∀ j,BridgeForkPackets.capacity D a j+BridgeTagForkPrice.splitSupply D b j+
      (if j=e.castAdd 2 then 1 else 0)=queryCapacity D j) →
    ShoreData (queryGraph D) (BridgeTagForkPrice.splitSupply D b) (gateVertex (G:=G) e (!g)) t →
    Nonempty (Full (queryGraph D) (queryCapacity D))

private theorem joined (D : FourFork G c v) (e : Fin G.nE) (g : Bool) :
    (queryGraph D).Joins (e.castAdd 2) (gateVertex (G:=G) e g) (gateVertex (G:=G) e (!g)) := by
  cases g <;> simp [gateVertex,Network.Joins,queryGraph]

/-- Every tag on the small-rich shore's absent color admits the larger
sparse solver's arbitrary saturated output. -/
theorem richSmall (e : Fin G.nE) (g : Bool) (ord : IsOrdinaryEdge G e)
    (t : Terminal n m) (off : ∀ z : Terminal n m,z.isLeft=t.isLeft → ¬P z)
    (small : Read G a (gateVertex e g) P) (full : Full G a) : Permit c a b e g t := by
  intro _ D allocation R
  have pay := (BridgeForkAllocation.ceilings (BridgeForkAllocation.splitOrdinary D e ord) allocation).ge
  by_cases same : R.root false=R.root true
  · let z := (small (R.root false) (off _ (sameColor (R.far false)))).value
    refine ⟨BridgePacketTransfer.link (e.castAdd 2) (joined D e g) (fun j => (allocation j).le) pay
      (BridgeForkPackets.move D z) R ?_⟩
    intro i
    cases i
    · exact far_symm (z.far false)
    · exact same ▸ far_symm (z.far true)
  · exact ⟨BridgePacketTransfer.both (fun j => (Nat.le_add_right _ _).trans (allocation j).le)
      pay (moveFull D full) (BridgePacketTransfer.close R same)⟩

/-- For a rich larger shore, the sole tagged call occurs precisely when
the small sparse packet repeats its root. -/
theorem sparseSmall (e : Fin G.nE) (g : Bool) (ord : IsOrdinaryEdge G e)
    {s} (L : ShoreData G a (gateVertex e g) s) (same : L.root false=L.root true) :
    Permit c a b e g (L.root false) := by
  intro _ D allocation R
  have pay := (BridgeForkAllocation.ceilings (BridgeForkAllocation.splitOrdinary D e ord) allocation).ge
  refine ⟨BridgePacketTransfer.link (e.castAdd 2) (joined D e g) (fun j => (allocation j).le) pay
      (BridgeForkPackets.move D L) R ?_⟩
  intro i
  cases i
  · exact R.far false
  · exact same ▸ R.far true

/-- An interior ordinary physical vertex on the selected shore retains
its complete star, independent of the additional tag. -/
theorem localCap (stock : Fin G.nE→ℕ) (cut : BridgeBatchSearch.Cut G) (g : Bool)
    (ord : CutParity.Ordinary G v) (inside : cut.side v=cut.side (gateVertex cut.edge g))
    (far : v≠gateVertex (G:=G) cut.edge g) :
    ∀j,(G.edge j).1=v ∨ (G.edge j).2=v → bankCapacity stock cut.edge cut.side g j=stock j := by
  intro j incidence
  have ne : j≠cut.edge := by
    rintro rfl
    have across := cut.separates
    cases g <;> rcases incidence with eq|eq <;> subst v <;> simp_all [gateVertex]
  exact if_pos ((incident_keep cut.edge j ne cut.side cut.closed _ v ord incidence).mpr inside)

/-- The retained old arm of any queried child fork certifies that its
vertex lies on the selected bank. -/
theorem localCap_of_fork (stock : Fin G.nE→ℕ) (cut : BridgeBatchSearch.Cut G) (g : Bool) (t : Terminal n m)
    (far : v≠gateVertex (G:=G) cut.edge g)
    (D : FourFork (BridgeRepair.child G (gateVertex cut.edge g) t)
      (BridgeTagForkPrice.tagged (bankCapacity stock cut.edge cut.side g)) v) :
    ∀ j,(G.edge j).1=v ∨ (G.edge j).2=v → bankCapacity stock cut.edge cut.side g j=stock j := by
  let b := bankCapacity stock cut.edge cut.side g
  let i : Fin 2×Bool := (0,false)
  let j := arm b far D i
  have eq := slot b far D i
  have unit := D.live i
  rw [←eq] at unit
  simp only [BridgeTagForkPrice.tagged,Fin.addCases_left] at unit
  change b j=1 at unit
  have kept : BridgeRepair.keep G cut.edge cut.side (cut.side (gateVertex cut.edge g)) j=true := by
    by_contra h
    simp only [b,bankCapacity,if_neg h] at unit
    contradiction
  have ne := ((BridgeRepair.keep_iff cut.edge cut.side _ j).mp kept).1
  have touch : (G.edge j).1=v ∨ (G.edge j).2=v := by
    have old := D.joined i
    rw [←eq] at old
    simp only [Network.Joins,BridgeRepair.child,Fin.addCases_left] at old
    change G.Joins j v (D.neighbor i) at old
    exact old.elim (fun h => Or.inl (congrArg Prod.fst h)) (fun h => Or.inr (congrArg Prod.snd h))
  have inside := (incident_keep cut.edge j ne cut.side cut.closed _ v D.ordinary touch).mp kept
  exact localCap stock cut g D.ordinary inside far

theorem parts_of_cut (stock : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect stock) (one : ∀j,stock j=1)
    (cut : BridgeBatchSearch.Cut G) (g : Bool) :
    ∀j,bankCapacity stock cut.edge cut.side g j+bankCapacity stock cut.edge cut.side (!g) j+
        (if j=cut.edge then 1 else 0)=stock j := by
  intro j
  have sides : cut.side (gateVertex cut.edge (!g))=!(cut.side (gateVertex cut.edge g)) := by
    have h := cut.separates
    cases g <;> cases a : cut.side (G.edge cut.edge).1 <;> cases b : cut.side (G.edge cut.edge).2 <;> simp_all [gateVertex]
  rw [bankCapacity_eq,bankCapacity_eq,sides]
  have h := (shore_edge_account stock nd cut.edge cut.side cut.closed (SaturatedCenter.pin G) (SaturatedCenter.pin G) j).1
  cases cut.side (gateVertex cut.edge g) <;> cases eq : decide (j=cut.edge) <;> 
    first | (have hj := of_decide_eq_true eq; simp_all [Nat.add_comm]) |
      (have hj := of_decide_eq_false eq; simp_all [Nat.add_comm])

/-- Any optimized returned table on the untouched rich bank attains the
physical ceiling when the common center minimizes its price. -/
def full_of_center (hn : 0<n) (hm : 0<m) (a : Fin G.nE→ℕ) (nd : NoSleeves.NoDirect a)
    (center : SaturatedCenter.pin G∈minimizers G a) (table : Table G a) : Full G a :=
  ⟨table.val,table.property.1,(tight_at_minimizer a (pinned_minmax G hn hm) table.property center).trans
    (NoSleeves.center_cost a nd (SaturatedCenter.pin G) (fun _ => SaturatedCenter.pin_ordinary))⟩

end Multiflow.DoubleClique.Island.BridgeRichPermit
