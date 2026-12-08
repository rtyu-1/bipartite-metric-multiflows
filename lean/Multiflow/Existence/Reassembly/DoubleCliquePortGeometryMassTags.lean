import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm
import Multiflow.Center.ExteriorCosts.DoubleCliqueProfileDominance

/-! The actual boundary labels have the support and color properties
required by the physical signed-root mass formula. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

open CutParity SignedRows
variable {n m p q k : ℕ} {G : Network n m}

/-- Only positive-capacity physical stubs constrain the two sleeve tags.
All other sleeve coordinates still receive elements of the correct part. -/
def MassTags (B : UnitCore n m) (U : Finset (Fin B.G.nV))
    (label : Fin B.G.nE → Bool → Terminal p q) : Prop :=
  ∃ (redTag : Sleeve B → Fin p) (blueTag : Sleeve B → Fin q),
    (∀ e, 0 < stub B.G B.c U e → ¬(IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e) →
      label e true = label e false) ∧
    (∀ e : Sleeve B, 0 < stub B.G B.c U e.val → label e.val true = .inl (redTag e)) ∧
    (∀ e : Sleeve B, 0 < stub B.G B.c U e.val → label e.val false = .inr (blueTag e))

private theorem stub_gate (c : Fin G.nE → ℕ) (U : Finset (Fin G.nV)) {e : Fin G.nE}
    (hp : 0 < stub G c U e) : (gates U e).1 ∈ U ∧ (gates U e).2 ∉ U ∧
    G.Joins e (gates U e).1 (gates U e).2 ∧ 0 < c e := by
  cases edge : G.edge e with
  | mk x y =>
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
      simp [stub,edge,hx,hy] at hp <;> simp [gates,edge,hx,hy,Network.Joins,hp]

private theorem ordinary_of_joins {e u v} (h : G.Joins e u v) (ou : Ordinary G u) (ov : Ordinary G v) :
    IsOrdinaryEdge G e := by
  rcases h with ex|ex
  · simpa only [IsOrdinaryEdge,ex] using And.intro ou ov
  · simpa only [IsOrdinaryEdge,ex] using And.intro ov ou

private theorem right_ordinary {e u v} (h : G.Joins e u v) (ord : IsOrdinaryEdge G e) : Ordinary G v := by
  rcases h with eq|eq
  · simpa [IsOrdinaryEdge,Ordinary,eq] using ord.2
  · simpa [IsOrdinaryEdge,Ordinary,eq] using ord.1

private theorem fixed_color_at_stub (c : Fin G.nE → ℕ) (dual : PinnedDuality G) (base : Fin G.nV)
    (core : ∀ x, Ordinary G x → ∀ f ∈ minimizers G c, CoreSite (f.val x))
    {e : Fin G.nE} (hp : 0 < stub G c (zeroComponent G c base) e)
    (fixed : ¬(IsOrdinaryEdge G e ∧ 0 < cutLength c e ∧ 0 < c e)) :
    actualColor G (gates (zeroComponent G c base) e).2 true =
      actualColor G (gates (zeroComponent G c base) e).2 false := by
  obtain ⟨hu,hv,adj,cap⟩ := stub_gate c _ hp
  have ou := zeroComponent_ordinary G c hu
  have priced := boundary_positive c dual adj hu hv (core _ ou)
  have notOrd : ¬Ordinary G (gates (zeroComponent G c base) e).2 :=
    fun ordinary => fixed ⟨ordinary_of_joins adj ou ordinary,priced,cap⟩
  unfold Ordinary at notOrd
  push_neg at notOrd
  obtain ⟨t,eq⟩ := notOrd
  rw [eq,actualColor_terminal,actualColor_terminal]

private theorem tags_of_parts (B : UnitCore n m) (U : Finset (Fin B.G.nV))
    (label : Fin B.G.nE → Bool → Terminal p q) (defaultRed : Fin p) (defaultBlue : Fin q)
    (fixed : ∀ e, 0 < stub B.G B.c U e → ¬(IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e) →
      label e true = label e false)
    (parts : ∀ e : Sleeve B, 0 < stub B.G B.c U e.val → ∀ b, terminalBlue (label e.val b) = !b) :
    MassTags B U label := by
  let red (e : Sleeve B) := (label e.val true).elim id (fun _ => defaultRed)
  let blue (e : Sleeve B) := (label e.val false).elim (fun _ => defaultBlue) id
  refine ⟨red,blue,fixed,?_,?_⟩
  · intro e hp
    have h := parts e hp true
    cases eq : label e.val true <;> simp_all [red,terminalBlue]
  · intro e hp
    have h := parts e hp false
    cases eq : label e.val false <;> simp_all [blue,terminalBlue]

private theorem crossed_role_part {c : Fin G.nE → ℕ} {b e u v s t}
    (h : Crossing c b e u v s t) (fallback : Terminal n m) :
    terminalBlue (roleRoot fallback (role c b u v)) = b := by
  rw [h.outward_role]
  split_ifs <;> simp [roleRoot,h.sourceColor,h.destinationColor]

theorem center_mass_tags_of_traffic (B : UnitCore n m)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (core : ∀ x, Ordinary B.G x → ∀ f ∈ minimizers B.G B.c, CoreSite (f.val x))
    (F : Stock B.G) (opt : Optimal B.G B.c F)
    (both : ∀ e : Sleeve B, ∀ b, 0 < tagColorLoad F e.val (fun p => terminalBlue p.src) b)
    (base : Fin B.G.nV) (fallback : Terminal n m) :
    MassTags B (zeroComponent B.G B.c base) (centerLabel B.c (zeroComponent B.G B.c base) fallback) := by
  classical
  let U := zeroComponent B.G B.c base
  apply tags_of_parts B U _ ⟨0,by omega⟩ ⟨0,by omega⟩
  · intro e hp fixed
    dsimp only [centerLabel]
    rw [fixed_color_at_stub B.c (dual B.G) base core hp fixed]
  · intro e hp b
    obtain ⟨_,_,adj,_⟩ := stub_gate B.c U hp
    obtain ⟨ord,priced,cap⟩ := e.property
    have live := both e (!b)
    obtain ⟨s,t,h⟩ := sleeve_crossing_of_load B.c (dual B.G) (IsOrdinaryEdge B.G)
      (fun f hf j o => ⟨core _ o.1 f hf,core _ o.2 f hf⟩) opt ord priced adj live
    change terminalBlue (roleRoot fallback (role B.c (actualColor B.G (gates U e.val).2 b)
      (gates U e.val).1 (gates U e.val).2)) = !b
    rw [actualColor_ordinary (right_ordinary adj ord)]
    exact crossed_role_part h fallback

theorem obstruction_center_mass_tags (B : NormalizedObstruction n m k) (hk : 0 < k)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (core : ∀ x, Ordinary B.G x → ∀ f ∈ minimizers B.G B.c, CoreSite (f.val x))
    (base : Fin B.G.nV) (fallback : Terminal n m) :
    MassTags B (zeroComponent B.G B.c base) (centerLabel B.c (zeroComponent B.G B.c base) fallback) := by
  obtain ⟨_,_,F,opt,_⟩ := all_minimizers_price B.c (dual B.G)
  apply center_mass_tags_of_traffic B hn hm dual core F opt _ base fallback
  intro e b
  obtain ⟨ord,priced,cap⟩ := e.property
  have unit : B.c e = 1 := Nat.le_antisymm (B.normal.1 _) cap
  have eu : InnerEuler B.G B.c := by
    intro v hv
    rw [B.normal.2 v hv]
    exact ⟨2,rfl⟩
  obtain ⟨red,blue⟩ := sleeve_half_of_minimal_counterexample hn hm dual B.c eu e.val unit ord priced
    (fun f hf => ⟨core _ ord.1 f hf,core _ ord.2 f hf⟩) hk
    (fun r d i _ => B.smallerMass _ _ (unitFour_corner B.c e.val unit r d i B.normal)) B.bad F opt
  cases b <;> norm_num [red,blue]

/-- Pooled labels inherit their part from the physical sleeve copy. The
two labels of every nonsleeve stub inherit the one true terminal color. -/
theorem obstruction_pooled_mass_tags (B : UnitCore n m) (dual : PinnedDuality B.G)
    (core : ∀ x, Ordinary B.G x → ∀ f ∈ minimizers B.G B.c, CoreSite (f.val x))
    (base : Fin B.G.nV) (a : Fin n) (d : Fin m) :
    MassTags B (zeroComponent B.G B.c base) (pooledLabel B.c (zeroComponent B.G B.c base) a d) := by
  classical
  let U := zeroComponent B.G B.c base
  apply tags_of_parts B U _ 0 0
  · intro e hp fixed
    dsimp only [pooledLabel]
    rw [fixed_color_at_stub B.c dual base core hp fixed]
  · intro e hp b
    obtain ⟨_,_,adj,_⟩ := stub_gate B.c U hp
    have part := actualColor_ordinary (right_ordinary adj e.property.1) b
    have bank (x y : Bool) : terminalBlue (bankTerminal x y) = x := by cases x <;> rfl
    simp only [pooledLabel,bank]
    exact part

/-- On a pure midpoint component both colors of every incident sleeve
are attached to the nonowner root, on their respective sides. -/
theorem pure_copy_labels (c : Fin G.nE → ℕ) (v : Fin G.nV) (a : Fin n) (d : Fin m)
    (pure : ∀ f ∈ minimizers G c, f.val v = .midpoint a d)
    (core : ∀ f ∈ minimizers G c, ∀ w, Ordinary G w → CoreSite (f.val w))
    (e : Fin G.nE) (ordinary : IsOrdinaryEdge G e) (onCut : 0 < stub G c (zeroComponent G c v) e) :
    pooledLabel c (zeroComponent G c v) a d e true = .inl 1 ∧
    pooledLabel c (zeroComponent G c v) a d e false = .inr 1 := by
  let U := zeroComponent G c v
  obtain ⟨atGate,_,edge,_⟩ := stub_gate c U onCut
  have outer : Ordinary G (gates U e).2 := right_ordinary edge ordinary
  have coord (f) (hf : f ∈ minimizers G c) : f.val (gates U e).1 = .midpoint a d :=
    (zeroComponent_constant G c atGate f hf).symm.trans (pure f hf)
  have away (b : Bool) := pure_ordinary_side b a d coord (fun f hf => core f hf _ outer)
  change pooledLabel c U a d e true = _ ∧ pooledLabel c U a d e false = _
  simp [pooledLabel,actualColor_ordinary outer,away,bankTerminal]

end Multiflow.DoubleClique.Island.PortGeometry
