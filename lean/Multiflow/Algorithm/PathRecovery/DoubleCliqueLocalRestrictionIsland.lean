import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRestrictionTarget
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryVisits

/-! Interpret the boundary-price identity as the actual constant-site row
of a doubled zero component with physical stubs. -/
namespace Multiflow.DoubleClique.CutParity.Restriction

open Island

variable {n m p q : ℕ} {G : Network n m}
variable (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
variable (base : ↥U) (conn : ∀ v : ↥U, ∃ xs, G.WalksTo base.val xs v.val ∧
  ∀ w ∈ xs.map Prod.snd, w ∈ U)

noncomputable def portFee (s : Site p q) (e : Fin G.nE) (b : Bool) : ℝ :=
  if boundary U e then (siteDist (natural (label e b)) s : ℝ) / 2 else 0

theorem constantRow_at_capacity (c : Fin G.nE → ℕ) (s : Site p q) :
    (physicalIsland G U label base conn).constantRow s (fun k => (localCap G c U label k : ℝ)) =
      ∑ e, (portFee U label s e false + portFee U label s e true) * c e := by
  let mass (k : Fin (localNetwork G U label).nE) : ℝ :=
    (match physicalStub G U label k with
      | none => 0
      | some t => (siteDist (natural t) s : ℝ) / 2) * localCap G c U label k
  change (∑ k, mass k) = _
  calc
    _ = ∑ a, mass ((copyNumber G) a) :=
      ((copyNumber G).sum_comp mass).symm
    _ = ∑ e, ∑ b, mass ((copyNumber G) (e,b)) := Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases a : (G.edge e).1 ∈ U <;> by_cases b : (G.edge e).2 ∈ U <;>
        simp [mass,physicalStub,localCap,portFee,boundary,a,b,Fintype.sum_bool,add_mul,add_comm]

/-- Every physical boundary edge of the core zero component is saturated
by each optimum of the original network, including private terminal arms. -/
theorem saturated_boundary (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    (x : Fin G.nV) (core : ∀ u ∈ zeroComponent G c x, ∀ f ∈ minimizers G c, CoreSite (f.val u))
    (F : Stock G) (opt : Optimal G c F) (e : Fin G.nE) (yes : boundary (zeroComponent G c x) e = true) :
    load F e = (c e : ℝ) := by
  let V := zeroComponent G c x
  have cross : ((G.edge e).1 ∈ V ∧ (G.edge e).2 ∉ V) ∨
      ((G.edge e).2 ∈ V ∧ (G.edge e).1 ∉ V) := by
    by_cases a : (G.edge e).1 ∈ V <;> by_cases b : (G.edge e).2 ∈ V <;>
      simp_all [boundary,V]
  have pos : 0 < cutLength c e := cross.elim
    (fun h => Island.PortGeometry.boundary_positive c dual (Or.inl rfl) h.1 h.2 (core _ h.1))
    (fun h => Island.PortGeometry.boundary_positive c dual (Or.inr rfl) h.1 h.2 (core _ h.1))
  obtain ⟨scale,adm,H,hopt,tight,_⟩ := all_minimizers_price c dual
  have eq := (hopt.2 F opt.1).antisymm (opt.2 H hopt.1)
  exact full_of_positive_price adm opt.1 (eq.trans tight)
    (div_pos (Nat.cast_pos.mpr pos) (Nat.cast_pos.mpr scale))

theorem Visit.boundary_gates {U : Finset (Fin G.nV)} (v : Visit G U) :
    boundary U v.enter = true ∧ boundary U v.leave = true := by
  constructor
  · rcases v.entered with edge | edge <;> simp [boundary,edge,v.src_out,v.a.property]
  · rcases v.left with edge | edge <;> simp [boundary,edge,v.dst_out,v.b.property]

/-- A compatible physical port labeling produces an optimal stock at the
constant-site row. Every original interior edge with strict capacity slack
passes that strict inequality to both of its physical copies. -/
theorem constant_row_stock (ordinary : ∀ t, G.terminal t ∉ U)
    (sleeve : Fin G.nE → Bool) (color : Route G → Bool) (c : Fin G.nE → ℕ)
    (F : Stock G) (hf : Feasible G c F) (s : Site p q)
    (balanced : ∀ e, visible G U e = true → sleeve e = true → ∀ b,
      2 * Island.tagColorLoad F e color b ≤ (c e : ℝ))
    (sat : ∀ e, boundary U e = true → load F e = (c e : ℝ))
    (slack : ∀ e, (G.edge e).1 ∈ U → (G.edge e).2 ∈ U → (G.edge e).1 ≠ (G.edge e).2 →
      sleeve e = false ∧ load F e < (c e : ℝ))
    (pay : ∀ d z, z ∈ F → 0 < z.2 → ∀ v ∈ routesVisits U ordinary z.1,
      let w := assignment sleeve color d z.1
      let a := label v.enter (w v.enter)
      let b := label v.leave (w v.leave)
      siteDist (natural a) s + siteDist (natural b) s ≤ 2 * dist a b) :
    let I := physicalIsland G U label base conn
    let J := localNetwork G U label
    let C := localCap G c U label
    ∃ H : Stock J, Optimal J C H ∧ value H = I.constantRow s (fun k => (C k : ℝ)) ∧
      ∀ k, I.stub k = none → (J.edge k).1 ≠ (J.edge k).2 → load H k < (C k : ℝ) := by
  dsimp only
  obtain ⟨H,feas,loads,gain⟩ := reaches_boundary_target U ordinary label sleeve color
    (portFee U label s) c F hf (fun e he b => by simp [portFee,he]) balanced sat (by
      intro d z hz pos v hv
      have hi := (Nat.cast_le (α := ℝ)).mpr (pay d z hz pos v hv)
      push_cast at hi
      dsimp only
      simp only [portFee,v.boundary_gates.1,v.boundary_gates.2,if_true]
      linarith)
  let I := physicalIsland G U label base conn
  let C := localCap G c U label
  obtain ⟨f,equal⟩ := I.constant_row_realized s
  have upper (K : Stock (localNetwork G U label)) (ok : Feasible _ C K) :
      value K ≤ I.constantRow s (fun k => (C k : ℝ)) := by
    rw [← equal]
    exact weakDuality (pinned_admissible f.val f.property) ok
  rw [← constantRow_at_capacity U label base conn c s] at gain
  refine ⟨H,⟨feas,fun K ok => (upper K ok).trans gain⟩,(upper H feas).antisymm gain,?_⟩
  intro k no loop
  obtain ⟨⟨e,b⟩,rfl⟩ := (copyNumber G).surjective k
  by_cases a : (G.edge e).1 ∈ U <;> by_cases h : (G.edge e).2 ∈ U
  · have diff : (G.edge e).1 ≠ (G.edge e).2 := by
      intro eq
      exact loop (by simp [localNetwork,eq])
    obtain ⟨unsplit,strict⟩ := slack e a h diff
    have vis : visible G U e = true := by simp [visible,a]
    simpa [localCap,a,copyEdge] using (loads e vis unsplit b).trans_lt strict
  · simp [physicalIsland,physicalStub,a,h] at no
  · simp [physicalIsland,physicalStub,a,h] at no
  · exact (loop (by simp [localNetwork,endpoint,a,h])).elim

/-- Specialize the forward restriction to the original optimal stock on
a positive-capacity zero component. Its boundary is automatically full;
the common strict slack on zero-length edges supplies all local interiors. -/
theorem zeroComponent_stock (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    (x : Fin G.nV) (ord : Ordinary G x)
    (label : Fin G.nE → Bool → Terminal p q) (s : Site p q)
    (sleeve : Fin G.nE → Bool) (color : Route G → Bool) (F : Stock G) (opt : Optimal G c F)
    (core : ∀ u ∈ zeroComponent G c x, ∀ f ∈ minimizers G c, CoreSite (f.val u))
    (positive : ∀ e, 0 < c e)
    (slack : ∀ e, 0 < c e → cutLength c e = 0 → load F e < (c e : ℝ))
    (split_pos : ∀ e, sleeve e = true → 0 < cutLength c e)
    (balanced : ∀ e, sleeve e = true → ∀ b, 2 * Island.tagColorLoad F e color b ≤ (c e : ℝ))
    (ordinary : ∀ t, G.terminal t ∉ zeroComponent G c x)
    (pay : ∀ d z, z ∈ F → 0 < z.2 → ∀ v ∈ routesVisits (zeroComponent G c x) ordinary z.1,
      let w := assignment sleeve color d z.1
      let a := label v.enter (w v.enter)
      let b := label v.leave (w v.leave)
      siteDist (natural a) s + siteDist (natural b) s ≤ 2 * dist a b) :
    let I := zeroComponentIsland G c x ord label
    let J := localNetwork G (zeroComponent G c x) label
    let C := localCap G c (zeroComponent G c x) label
    ∃ H : Stock J, Optimal J C H ∧ value H = I.constantRow s (fun k => (C k : ℝ)) ∧
      ∀ k, I.stub k = none → (J.edge k).1 ≠ (J.edge k).2 → load H k < (C k : ℝ) := by
  apply constant_row_stock (zeroComponent G c x) label ⟨x,zeroComponent_self G c ord⟩
    (zeroComponent_connected G c x) ordinary sleeve color c F opt.1 s
    (fun e _ hs => balanced e hs) (saturated_boundary c dual x core F opt) _ pay
  intro e ha hb _
  have zero := zero_of_internal_edge G c x e ha hb
  exact ⟨Bool.eq_false_iff.mpr (fun h => (split_pos e h).ne' zero),slack e (positive e) zero⟩

end Multiflow.DoubleClique.CutParity.Restriction
