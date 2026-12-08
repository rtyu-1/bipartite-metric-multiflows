import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryAssembly
import Multiflow.Existence.Reassembly.DoubleCliqueComponentBoundary

/-! All actual stock ends of the zero components, including their route
positions and orientation. A sleeve endpoint belongs to precisely one
original component, one copy and one of the two endpoint fibers. -/
namespace Multiflow.DoubleClique.CutParity.Recovery
open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

structure LocalStocks (G : Network n m) (c : Fin G.nE → ℕ) where
  p : Component G c → ℕ
  q : Component G c → ℕ
  label (U : Component G c) : Fin G.nE → Bool → Terminal (p U) (q U)
  stock (U : Component G c) : Stock (localNetwork G U.val (label U))

namespace LocalStocks
variable (D : LocalStocks G c)

abbrev End := (U : Component G c) × (Fin (D.stock U).length × Bool)

noncomputable def port (a : D.End) : Arm G a.1.val :=
  (segmentOf ((D.stock a.1).get a.2.1).1).arm a.2.2

noncomputable def mass (a : D.End) : ℝ := ((D.stock a.1).get a.2.1).2 / 2

variable (sleeve : Fin G.nE → Bool)
abbrev Key := {z : Copies G // sleeve z.1 = true}

def endpoint (e : Fin G.nE) : Bool → Fin G.nV
  | false => (G.edge e).1
  | true => (G.edge e).2

variable (good : ∀ e, sleeve e = true → IsOrdinaryEdge G e ∧ 0 < cutLength c e)

include good in
theorem ordinary_endpoint (k : Key sleeve) (side : Bool) : Ordinary G (endpoint k.val.1 side) := by
  cases side
  · exact (good k.val.1 k.property).1.1
  · exact (good k.val.1 k.property).1.2

noncomputable def region (k : Key sleeve) (side : Bool) : Component G c :=
  ⟨_,endpoint k.val.1 side,ordinary_endpoint sleeve good k side,rfl⟩

theorem inside (k : Key sleeve) (s : Bool) : endpoint k.val.1 s ∈ (region sleeve good k s).val :=
  zeroComponent_self G c (ordinary_endpoint sleeve good k s)

theorem separate (k : Key sleeve) :
    Disjoint (region sleeve good k false).val (region sleeve good k true).val :=
  positive_edge_components_disjoint G c k.val.1 (good _ k.property).2

noncomputable def canonicalArm (k : Key sleeve) (s : Bool) : Arm G (region sleeve good k s).val where
  edge := k.val.1
  bit := k.val.2
  gate := ⟨endpoint k.val.1 s,inside sleeve good k s⟩
  outside := endpoint k.val.1 (!s)
  exterior := by
    cases s
    · exact fun h => Finset.disjoint_left.mp (separate sleeve good k) h (inside sleeve good k true)
    · exact fun h => Finset.disjoint_left.mp (separate sleeve good k) (inside sleeve good k false) h
  joins := by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem same_gate {U : Finset (Fin G.nV)} (a b : Arm G U) (same : a.key = b.key) :
    a.gate.val = b.gate.val := by
  have e : a.edge = b.edge := congrArg Prod.fst same
  have h := a.joins
  rw [e] at h
  have diff : a.gate.val ≠ b.outside := fun he => b.exterior (he ▸ a.gate.property)
  rcases h with ha|ha <;> rcases b.joins with hb|hb <;>
    have eq := Prod.mk.inj (ha.symm.trans hb) <;> aesop

abbrev Fiber (k : Key sleeve) (s : Bool) :=
  StockEnd (D.stock (region sleeve good k s)) k.val

abbrev Side (s : Bool) := (k : Key sleeve) × D.Fiber sleeve good k s

noncomputable def forget {s : Bool} (a : D.Side sleeve good s) : D.End :=
  ⟨region sleeve good a.1 s,a.2.1,a.2.2.val⟩

@[simp] theorem forget_key {s : Bool} (a : D.Side sleeve good s) :
    (D.port (D.forget sleeve good a)).key = a.1.val := a.2.2.property

theorem forget_gate {s : Bool} (a : D.Side sleeve good s) :
    (D.port (D.forget sleeve good a)).gate.val = endpoint a.1.val.1 s :=
  same_gate (D.port (D.forget sleeve good a)) (canonicalArm sleeve good a.1 s) a.2.2.property

theorem forget_injective (s : Bool) : Function.Injective (D.forget sleeve good (s := s)) := by
  rintro ⟨k,i⟩ ⟨k',j⟩ eq
  have keys := congrArg (fun a => (D.port a).key) eq
  simp only [forget_key] at keys
  have same : k = k' := Subtype.ext keys
  subst k'
  apply congrArg (Sigma.mk k)
  obtain ⟨i,bi⟩ := i
  obtain ⟨j,bj⟩ := j
  have pos : (i,bi.val) = (j,bj.val) := eq_of_heq (Sigma.mk.inj eq).2
  obtain rfl := (Prod.mk.inj pos).1
  exact congrArg (Sigma.mk i) (Subtype.ext (Prod.mk.inj pos).2)

/-- Every stock end with a marked key and the indicated physical endpoint
is present in that fiber, exactly once. -/
theorem recover_side (a : D.End) (marked : sleeve (D.port a).edge = true) (s : Bool)
    (atEnd : (D.port a).gate.val = endpoint (D.port a).edge s) :
    ∃! y : D.Side sleeve good s, D.forget sleeve good y = a := by
  let k : Key sleeve := ⟨(D.port a).key,marked⟩
  have hv : endpoint k.val.1 s ∈ a.1.val := atEnd ▸ (D.port a).gate.property
  have home : a.1 = region sleeve good k s := by
    apply Subtype.ext
    obtain ⟨v,_,h⟩ := a.1.property
    rw [h] at hv ⊢
    exact (zeroComponent_eq_of_mem hv).symm
  have exists_in {R : Component G c} (i : Fin (D.stock R).length) (b : Bool)
      (key : (D.port ⟨R,i,b⟩).key = k.val) (same : R = region sleeve good k s) :
      ∃ y : D.Side sleeve good s, D.forget sleeve good y = ⟨R,i,b⟩ := by
    subst R
    exact ⟨⟨k,i,b,key⟩,rfl⟩
  obtain ⟨y,hy⟩ := exists_in a.2.1 a.2.2 rfl home
  exact ⟨y,hy,fun z hz => D.forget_injective sleeve good s (hz.trans hy.symm)⟩

noncomputable def sideOf (a : D.End) : Bool :=
  if (D.port a).gate.val = (G.edge (D.port a).edge).1 then false else true

theorem sideOf_gate (a : D.End) :
    (D.port a).gate.val = endpoint (D.port a).edge (D.sideOf a) := by
  unfold sideOf
  split_ifs with h
  · exact h
  · rcases (D.port a).joins with ha|ha
    · exact (h (congrArg Prod.fst ha).symm).elim
    · exact (congrArg Prod.snd ha).symm

theorem sideOf_forget {s : Bool} (a : D.Side sleeve good s) :
    D.sideOf (D.forget sleeve good a) = s := by
  have edge := congrArg Prod.fst (D.forget_key sleeve good a)
  have diff : (G.edge a.1.val.1).1 ≠ (G.edge a.1.val.1).2 := by
    intro same
    have mem := inside sleeve good a.1 false
    change (G.edge a.1.val.1).1 ∈ _ at mem
    have mem' : (G.edge a.1.val.1).2 ∈ (region sleeve good a.1 false).val := same ▸ mem
    exact Finset.disjoint_left.mp (separate sleeve good a.1) mem' (inside sleeve good a.1 true)
  unfold sideOf
  change (D.port (D.forget sleeve good a)).edge = a.1.val.1 at edge
  rw [edge,D.forget_gate sleeve good a]
  cases s <;> simp [endpoint,diff.symm]

/-- The two banks of all physical sleeves partition the actual family of
marked stock ends. This includes repeated stock entries and parallel edges. -/
noncomputable def allSleeveEndsEquiv :
    ((s : Bool) × D.Side sleeve good s) ≃ {a : D.End // sleeve (D.port a).edge = true} := by
  let f (y : (s : Bool) × D.Side sleeve good s) :
      {a : D.End // sleeve (D.port a).edge = true} :=
    ⟨D.forget sleeve good y.2,by
      have edge := congrArg Prod.fst (D.forget_key sleeve good y.2)
      exact (congrArg sleeve edge).trans y.2.1.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨s,a⟩ ⟨t,b⟩ h
    have eq := congrArg Subtype.val h
    change D.forget sleeve good a = D.forget sleeve good b at eq
    have side := congrArg D.sideOf eq
    rw [D.sideOf_forget sleeve good a,D.sideOf_forget sleeve good b] at side
    subst t
    exact congrArg (Sigma.mk s) (D.forget_injective sleeve good s eq)
  · rintro ⟨a,marked⟩
    obtain ⟨y,hy,_⟩ := D.recover_side sleeve good a marked (D.sideOf a) (D.sideOf_gate a)
    exact ⟨⟨_,y⟩,Subtype.ext hy⟩

@[simp] theorem allSleeveEndsEquiv_val (a : (s : Bool) × D.Side sleeve good s) :
    ((D.allSleeveEndsEquiv sleeve good) a).val = D.forget sleeve good a.2 := rfl

end LocalStocks
end Multiflow.DoubleClique.CutParity.Recovery
