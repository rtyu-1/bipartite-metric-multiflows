import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryGeometry
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRestrictionObstruction

/-! Classify the actual oriented segment recovered from a feasible local
route on a normalized obstruction. A seam is a connection between two
outward ends of bank segments; a neutral join and a private mixed-color
route are already visible within one segment. -/
namespace Multiflow.DoubleClique.CutParity.Recovery

open Island Island.PortGeometry
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

noncomputable def Arm.blue {U : Finset (Fin G.nV)} (arm : Arm G U) : Bool :=
  actualColor G arm.outside arm.bit

theorem Arm.blue_on_sleeve {U : Finset (Fin G.nV)} (arm : Arm G U)
    (sleeve : IsOrdinaryEdge G arm.edge) : arm.blue = !arm.bit := by
  apply actualColor_ordinary
  rcases arm.joins with e|e
  · simpa [e,Ordinary] using sleeve.2
  · simpa [e,Ordinary] using sleeve.1

def Segment.orient {U : Finset (Fin G.nV)} (P : Segment G U) (flip : Bool) : Segment G U :=
  if flip then P.reverse else P

/-- The selected orientation always has the root-facing port last. The
other alternatives preserve the original order of the two physical arms. -/
inductive SegmentClass (c : Fin G.nE → ℕ) {base : Fin G.nV}
    (P : Segment G (zeroComponent G c base)) : Prop where
  | bank (flip b : Bool) (s : Terminal n m)
      (firstColor : (P.orient flip).first.blue = b) (lastColor : (P.orient flip).last.blue = b)
      (rootColor : terminalBlue s = b)
      (entry : (P.orient flip).first.role c b = some (.away s))
      (exitPort : (P.orient flip).last.role c b = some (.toward s))
  | neutral (b : Bool) (s t : Terminal n m)
      (firstColor : P.first.blue = b) (lastColor : P.last.blue = b)
      (sourceColor : terminalBlue s = b) (destinationColor : terminalBlue t = b) (distinct : s ≠ t)
      (entry : P.first.role c b = some (.neutral s)) (exitPort : P.last.role c b = some (.neutral t))
  | cross (a : Fin n) (d : Fin m)
      (pure : ∀ f ∈ minimizers G c, f.val base = .midpoint a d) (colors : P.first.blue ≠ P.last.blue)
      (entry : P.first.outside = G.terminal (owner P.first.blue a d))
      (exitPort : P.last.outside = G.terminal (owner P.last.blue a d))

/-- Finite data selecting the orientation and original terminal labels.
This can index record families before their edge occurrences are matched. -/
inductive SegmentKind (n m : ℕ) where
  | bank (flip blue : Bool) (s : Terminal n m)
  | neutral (blue : Bool) (s t : Terminal n m)
  | cross (a : Fin n) (d : Fin m)
  deriving DecidableEq

def SegmentKind.Valid {base} (P : Segment G (zeroComponent G c base)) : SegmentKind n m → Prop
  | .bank flip b s =>
    (P.orient flip).first.blue = b ∧ (P.orient flip).last.blue = b ∧ terminalBlue s = b ∧
    (P.orient flip).first.role c b = some (.away s) ∧ (P.orient flip).last.role c b = some (.toward s)
  | .neutral b s t =>
    P.first.blue = b ∧ P.last.blue = b ∧ terminalBlue s = b ∧ terminalBlue t = b ∧ s ≠ t ∧
    P.first.role c b = some (.neutral s) ∧ P.last.role c b = some (.neutral t)
  | .cross a d =>
    (∀ f ∈ minimizers G c, f.val base = .midpoint a d) ∧ P.first.blue ≠ P.last.blue ∧
    P.first.outside = G.terminal (owner P.first.blue a d) ∧ P.last.outside = G.terminal (owner P.last.blue a d)

theorem SegmentClass.exists_kind {base} {P : Segment G (zeroComponent G c base)} (h : SegmentClass c P) :
    ∃ k, SegmentKind.Valid P k := by
  cases h with
  | bank flip b s a d e f g => exact ⟨.bank flip b s,a,d,e,f,g⟩
  | neutral b s t a d e f g h j => exact ⟨.neutral b s t,a,d,e,f,g,h,j⟩
  | cross a d p neq l r => exact ⟨.cross a d,p,neq,l,r⟩

noncomputable def SegmentClass.kind {base} {P : Segment G (zeroComponent G c base)} (h : SegmentClass c P) :
    SegmentKind n m := h.exists_kind.choose

theorem SegmentClass.kind_valid {base} {P : Segment G (zeroComponent G c base)} (h : SegmentClass c P) :
    SegmentKind.Valid P h.kind := h.exists_kind.choose_spec

def Arm.OriginalWitness {base} (arm : Arm G (zeroComponent G c base)) : Prop :=
  (∃ x y, Crossing c arm.blue arm.edge arm.gate.val arm.outside x y) ∨
    ∃ a d, (∀ f ∈ minimizers G c, f.val base = .midpoint a d) ∧ arm.outside = G.terminal (owner arm.blue a d)

/-- Obtain witnesses for every physical port, independently of the local
share profile and of the rerouted local stock. -/
theorem obstruction_arm_witness (B : NormalizedObstruction n m k) (hk : 0 < k)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (positive : ∀ e, 0 < B.c e)
    (core : ∀ x, Ordinary B.G x → ∀ f ∈ minimizers B.G B.c, CoreSite (f.val x))
    {base} (arm : Arm B.G (zeroComponent B.G B.c base)) : arm.OriginalWitness := by
  obtain ⟨_,_,F,opt,_⟩ := all_minimizers_price B.c (dual B.G)
  have eu : InnerEuler B.G B.c := by
    intro v hv
    rw [B.normal.2 v hv]; exact ⟨2,rfl⟩
  have boundary : Restriction.boundary (zeroComponent B.G B.c base) arm.edge = true := by
    rcases arm.joins with h|h <;> simp [Restriction.boundary,h,arm.gate.property,arm.exterior]
  have full := Restriction.saturated_boundary B.c (dual B.G) base
    (fun _ hu => core _ (zeroComponent_ordinary B.G B.c hu)) F opt arm.edge boundary
  apply physical_port_witness B.c (dual B.G) opt base arm.joins arm.gate.property arm.exterior core
    (by rw [full]; exact_mod_cast positive arm.edge)
  intro sleeve
  have props : 0 < cutLength B.c arm.edge ∧ IsOrdinaryEdge B.G arm.edge := by
    simpa [pricedSleeve,IsOrdinaryEdge,Ordinary] using sleeve
  have unit : B.c arm.edge = 1 := Nat.le_antisymm (B.normal.1 _) (positive _)
  obtain ⟨red,blue⟩ := sleeve_half_of_minimal_counterexample hn hm dual B.c eu arm.edge unit props.2 props.1
    (fun f hf => ⟨core _ props.2.1 f hf,core _ props.2.2 f hf⟩) hk
    (fun r b i _ => B.smallerMass _ _ (unitFour_corner B.c arm.edge unit r b i B.normal)) B.bad F opt
  cases arm.bit <;> norm_num [red,blue]

private def rootOf {T : Type} : PortRole T → T
  | .toward s | .away s | .neutral s => s

private theorem role_color {b u v ro} (h : role c b u v = some ro) : terminalBlue (rootOf ro) = b := by
  unfold role at h
  cases hi : ballRoot c b u with
  | some s =>
    have cs := ((ballRoot_some_iff c b u s).mp hi).1
    rw [hi] at h
    dsimp only at h
    split at h <;> cases h <;> exact cs
  | none =>
    rw [hi] at h
    cases ht : ballRoot c b v with
    | none => simp [ht] at h
    | some t => rw [ht] at h; cases h; exact ((ballRoot_some_iff c b v t).mp ht).1

private theorem compatible_cases {T : Type} {x y : Option (PortRole T)} (h : Compatible x y) :
    (∃ s, x = some (.away s) ∧ y = some (.toward s)) ∨
    (∃ s, x = some (.toward s) ∧ y = some (.away s)) ∨
    (∃ s t, x = some (.neutral s) ∧ y = some (.neutral t) ∧ s ≠ t) := by
  cases x with
  | none => contradiction
  | some x =>
    cases y with
    | none => cases x <;> contradiction
    | some y => cases x <;> cases y <;> simp_all [Compatible,eq_comm]

private theorem of_compatible {base} (P : Segment G (zeroComponent G c base)) {b}
    (lc : P.first.blue = b) (rc : P.last.blue = b)
    (h : Compatible (P.first.role c b) (P.last.role c b)) : SegmentClass c P := by
  rcases compatible_cases h with ⟨s,l,r⟩|⟨s,l,r⟩|⟨s,t,l,r,ne⟩
  · exact .bank false b s lc rc (role_color l) l r
  · exact .bank true b s rc lc (role_color l) r l
  · exact .neutral b s t lc rc (role_color l) (role_color r) ne l r

private theorem pin_at_gate {base} (arm : Arm G (zeroComponent G c base)) {a d}
    (p : ∀ f ∈ minimizers G c, f.val base = .midpoint a d) :
    ∀ f ∈ minimizers G c, f.val arm.gate = .midpoint a d :=
  fun f hf => (zeroComponent_constant G c arm.gate.property f hf).symm.trans (p f hf)

private theorem center_arm {base} (arm : Arm G (zeroComponent G c base)) (fallback : Terminal n m)
    (dual : PinnedDuality G) (center : ∀ f ∈ minimizers G c, f.val base = .center)
    (h : arm.OriginalWitness) :
    arm.role c arm.blue = some (.neutral (centerLabel c (zeroComponent G c base) fallback arm.edge arm.bit)) := by
  rcases h with ⟨s,t,h⟩|⟨_,_,pure,_⟩
  · have ro := center_port_decode center arm.gate.property h
    have name : centerLabel c (zeroComponent G c base) fallback arm.edge arm.bit = t := by
      unfold centerLabel
      rw [gates_of_crossing _ arm.joins arm.gate.property arm.exterior]
      change roleRoot fallback (role c arm.blue arm.gate.val arm.outside) = t
      rw [ro]; rfl
    rw [name]
    exact ro
  · have pos := (all_minimizers_price c dual).1
    unfold cutScale at pos
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (minimizers G c).card by omega)
    have bad := (pure f hf).symm.trans (center f hf)
    contradiction

theorem classify_center_route {base} (fallback : Terminal n m) (dual : PinnedDuality G)
    (center : ∀ f ∈ minimizers G c, f.val base = .center)
    (original : ∀ arm : Arm G (zeroComponent G c base), arm.OriginalWitness)
    (r : Route (localNetwork G (zeroComponent G c base) (centerLabel c (zeroComponent G c base) fallback)))
    (paid : Pays .center r.src r.dst) : SegmentClass c (segmentOf r) := by
  let P := segmentOf r
  obtain ⟨l,rhs,_⟩ := segmentOf_spec r
  have left := center_arm P.first fallback dual center (original _)
  have right := center_arm P.last fallback dual center (original _)
  change centerLabel c (zeroComponent G c base) fallback P.first.edge P.first.bit = r.src at l
  change centerLabel c (zeroComponent G c base) fallback P.last.edge P.last.bit = r.dst at rhs
  rw [l] at left; rw [rhs] at right
  have cs : terminalBlue r.src = P.first.blue := role_color left
  have ct : terminalBlue r.dst = P.last.blue := role_color right
  have p := (center_pays_iff r.src r.dst).mp paid
  have eq := ct.symm.trans (p.1.symm.trans cs)
  exact .neutral P.first.blue r.src r.dst rfl eq cs (p.1.symm.trans cs) p.2 left (eq ▸ right)

private theorem crossing_if_mixed {base} (arm : Arm G (zeroComponent G c base))
    (original : arm.OriginalWitness) (f : Pinned G) (hf : f ∈ minimizers G c) {a d}
    (mid : f.val base = .midpoint a d) (mixed : ¬∀ g ∈ minimizers G c, g.val base = .midpoint a d) :
    ∃ s t, Crossing c arm.blue arm.edge arm.gate.val arm.outside s t := by
  rcases original with yes|⟨i,j,pure,_⟩
  · exact yes
  · obtain ⟨rfl,rfl⟩ := Site.midpoint.inj (mid.symm.trans (pure f hf))
    exact (mixed pure).elim

theorem classify_pooled_route {base} (dual : PinnedDuality G)
    (core : ∀ x, Ordinary G x → ∀ f ∈ minimizers G c, CoreSite (f.val x))
    (f : Pinned G) (hf : f ∈ minimizers G c) {a d} (mid : f.val base = .midpoint a d)
    (original : ∀ arm : Arm G (zeroComponent G c base), arm.OriginalWitness)
    (r : Route (localNetwork G (zeroComponent G c base) (pooledLabel c (zeroComponent G c base) a d)))
    (paid : Pays (pooledSite c base a d) r.src r.dst) : SegmentClass c (segmentOf r) := by
  classical
  let P := segmentOf r
  obtain ⟨l,rhs,_⟩ := segmentOf_spec r
  rw [← l,← rhs] at paid
  let toward := fun (arm : Arm G (zeroComponent G c base)) =>
    towardOwner c (owner arm.blue a d) arm.gate.val arm.outside
  have label (arm : Arm G (zeroComponent G c base)) :
      pooledLabel c (zeroComponent G c base) a d arm.edge arm.bit = bankTerminal arm.blue (decide (toward arm)) :=
    pooled_label_at c _ a d arm.joins arm.gate.property arm.exterior _ _ rfl
  change Pays _ (pooledLabel c (zeroComponent G c base) a d P.first.edge P.first.bit) (pooledLabel c (zeroComponent G c base) a d P.last.edge P.last.bit) at paid
  rw [label P.first,label P.last] at paid
  let flag := decide (∀ g ∈ minimizers G c, g.val base = .midpoint a d)
  have eq : pooledSite c base a d = if flag then .midpoint 0 0 else .center := by simp [pooledSite,flag]
  rw [eq] at paid
  rcases (bank_pays_iff flag _ _ _ _).mp paid with ⟨same,opp⟩|⟨cross,yes,first,last⟩
  · have banks : toward P.first ↔ ¬toward P.last := by
      by_cases x : toward P.first
      · have neg : ¬toward P.last := fun y => opp (by simp [x,y])
        exact ⟨fun _ => neg,fun _ => x⟩
      · have yes : toward P.last := by by_contra y; exact opp (by simp [x,y])
        exact ⟨fun hit => (x hit).elim,fun neg => (neg yes).elim⟩
    change towardOwner c (owner P.first.blue a d) _ _ ↔ ¬towardOwner c (owner P.last.blue a d) _ _ at banks
    rw [← same] at banks
    apply of_compatible P rfl same.symm
    by_cases pure : ∀ g ∈ minimizers G c, g.val base = .midpoint a d
    · exact pure_compatible_of_opposite dual P.first.blue a d (pin_at_gate P.first pure) (pin_at_gate P.last pure) banks
    · obtain ⟨x,y,h⟩ := crossing_if_mixed P.first (original _) f hf mid pure
      obtain ⟨z,t,j⟩ := crossing_if_mixed P.last (original _) f hf mid pure
      rw [← same] at j
      exact compatible_of_opposite_banks h j P.first.gate.property P.last.gate.property f hf mid banks
  · have pure : ∀ g ∈ minimizers G c, g.val base = .midpoint a d := of_decide_eq_true yes
    have ident (arm : Arm G (zeroComponent G c base)) (ownerBank : decide (toward arm) = true) :
        arm.outside = G.terminal (owner arm.blue a d) :=
      pure_owner_port_is_terminal c dual a d arm.bit (pin_at_gate arm pure)
        (core arm.outside) (of_decide_eq_true ownerBank)
    exact .cross a d pure cross (ident P.first first) (ident P.last last)

end Multiflow.DoubleClique.CutParity.Recovery
