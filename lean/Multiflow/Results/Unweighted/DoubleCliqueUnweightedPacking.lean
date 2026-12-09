import Multiflow.Results.FixedDemands.DoubleCliqueTriangle
import Multiflow.Results.FixedDemands.DoubleTriangleLower
import Multiflow.Model.TerminalMetrics.DoubleCliquePadding
import Multiflow.Results.Fractionality.DoubleCliqueScaling

/-! Unweighted path packing on two disjoint cliques. Simple paths may
pass through further terminals, as required by the unweighted problem. -/
namespace Multiflow.DoubleClique.SameColourPacking

variable {n m : ℕ} {G : Network n m}

/-- A simple path with distinct endpoints in the same part. -/
structure Path (G : Network n m) where
  src : Terminal n m
  dst : Terminal n m
  distinct : src ≠ dst
  same : dist src dst = 2
  steps : List (Fin G.nE × Fin G.nV)
  walksTo : G.WalksTo (G.terminal src) steps (G.terminal dst)
  simple : (G.terminal src :: steps.map Prod.snd).Nodup

abbrev Packing (G : Network n m) := List (Path G × ℝ)

def Path.uses (p : Path G) (e : Fin G.nE) : Bool := (p.steps.map Prod.fst).contains e

noncomputable def mass (F : Packing G) : ℝ := (F.map Prod.snd).sum

noncomputable def edgeLoad (F : Packing G) (e : Fin G.nE) : ℝ :=
  (F.map fun a => if a.1.uses e then a.2 else 0).sum

def Valid (c : Fin G.nE → ℕ) (F : Packing G) : Prop :=
  (∀ a ∈ F, 0 ≤ a.2) ∧ ∀ e, edgeLoad F e ≤ (c e : ℝ)

def Grid (k : ℕ) (F : Packing G) : Prop :=
  ∀ a ∈ F, ∃ z : ℕ, (k : ℝ) * a.2 = (z : ℝ)

def GridMaximum (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) : Prop :=
  ∃ F : Packing G, Valid c F ∧ (∀ H : Packing G, Valid c H → mass H ≤ mass F) ∧ Grid k F

def General (n m k : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), GridMaximum G c k

def Euler (n m k : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), InnerEuler G c → GridMaximum G c k

private noncomputable def scaled (s : ℝ) (F : Packing G) : Packing G :=
  F.map fun a => (a.1, s*a.2)

private theorem mass_scale (s : ℝ) (F : Packing G) : mass (scaled s F) = s * mass F := by
  induction F with
  | nil => simp [mass, scaled]
  | cons a F ih =>
    change s * a.2 + mass (scaled s F) = s * (a.2 + mass F)
    rw [ih, mul_add]

private theorem load_scale (s : ℝ) (F : Packing G) (e : Fin G.nE) :
    edgeLoad (scaled s F) e = s * edgeLoad F e := by
  induction F with
  | nil => simp [edgeLoad, scaled]
  | cons a F ih =>
    change (if a.1.uses e then s*a.2 else 0) + edgeLoad (scaled s F) e =
        s * ((if a.1.uses e then a.2 else 0) + edgeLoad F e)
    rw [ih, mul_add]
    by_cases h : a.1.uses e = true <;> simp [h]

private theorem valid_scale {c d : Fin G.nE → ℕ} {s : ℝ} {F : Packing G}
    (hs : 0 ≤ s) (hc : ∀ e, s*(c e : ℝ) ≤ (d e : ℝ)) (h : Valid c F) :
    Valid d (scaled s F) := by
  refine ⟨?_,fun e => ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg hs (h.1 b hb)
  · rw [load_scale]
    exact (mul_le_mul_of_nonneg_left (h.2 e) hs).trans (hc e)

theorem general_of_euler {k : ℕ} (h : Euler n m k) : General n m (2*k) := by
  intro G c
  let d := doubleCapacity (G := G) c
  have hd (e) : (d e : ℝ) = 2*(c e : ℝ) := by simp [d,doubleCapacity]
  obtain ⟨F,valid,best,grid⟩ := h G d (innerEuler_doubleCapacity c)
  refine ⟨scaled (1/2) F,valid_scale (by norm_num) (fun e => by rw [hd]; linarith) valid,?_,?_⟩
  · intro H hH
    have comp := best (scaled 2 H) (valid_scale (by norm_num) (fun e => (hd e).ge) hH)
    rw [mass_scale] at comp ⊢
    linarith
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,hz⟩ := grid b hb
    refine ⟨z,?_⟩
    change ((2*k : ℕ) : ℝ)*((1/2)*b.2) = _
    push_cast
    rw [← hz]
    ring

open private Triangle.asMetric Triangle.same_dist Triangle.walk_iff from Multiflow.Results.FixedDemands.DoubleCliqueTriangle

private def prescribedPath {G : Instance} (p : Multiflow.Route (Stems.attach G)) :
    Path (Triangle.network (Stems.attach G)) :=
  let r := Triangle.asMetric p
  ⟨r.src,r.dst,r.distinct,Triangle.same_dist p.commodity,r.steps,r.walksTo,r.simple⟩

private theorem candidate_of_quotas {G : Instance} {k : ℕ} (P : RealStock (Stems.attach G))
    (nn : ∀ a ∈ P, 0 ≤ a.2) (hq : ∀ j, P.amount j = (G.demand j : ℝ))
    (hc : ∀ e, P.load e ≤ ((Stems.attach G).capacity e : ℝ))
    (grid : ∀ a ∈ P, ∃ z : ℕ, (k : ℝ)*a.2 = (z : ℝ)) :
    ∃ H : Packing (Triangle.network (Stems.attach G)),
      Valid (Stems.attach G).capacity H ∧
      Gamma.prescribedTarget (fun j => (G.demand j : ℝ)) = 4 * mass H ∧ Grid k H := by
  let lift (Q : RealStock (Stems.attach G)) := Q.map fun a => (prescribedPath a.1,a.2)
  have loads (Q : RealStock (Stems.attach G)) (e) : edgeLoad (lift Q) e = Q.load e := by
    induction Q with
    | nil => rfl
    | cons a tail ih =>
      change (if a.1.uses e then a.2 else 0) + edgeLoad (lift tail) e = _ + _
      rw [ih]
      rfl
  have weights : mass (lift P) = (P.map Prod.snd).sum := by
    simp [mass, lift, List.map_map, Function.comp_def]
  refine ⟨lift P, ⟨?_,fun e => (loads P e).le.trans (hc e)⟩,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact nn b hb
  · have h : RealStock.amount P = fun j => (G.demand j : ℝ) := funext hq
    rw [Gamma.prescribedTarget, ← h, Gamma.quota_sum, weights]
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact grid b hb

private theorem canonical {G : Instance} (p : Path (Triangle.network G)) :
    ∃ r : Multiflow.Route G, ∀ e, r.uses e = true → p.uses e = true := by
  rcases p with ⟨s,t,ne,same,xs,walk,nd⟩
  have hw := (Triangle.walk_iff G xs _ _).mp walk
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      obtain ⟨r,_,keep⟩ := Gamma.routed_walk (h := false) (fun h => ne (congrArg Sum.inl h)) xs hw
      exact ⟨r,fun e he => List.contains_iff_mem.mpr (keep e he)⟩
    | inr j => simp [dist] at same
  | inr i =>
    cases t with
    | inl j => simp [dist] at same
    | inr j =>
      obtain ⟨r,_,keep⟩ := Gamma.routed_walk (h := true) (fun h => ne (congrArg Sum.inr h)) xs hw
      exact ⟨r,fun e he => List.contains_iff_mem.mpr (keep e he)⟩

private theorem canonical_stock {G : Instance} {k : ℕ} (F : Packing (Triangle.network G))
    (nn : ∀ a ∈ F, 0 ≤ a.2) (grid : Grid k F) :
    ∃ Q : Gamma.FreeStock G, (∀ a ∈ Q, 0 ≤ a.2) ∧
      (∀ e, Gamma.freeLoad Q e ≤ edgeLoad F e) ∧ Gamma.objective Q = 4 * mass F ∧
      ∀ a ∈ Q, ∃ z : ℕ, (k : ℝ)*a.2 = (z : ℝ) := by
  induction F with
  | nil => exact ⟨[],by simp,fun e => by rfl,by simp [mass,Gamma.objective],by simp⟩
  | cons a F ih =>
    obtain ⟨r,keep⟩ := canonical a.1
    obtain ⟨Q,qn,ql,qv,qg⟩ := ih (fun b hb => nn b (List.mem_cons_of_mem _ hb))
      (fun b hb => grid b (List.mem_cons_of_mem _ hb))
    have pos := nn a List.mem_cons_self
    refine ⟨(.same r,a.2)::Q,List.forall_mem_cons.mpr ⟨pos,qn⟩,?_,?_,
      List.forall_mem_cons.mpr ⟨grid a List.mem_cons_self,qg⟩⟩
    · intro e
      change (if r.uses e then a.2 else 0) + Gamma.freeLoad Q e ≤
        (if a.1.uses e then a.2 else 0) + edgeLoad F e
      apply add_le_add _ (ql e)
      by_cases he : r.uses e = true
      · simp [he,keep e he]
      · simp [he]; split <;> simp [pos]
    · change a.2*4 + Gamma.objective Q = 4*(a.2+mass F)
      rw [qv]
      ring

/-- A same-group packing optimum on the private stems attains the six
prescribed quotas, including when some stem capacity is zero. -/
theorem fixed_bound_of_general {k : ℕ} (h : General 3 3 k) : FixedTriangleBound k := by
  intro G feas
  obtain ⟨F,valid,best,grid⟩ := h (Triangle.network (Stems.attach G)) (Stems.attach G).capacity
  obtain ⟨P,nnP,hqP,hcP⟩ := Stems.extend_fractional feas
  obtain ⟨H,hH,target,_⟩ := candidate_of_quotas (k := 0) P nnP hqP hcP
    (fun a _ => ⟨0,by simp⟩)
  obtain ⟨Q,nn,loadQ,qv,qg⟩ := canonical_stock F valid.1 grid
  apply Gamma.fixedGrid_of_stem_target Q ⟨nn,fun e => (loadQ e).trans (valid.2 e)⟩ _ qg
  rw [qv,target]
  linarith only [best H hH]

open private Triangle.metric_candidate Triangle.canonical_stock from Multiflow.Results.FixedDemands.DoubleCliqueTriangle
open private Gamma.grid_samePart from Multiflow.Results.FixedDemands.DoubleTriangleGrid

/-- For fractionally feasible prescribed demands on two triangles, moving the
six terminals to private leaves forces the full terminal budget to be attained.
On this class of networks a weighted optimal grid transfers to the unweighted
packing problem on the identical edges and with the identical denominator. -/
theorem stem_grid_of_metric {G : Instance} {k : ℕ} (feas : G.FractionallyFeasible)
    (metric : GridOpt (Triangle.network (Stems.attach G)) (Stems.attach G).capacity k) :
    GridMaximum (Triangle.network (Stems.attach G)) (Stems.attach G).capacity k := by
  obtain ⟨F,⟨valid,best⟩,grid⟩ := metric
  obtain ⟨J,jv,js⟩ := Triangle.metric_candidate feas
  obtain ⟨Q,qn,ql,qs,qg⟩ := Triangle.canonical_stock
    (P := fun w => ∃ z : ℕ, (k : ℝ)*w = (z : ℝ)) F valid.1 grid
  have qv : Gamma.FreeValid (fun e => ((Stems.attach G).capacity e : ℝ)) Q :=
    ⟨qn,fun e => (ql e).trans (valid.2 e)⟩
  have hit : Gamma.prescribedTarget (fun j => (G.demand j : ℝ)) ≤ Gamma.objective Q := by
    rw [js,qs]
    linarith only [best J jv]
  obtain ⟨nn,quota,loads⟩ := Gamma.recover_samePart (Gamma.privateStem_caps G) Q qv hit
  obtain ⟨H,hv,score,hg⟩ := candidate_of_quotas (Gamma.samePart Q) nn quota
    (fun e => (loads e).le.trans (qv.2 e)) (Gamma.grid_samePart Q qg)
  refine ⟨H,hv,?_,hg⟩
  intro S sv
  obtain ⟨U,un,ul,us,_⟩ := canonical_stock (k := 0) S sv.1 (fun a _ => ⟨0,by simp⟩)
  have upper := Gamma.objective_le_prescribedTarget (Gamma.privateStem_caps G) U
    ⟨un,fun e => (ul e).trans (sv.2 e)⟩
  rw [us,score] at upper
  linarith

open private Padding.walk_map Padding.walk_image Padding.verts from Multiflow.Model.TerminalMetrics.DoubleCliquePadding

private def paddedPath {p q : ℕ} (D : Padding G p q) (r : Path G) : Path D.network where
  src := D.tag r.src
  dst := D.tag r.dst
  distinct := fun h => r.distinct (D.tag.injective h)
  same := (D.metric _ _).trans r.same
  steps := r.steps.map D.step
  walksTo := by
    change D.network.WalksTo (D.site (D.tag r.src)) _ (D.site (D.tag r.dst))
    rw [D.commute, D.commute]
    exact (Padding.walk_map D _ _ _).2 r.walksTo
  simple := by
    change (D.site (D.tag r.src) :: _).Nodup
    rw [D.commute]
    erw [Padding.verts D r.steps]
    exact r.simple.map D.vertex.injective

private theorem padded_surj {p q : ℕ} (D : Padding G p q) : Function.Surjective (paddedPath D) := by
  rintro ⟨s,t,hst,same,xs,hw,hs⟩
  have hsrc : ∃ a, s = D.tag a := by
    cases xs with
    | nil => exact False.elim (hst (D.site.injective hw))
    | cons x xs =>
      rcases x with ⟨e,w⟩
      obtain ⟨hj,_⟩ := hw
      rcases hj with h|h
      · exact D.oldSite s _ (congrArg Prod.fst h).symm
      · exact D.oldSite s _ (congrArg Prod.snd h).symm
  obtain ⟨a,rfl⟩ := hsrc
  change D.network.WalksTo (D.site (D.tag a)) xs (D.site t) at hw
  rw [D.commute] at hw
  obtain ⟨w,ys,he,hx⟩ := Padding.walk_image D xs _ _ hw
  obtain ⟨b,rfl⟩ := D.oldSite t w he
  subst xs
  rw [D.commute] at hw
  have hwalk := (Padding.walk_map D _ _ _).1 hw
  change (D.site (D.tag a) :: _).Nodup at hs
  rw [D.commute] at hs
  erw [Padding.verts D ys] at hs
  have hsimple : (G.terminal a :: ys.map Prod.snd).Nodup := List.Nodup.of_map D.vertex hs
  refine ⟨⟨a,b,fun h => hst (congrArg D.tag h),(D.metric _ _).symm.trans same,ys,hwalk,hsimple⟩,rfl⟩

private def padded {p q : ℕ} (D : Padding G p q) (F : Packing G) : Packing D.network :=
  F.map fun a => (paddedPath D a.1, a.2)

private theorem padded_all {p q : ℕ} (D : Padding G p q) : Function.Surjective (padded D) := by
  intro H
  induction H with
  | nil => exact ⟨[],rfl⟩
  | cons a H ih =>
    rcases a with ⟨r,w⟩
    obtain ⟨s,rfl⟩ := padded_surj D r
    obtain ⟨F,rfl⟩ := ih
    exact ⟨(s,w)::F,rfl⟩

private theorem padded_mass {p q : ℕ} (D : Padding G p q) (F : Packing G) :
    mass (padded D F) = mass F := by simp [mass,padded,List.map_map,Function.comp_def]

private theorem padded_valid {p q : ℕ} (D : Padding G p q) (c : Fin G.nE → ℕ) (F : Packing G) :
    Valid (G := D.network) c (padded D F) ↔ Valid c F := by
  have uses (r : Path G) (e) : (paddedPath D r).uses e = r.uses e := by
    simp [Path.uses,paddedPath,Padding.step,List.map_map,Function.comp_def]
  have loads (e) : edgeLoad (padded D F) e = edgeLoad F e := by
    simp [edgeLoad,padded,List.map_map,Function.comp_def,uses]
  constructor
  · intro h
    exact ⟨fun a ha => h.1 (paddedPath D a.1,a.2) (List.mem_map.mpr ⟨a,ha,rfl⟩),
      fun e => by simpa only [loads] using h.2 e⟩
  · intro h
    refine ⟨?_, fun e => by simpa only [loads] using h.2 e⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact h.1 b hb

private theorem unpad {p q k : ℕ} (D : Padding G p q) (c : Fin G.nE → ℕ)
    (h : GridMaximum D.network c k) : GridMaximum G c k := by
  obtain ⟨H,valid,best,grid⟩ := h
  obtain ⟨F,rfl⟩ := padded_all D H
  refine ⟨F,(padded_valid D c F).1 valid,?_,fun a ha =>
    grid (paddedPath D a.1,a.2) (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩
  intro S hs
  simpa only [padded_mass] using best (padded D S) ((padded_valid D c S).2 hs)

theorem general_mono {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ m) (h : General n m k) :
    General i j k := by
  have swap {a b : ℕ} (hb : General b a k) : General a b k := by
    intro G c
    exact unpad (swapParts G) c (hb (swapParts G).network c)
  have left {a b c : ℕ} (hab : a ≤ b) : General b c k → General a c k := by
    induction hab with
    | refl => exact id
    | step _ ih =>
      intro H
      apply ih
      intro G cap
      exact unpad (addLeft G) cap (H (addLeft G).network cap)
  exact swap (left hj (swap (left hi h)))

theorem denominator_obstructions {k : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (General n m k → 4 ∣ k) ∧ (Euler n m k → 2 ∣ k) := by
  have lower {d : ℕ} (h : General n m d) : 4 ∣ d :=
    fixedTriangle_denominator_dvd (fixed_bound_of_general (general_mono hn hm h))
  refine ⟨lower,fun h => ?_⟩
  have hd := lower (general_of_euler h)
  omega

private theorem enlarge {k d : ℕ} {c : Fin G.nE → ℕ}
    (hd : d ∣ k) (h : GridMaximum G c d) : GridMaximum G c k := by
  obtain ⟨r,rfl⟩ := hd
  obtain ⟨F,valid,best,grid⟩ := h
  refine ⟨F,valid,best,fun a ha => ?_⟩
  obtain ⟨z,hz⟩ := grid a ha
  exact ⟨r*z,by push_cast; rw [mul_comm (d:ℝ),mul_assoc,hz]⟩

/-- For each pair of part sizes the full positive-grid classification is
equivalent to existence at denominator two on every inner-Eulerian input. -/
theorem half_iff_spectrum (hn : 3 ≤ n) (hm : 3 ≤ m) :
    Euler n m 2 ↔ ∀ k : ℕ, 0 < k →
      (Euler n m k ↔ 2 ∣ k) ∧ (General n m k ↔ 4 ∣ k) := by
  constructor
  · intro half k _
    have quarter : General n m 4 := general_of_euler half
    obtain ⟨lg,le⟩ := denominator_obstructions (k := k) hn hm
    exact ⟨⟨le,fun hd G c eu => enlarge hd (half G c eu)⟩,
      ⟨lg,fun hd G c => enlarge hd (quarter G c)⟩⟩
  · intro spec
    exact (spec 2 (by decide)).1.2 (dvd_refl 2)

end Multiflow.DoubleClique.SameColourPacking
