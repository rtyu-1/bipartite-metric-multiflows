import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitSlots
import Multiflow.Model.Duality.DoubleCliquePinnedPadding

/-! Three pairs of link vertices name at most six terminals opposite a natural
root. Two additional names suffice to test a route without identifying any
of its endpoints with each other or a named vertex. -/

namespace Multiflow.DoubleClique.Island.NaturalFork
open private swapRoots swapRoots_dist from Multiflow.Model.Duality.DoubleCliquePinnedPadding

namespace UnitTransport
variable {n m : ℕ}

private def code {α : Type*} [DecidableEq α] {d : ℕ} [NeZero d] (l : List α) (x : α) : Fin d :=
  Fin.ofNat' d (l.idxOf x)

private theorem code_eq {α : Type*} [DecidableEq α] {d : ℕ} [NeZero d] {l : List α}
    (size : l.length ≤ d) {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    code (d := d) l x = code l y ↔ x = y := by
  have h₁ := lt_of_lt_of_le (List.idxOf_lt_length hx) size
  have h₂ := lt_of_lt_of_le (List.idxOf_lt_length hy) size
  rw [Fin.ext_iff]
  simp only [code,Fin.ofNat',Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,List.idxOf_inj hx hy]

private theorem code_val {α : Type*} [DecidableEq α] {d : ℕ} [NeZero d] {L : List α}
    (size : L.length ≤ d) {x : α} (mem : x ∈ L) : (code (d := d) L x).val = L.idxOf x :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le (List.idxOf_lt_length mem) size)

private theorem code_append {α : Type*} [DecidableEq α] {d : ℕ} [NeZero d]
    {L : List α} (l : List α) {x : α} (h : x ∈ L) : code (d := d) (L++l) x = code L x := by
  simp only [code,List.idxOf_append_of_mem h]

private def Known (L : List (Option (Fin n))) (R : List (Option (Fin m))) : Site n m → Prop
  | .center => True
  | .left x => some x ∈ L
  | .right y => some y ∈ R
  | .midpoint x y => some x ∈ L ∧ some y ∈ R

private def encode (L : List (Option (Fin n))) (R : List (Option (Fin m))) : Site n m → Site 3 8
  | .center => .center
  | .left x => .left (code L (some x))
  | .right y => .right (code R (some y))
  | .midpoint x y => .midpoint (code L (some x)) (code R (some y))

private theorem encode_dist {L : List (Option (Fin n))} {R : List (Option (Fin m))}
    (hl : L.length ≤ 3) (hr : R.length ≤ 8) {p q : Site n m}
    (hp : Known L R p) (hq : Known L R q) :
    siteDist (encode L R p) (encode L R q) = siteDist p q := by
  cases p <;> cases q <;> simp only [Known] at hp hq <;>
    simp_all [encode,siteDist,leftPrice,rightPrice,code_eq hl,code_eq hr]

private theorem extend {L : List (Option (Fin n))} {R : List (Option (Fin m))}
    (l : List (Option (Fin n))) (r : List (Option (Fin m))) {p : Site n m} (hp : Known L R p) :
    Known (L++l) (R++r) p ∧ encode (L++l) (R++r) p = encode L R p := by
  cases p <;> simp_all [Known,encode,code_append]

private theorem link_known (x : Fin n) (q : Fin 3 → Fin 2 → Site n m)
    (linked : ∀ a h, InLink (.inl x) (q a h)) (a h) :
    Known [some x] (oppositeSlots q) (q a h) := by
  have mem : rightName (q a h) ∈ oppositeSlots q := by fin_cases a <;> fin_cases h <;> simp [oppositeSlots]
  specialize linked a h
  generalize q a h = p at mem linked ⊢
  cases p <;> simp_all [InLink,Known,natural,siteDist,leftPrice,rightName]
  split_ifs at linked <;> simp_all

private def leftEnd : Terminal n m → Option (Fin n)
  | .inl x => some x
  | .inr _ => none

private def rightEnd : Terminal n m → Option (Fin m)
  | .inl _ => none
  | .inr y => some y

private def endpoint (L : List (Option (Fin n))) (R : List (Option (Fin m))) :
    Terminal n m → Terminal 3 8 := Sum.map (fun x => code L (some x)) (fun y => code R (some y))

private theorem root_encode (L : List (Option (Fin n))) (R : List (Option (Fin m)))
    (A : Terminal n m) :
    natural (endpoint L R A) = encode L R (natural A) := by cases A <;> rfl

private theorem endpoint_dist {L : List (Option (Fin n))} {R : List (Option (Fin m))}
    (hl : L.length ≤ 3) (hr : R.length ≤ 8) {A B : Terminal n m}
    (ha : Known L R (natural A)) (hb : Known L R (natural B)) :
    dist (endpoint L R A) (endpoint L R B) = dist A B := by
  have d := encode_dist hl hr ha hb
  rw [← root_encode,← root_encode,natural_distance,natural_distance] at d
  omega

private theorem index_image {α β : Type*} [DecidableEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (x : α) (l : List α) (inj : ∀ y ∈ l, f y = f x ↔ y = x) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons,List.idxOf_cons,Bool.cond_eq_ite,beq_iff_eq]
    by_cases eq : z = x
    · subst z
      simp
    · have ne : (f z == f x) ≠ true := fun h => eq ((inj z (by simp)).mp (eq_of_beq h))
      simp [ne,eq,ih (fun y hy => inj y (List.mem_cons_of_mem _ hy))]

private theorem normalized (q : Fin 3 → Fin 2 → Site n m) (L : List (Option (Fin n))) :
    SlotNormalized (fun a h => encode L (oppositeSlots q) (q a h)) := by
  let R := oppositeSlots q
  let f : Option (Fin m) → Option (Fin 8) := Option.map (fun y => code R (some y))
  have rename (p : Site n m) : rightName (encode L R p) = f (rightName p) := by cases p <;> rfl
  have image : oppositeSlots (fun a h => encode L R (q a h)) = R.map f := by
    change oppositeSlots (fun a h => encode L R (q a h)) = (oppositeSlots q).map f
    simp only [oppositeSlots,List.map_cons,List.map_nil,rename]
  have size : R.length ≤ 8 := by simp [R,oppositeSlots]
  intro b mem
  rw [image] at mem ⊢
  obtain ⟨z,hz,e⟩ := List.mem_map.mp mem
  cases z with
  | none => contradiction
  | some y =>
    have id : code (d := 8) R (some y) = b := Option.some.inj e
    subst b
    have distinct (z) (mem : z ∈ R) : f z = f (some y) ↔ z = some y := by
      cases z with
      | none => simp [f]
      | some t =>
        change some (code (d := 8) R (some t)) = some (code R (some y)) ↔ some t = some y
        rw [Option.some.injEq,code_eq size mem hz]
    change (R.map f).idxOf (f (some y)) = _
    rw [index_image f (some y) R distinct]
    exact (code_val size hz).symm

private theorem left_transfer
    (compact : ∀ q : Fin 3 → Fin 2 → Site 3 8, SlotNormalized q →
      (∀ a, InLink (.inl 0) (q a 0) ∧ InLink (.inl 0) (q a 1) ∧ siteDist (q a 0) (q a 1) = 2) →
        UnitLinkCertificate (.inl 0) q)
    (x : Fin n) (q : Fin 3 → Fin 2 → Site n m)
    (unit : ∀ a, InLink (.inl x) (q a 0) ∧ InLink (.inl x) (q a 1) ∧
      siteDist (q a 0) (q a 1) = 2) : UnitLinkCertificate (.inl x) q := by
  let L := [some x]
  let R := oppositeSlots q
  let q' (a : Fin 3) (h : Fin 2) := encode L R (q a h)
  have hroot : encode L R (natural (.inl x)) = natural (.inl 0) := by
    simp [encode,L,natural,code,Fin.ofNat']
  have rootKnown : Known L R (natural (.inl x)) := by simp [L,Known,natural]
  have linked (a h) : InLink (.inl x) (q a h) := by
    fin_cases h
    · exact (unit a).1
    · exact (unit a).2.1
  have allKnown := link_known x q linked
  have hl : L.length ≤ 3 := by simp [L]
  have hr : R.length ≤ 8 := by simp [R,oppositeSlots]
  have compactLink (a h) : InLink (.inl 0) (q' a h) := by
    rcases linked a h with e | e | e
    · exact Or.inl ((congrArg (encode L R) e).trans hroot)
    · exact Or.inr (Or.inl (congrArg (encode L R) e))
    · exact Or.inr (Or.inr (hroot ▸ (encode_dist hl hr rootKnown (allKnown a h)).trans e))
  obtain ⟨P,Q,cover⟩ := compact q' (normalized q L) fun a => ⟨compactLink a 0,compactLink a 1,
    (encode_dist hl hr (allKnown a 0) (allKnown a 1)).trans (unit a).2.2⟩
  refine ⟨P,Q,?_⟩
  intro i j ij A B ab through
  let l := [leftEnd A,leftEnd B]
  let r := [rightEnd A,rightEnd B]
  let L' := L ++ l
  let R' := R ++ r
  let f := endpoint L' R'
  have hl' : L'.length ≤ 3 := by simp [L',L,l]
  have hr' : R'.length ≤ 8 := by simp [R',R,r,oppositeSlots]
  have hA : Known L' R' (natural A) := by cases A <;> simp [Known,natural,L',R',l,r,leftEnd,rightEnd]
  have hB : Known L' R' (natural B) := by cases B <;> simp [Known,natural,L',R',l,r,leftEnd,rightEnd]
  have hs := extend l r rootKnown
  have zero : f (.inl x) = .inl 0 := by
    have n := (root_encode L' R' (.inl x)).trans (hs.2.trans hroot)
    exact Site.left.inj n ▸ rfl
  have db := endpoint_dist hl' hr' hA hB
  have da := endpoint_dist hl' hr' hA hs.1
  have dc := endpoint_dist hl' hr' hs.1 hB
  change dist (f A) (f B) = _ at db
  change dist (f A) (f (.inl x)) = _ at da
  change dist (f (.inl x)) (f B) = _ at dc
  rw [zero] at da dc
  have nz {a b : Terminal n m} (h : a ≠ b) : dist a b ≠ 0 := by
    cases a <;> cases b <;> simp_all [dist]
  have diff : f A ≠ f B := by
    intro e
    rw [e,show dist (f B) (f B) = 0 by cases f B <;> simp [dist]] at db
    exact nz ab db.symm
  have upper := cover i j ij (f A) (f B) diff (by rwa [db,da,dc])
  have pin (a h) := extend l r (allKnown a h)
  have first (a h) : siteDist (natural (f A)) (q' a h) = siteDist (natural A) (q a h) := by
    rw [show q' a h = encode L' R' (q a h) from (pin a h).2.symm,root_encode]
    exact encode_dist hl' hr' hA (pin a h).1
  have last (a h) : siteDist (q' a h) (natural (f B)) = siteDist (q a h) (natural B) := by
    rw [show q' a h = encode L' R' (q a h) from (pin a h).2.symm,root_encode]
    exact encode_dist hl' hr' (pin a h).1 hB
  simpa only [db,first,last] using upper

private theorem swap_natural (A : Terminal n m) : natural A.swap = swapRoots (natural A) := by
  cases A <;> rfl

private theorem swap_dist (A B : Terminal n m) : dist A.swap B.swap = dist A B := by
  cases A <;> cases B <;> rfl

private theorem swap_link {s : Terminal n m} {p : Site n m} (h : InLink s p) :
    InLink s.swap (swapRoots p) := by
  rcases h with rfl | rfl | d
  · exact Or.inl (swap_natural s).symm
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by rwa [swap_natural,swapRoots_dist]))

private theorem swap_certificate (s : Terminal n m) (q : Fin 3 → Fin 2 → Site n m)
    (cert : UnitLinkCertificate s.swap (fun a h => swapRoots (q a h))) :
    UnitLinkCertificate s q := by
  obtain ⟨P,Q,cover⟩ := cert
  refine ⟨P,Q,?_⟩
  intro i j ij A B ne through
  have neq : A.swap ≠ B.swap := fun eq => ne (by simpa using congrArg Sum.swap eq)
  have bound := cover i j ij A.swap B.swap neq (by simpa only [swap_dist] using through)
  simpa only [swap_natural,swapRoots_dist,swap_dist] using bound

end UnitTransport

/-- Reducing the three unit witnesses to a fixed finite model preserves the
port tolls simultaneously for every pair of endpoints in the original metric. -/
theorem transfer_normalized_unit_certificates {n m : ℕ}
    (compact : ∀ q : Fin 3 → Fin 2 → Site 3 8, SlotNormalized q →
      (∀ a, InLink (.inl 0) (q a 0) ∧ InLink (.inl 0) (q a 1) ∧ siteDist (q a 0) (q a 1) = 2) →
        UnitLinkCertificate (.inl 0) q)
    (s : Terminal n m) (q : Fin 3 → Fin 2 → Site n m)
    (unit : ∀ a, InLink s (q a 0) ∧ InLink s (q a 1) ∧ siteDist (q a 0) (q a 1) = 2) :
    UnitLinkCertificate s q := by
  cases s with
  | inl x => exact UnitTransport.left_transfer compact x q unit
  | inr x =>
    apply UnitTransport.swap_certificate
    apply UnitTransport.left_transfer compact x
    intro a
    exact ⟨UnitTransport.swap_link (unit a).1,UnitTransport.swap_link (unit a).2.1,
      (swapRoots_dist _ _).trans (unit a).2.2⟩

/-- The same reduction when a certificate is available for every labeling of the compact model. -/
theorem transfer_unit_certificates {n m : ℕ}
    (compact : ∀ q : Fin 3 → Fin 2 → Site 3 8,
      (∀ a, InLink (.inl 0) (q a 0) ∧ InLink (.inl 0) (q a 1) ∧ siteDist (q a 0) (q a 1) = 2) →
        UnitLinkCertificate (.inl 0) q)
    (s : Terminal n m) (q : Fin 3 → Fin 2 → Site n m)
    (unit : ∀ a, InLink s (q a 0) ∧ InLink s (q a 1) ∧ siteDist (q a 0) (q a 1) = 2) :
    UnitLinkCertificate s q :=
  transfer_normalized_unit_certificates (fun q _ => compact q) s q unit

end Multiflow.DoubleClique.Island.NaturalFork
