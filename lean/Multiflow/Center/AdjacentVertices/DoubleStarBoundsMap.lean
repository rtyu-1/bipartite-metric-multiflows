import Multiflow.Center.AdjacentVertices.DoubleStarBounds

/-! A two-star cost certificate only uses distances between the named
sites. Its interpretation therefore works even when the physical network
has fewer than five terminals of a color. -/
namespace Multiflow.DoubleClique.DoubleStar
open Island Island.SitePrice
variable {n m a b : ℕ}
variable (f : Site n m → Site a b) (S : Site n m → Prop)
  (center : f .center = .center) (sc : S .center)
  (dist : ∀ u v, S u → S v → siteDist (f u) (f v) = siteDist u v)

include center in
private theorem get_map (l : List (Site n m)) (i : ℕ) :
    (l.map f).getD i .center = f (l.getD i .center) := by
  induction l generalizing i with
  | nil => simp [center]
  | cons z l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

include sc in
private theorem get_mem (l : List (Site n m)) (all : ∀ z ∈ l, S z) (i : ℕ) :
    S (l.getD i .center) := by
  induction l generalizing i with
  | nil => simpa using sc
  | cons z l ih =>
    cases i with
    | zero => exact all _ List.mem_cons_self
    | succ i => exact ih (fun z hz => all z (List.mem_cons_of_mem _ hz)) i

include dist in
private theorem fee_map (u : Site n m) (su : S u) (l : List (Site n m)) (all : ∀ z ∈ l, S z) :
    fee (f u) (l.map f) = fee u l := by
  unfold fee
  rw [List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left fun z hz => dist u z su (all _ hz)

include center in
private theorem arms_map (l : List (Site n m)) :
    rightArms (l.map f) = (rightArms l).map f := by
  simp only [rightArms,List.length_map,get_map f center]
  split <;> rfl

include sc in
private theorem arms_mem (l : List (Site n m)) (all : ∀ z ∈ l, S z) :
    ∀ z ∈ rightArms l, S z := by
  intro z hz
  unfold rightArms at hz
  split at hz <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  · exact hz ▸ get_mem S sc l all 4
  · rcases hz with rfl|rfl <;> apply get_mem S sc l all

include dist in
private theorem split_map (r p q : Site n m) (hr : S r) (hp : S p) (hq : S q)
    (other : List (Site n m)) (all : ∀ z ∈ other, S z) (k : ℕ) (u : Site n m) (su : S u) :
    splitBill (f r) (f p) (f q) (other.map f) k (f u) = splitBill r p q other k u := by
  unfold splitBill
  rw [fee_map f S dist u su other all]
  split <;> simp_all only [dist]

include center sc dist in
private theorem scaled_map (r p q u v : Site n m)
    (hr : S r) (hp : S p) (hq : S q) (hu : S u) (hv : S v)
    (arms ports : List (Site n m)) (sa : ∀ z ∈ arms, S z) (sp : ∀ z ∈ ports, S z) (k : ℕ) :
    scaledLocal (f r) (arms.map f) (f p) (f q) (ports.map f) k (f u) (f v) =
      scaledLocal r arms p q ports k u v := by
  simp only [scaledLocal,List.length_map]
  split
  · rw [←List.map_append]
    exact split_map f S dist _ _ _ hr hp hq _ (fun z h => (List.mem_append.mp h).elim (sa z) (sp z)) _ _ hu
  split
  · simp only [get_map f center]
    change splitBill _ _ _ ([r,p,q].map f) _ _ = _
    apply split_map f S dist <;> first | apply get_mem S sc _ sa | apply get_mem S sc _ sp | exact hu |
      simp_all
  · simp only [keepBill,List.length_map,get_map f center,
      fee_map f S dist v hv arms sa,fee_map f S dist v hv ports sp,
      dist u r hu hr,dist u v hu hv,dist u p hu hp,dist u q hu hq,
      dist v _ hv (get_mem S sc ports sp 0),dist v _ hv (get_mem S sc ports sp 1)]

include center sc dist in
theorem extension_map (p row : List (Site n m)) (sp : ∀ z ∈ p, S z) (sr : ∀ z ∈ row, S z)
    (k : ℕ) (u v : Site n m) (hu : S u) (hv : S v) :
    extension (p.map f) (row.map f) k (f u) (f v) = extension p row k u v := by
  simp only [extension,get_map f center,arms_map f center,←List.map_drop]
  exact scaled_map f S center sc dist _ _ _ _ _ (get_mem S sc p sp 0)
    (get_mem S sc row sr 0) (get_mem S sc row sr 1) hu hv _ _
    (arms_mem S sc p sp) (fun z h => sr _ (List.mem_of_mem_drop h)) k

def mapSeed (f : Site n m → Site a b) (s : List (Site n m) × ℤ) :=
  (s.1.map f, s.2)

include dist in
private theorem seed_map (right : Bool) (s p q : Site n m) (hs : S s)
    (arms : List (Site n m)) (sa : ∀ z ∈ arms, S z) :
    witnessSeed right (f s) (f p) (f q) (arms.map f) = mapSeed f (witnessSeed right s p q arms) := by
  cases right <;> simp [witnessSeed,mapSeed,fee_map f S dist _ hs _ sa]

include dist in
private theorem three_map (right : Bool) (r x y z : Site n m) (hr : S r) (hy : S y) (hz : S z)
    (arms : List (Site n m)) (sa : ∀ j ∈ arms, S j) :
    oneArmSeeds right (f r) (f x) (f y) (f z) (arms.map f) =
      (oneArmSeeds right r x y z arms).map (mapSeed f) := by
  simp [oneArmSeeds,seed_map f S dist _ _ _ _ hr _ sa, seed_map f S dist _ _ _ _ hy _ sa,
    seed_map f S dist _ _ _ _ hz _ sa]

include dist in
theorem seedsFor_map (pat : List (Site n m)) (sp : ∀ z ∈ pat, S z) :
    seedsFor (pat.map f) = (seedsFor pat).map (mapSeed f) := by
  rcases pat with _|⟨r,l⟩; · rfl
  rcases l with _|⟨x,l⟩; · rfl
  rcases l with _|⟨y,l⟩; · rfl
  rcases l with _|⟨z,l⟩; · rfl
  rcases l with _|⟨t,l⟩; · rfl
  rcases l with _|⟨u,l⟩; · rfl
  rcases l with _|⟨v,l⟩; · rfl
  rcases l with _|⟨w,l⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,and_true] at sp
    obtain ⟨hr,_,hy,hz,ht,hu,hv,_⟩ := sp
    change oneArmSeeds false (f r) (f x) (f y) (f z) ([t,u].map f) ++ _ = _
    rw [three_map f S dist _ _ _ _ _ hr hy hz _ (by simp_all)]
    simp only [seedsFor,mapSeed,List.map_append,List.map_cons,List.map_nil,dist _ _ hr hv]
  · rcases l with _|⟨_,_⟩
    · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,and_true] at sp
      obtain ⟨hr,_,hy,hz,ht,_,hv,hw,_⟩ := sp
      change oneArmSeeds false (f r) (f x) (f y) (f z) ([t].map f) ++
        oneArmSeeds true (f t) (f u) (f v) (f w) ([r].map f) = _
      rw [three_map f S dist _ _ _ _ _ hr hy hz _ (by simp_all),
        three_map f S dist true t u v w ht hv hw [r] (by simp_all)]
      rfl
    · rfl

end Multiflow.DoubleClique.DoubleStar
