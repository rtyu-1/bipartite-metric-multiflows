import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseGeneratorDimension
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparse

/-! Linear-time transport of sharp path tables on the original edge identifiers.
The two maps below invert terminal exchange and singleton padding on every
visited vertex. Their executable code never searches for a terminal or parses a walk. -/
namespace Multiflow.DoubleClique.SharpPaddingWork
open AlgorithmArithmeticSparse (Work)
open Island GeneratorAssembly GeneratorChannels
open private SmallPartCapacity.pull from Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartCapacity
variable {n m p q k : ℕ} {G : Network n m}

structure Inverse (D : Padding G p q) where
  tag : Terminal p q → Terminal n m
  vertex : Fin D.size → Fin G.nV
  tag_left : Function.LeftInverse tag D.tag
  vertex_left : Function.LeftInverse vertex D.vertex

def exchange (G : Network n m) : Inverse (swapParts G) :=
  ⟨Sum.swap,id,by intro a; cases a <;> rfl,fun _ => rfl⟩

def singleton (G : Network 1 m) : Inverse (addLeft G) where
  tag := fun t => t.elim (fun _ => .inl 0) Sum.inr
  vertex := Fin.cases (G.terminal (.inl 0)) id
  tag_left := by intro a; cases a with
    | inl i => exact congrArg Sum.inl (Subsingleton.elim 0 i)
    | inr _ => rfl
  vertex_left := fun _ => rfl

def steps {D : Padding G p q} (I : Inverse D) :
    List (Fin G.nE × Fin D.size) → Work (List (Fin G.nE × Fin G.nV))
  | [] => ⟨[],0⟩
  | (e,v)::xs =>
    let tail := steps I xs
    ⟨(e,I.vertex v)::tail.value,tail.ops+4⟩

private theorem steps_eq {D : Padding G p q} (I : Inverse D) (xs) :
    (steps I xs).value = xs.map (fun u => (u.1,I.vertex u.2)) ∧ (steps I xs).ops=4*xs.length := by
  induction xs with
  | nil => simp [steps]
  | cons a xs ih => rcases a with ⟨e,v⟩; simp [steps,ih.1,ih.2,Nat.mul_add]

private theorem inverse_data {D : Padding G p q} (I : Inverse D) (r : Route D.network) :
    I.tag r.src = (D.unroute r).src ∧ I.tag r.dst = (D.unroute r).dst ∧
      (steps I r.steps).value = (D.unroute r).steps := by
  obtain ⟨s,rfl⟩ := D.route_surjective r
  rw [D.unroute_route, (steps_eq I _).1]
  refine ⟨I.tag_left _,I.tag_left _,?_⟩
  change (s.steps.map D.step).map _=s.steps
  have fix (v : Fin G.nV) : I.vertex (D.vertex v)=v := I.vertex_left v
  simp [List.map_map,Function.comp_def,Padding.step,fix]

private def route {D : Padding G p q} (I : Inverse D) (r : Route D.network) : Work (Route G) :=
  let read := steps I r.steps
  let h := inverse_data I r
  ⟨⟨I.tag r.src,I.tag r.dst,by rw [h.1,h.2.1]; exact (D.unroute r).distinct,
    read.value,by rw [h.1,h.2.1,show read.value=_ from h.2.2]; exact (D.unroute r).walksTo,
    by rw [h.1,show read.value=_ from h.2.2]; exact (D.unroute r).simple,
    by rw [show read.value=_ from h.2.2]; exact (D.unroute r).interior⟩,read.ops+4⟩

private theorem route_eq {D : Padding G p q} (I : Inverse D) (r : Route D.network) :
    (route I r).value = D.unroute r := by
  have h := inverse_data I r
  cases eq : D.unroute r with
  | mk a b d st w s i =>
    simp only [eq] at h
    obtain ⟨h1,h2,h3⟩ := h
    cases hr : (route I r).value with
    | mk x y e ys v j l =>
      have hx := congrArg Route.src hr
      have hy := congrArg Route.dst hr
      have hz := congrArg Route.steps hr
      change I.tag r.src=x at hx
      change I.tag r.dst=y at hy
      change (steps I r.steps).value=ys at hz
      cases hx.symm.trans h1
      cases hy.symm.trans h2
      cases hz.symm.trans h3
      rfl

def rows {D : Padding G p q} (I : Inverse D) : Counts D.network → Work (Counts G)
  | [] => ⟨[],1⟩
  | (r,a)::xs =>
    let one := route I r
    let tail := rows I xs
    ⟨(one.value,a)::tail.value,one.ops+tail.ops+2⟩

theorem rows_spec {D : Padding G p q} (I : Inverse D) (xs : Counts D.network) :
    (rows I xs).value=xs.map (fun a => (D.unroute a.1,a.2)) ∧
    (rows I xs).ops ≤ 1+xs.length*(4*D.size+6) := by
  induction xs with
  | nil => simp [rows]
  | cons a xs ih =>
    rcases a with ⟨r,a⟩
    refine ⟨by simp only [rows,List.map_cons,route_eq,ih.1],?_⟩
    have h := r.simple.length_le_card
    simp only [List.length_cons,List.length_map,Fintype.card_fin] at h
    change r.steps.length + 1 ≤ D.size at h
    change (steps I r.steps).ops+4+(rows I xs).ops+2 ≤ _
    rw [(steps_eq I _).2,List.length_cons,Nat.add_mul]
    omega

abbrev Output (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) :=
  {ps : Counts G // (Optimal G c (interpret k ps) ∧ OnGrid k (interpret k ps)) ∧ ps.length≤5*G.nE^2}

def pull {D : Padding G p q} (I : Inverse D) (c : Fin G.nE → ℕ) (hk : 0<k)
    (out : Work (Output D.network c k)) : Work (Output G c k) :=
  let back := rows I out.value.val
  let ref := SmallPartCapacity.pull D c hk ⟨out.value.val,out.value.property.1⟩
  have eq : back.value = ref.val := (rows_spec I out.value.val).1
  ⟨⟨back.value,eq ▸ ref.property,by rw [(rows_spec I out.value.val).1,List.length_map]; exact out.value.property.2⟩,
    out.ops+back.ops⟩

theorem pull_ops {D : Padding G p q} (I : Inverse D) (c : Fin G.nE→ℕ) (hk : 0<k)
    (out : Work (Output D.network c k)) :
    (pull I c hk out).ops ≤ out.ops+1+5*G.nE^2*(4*D.size+6) := by
  have cap := Nat.mul_le_mul_right (4*D.size+6) out.value.property.2
  have bound := (rows_spec I out.value.val).2
  change out.ops+(rows I out.value.val).ops ≤ _
  change out.value.val.length*(4*D.size+6) ≤ 5*G.nE^2*(4*D.size+6) at cap
  omega

end Multiflow.DoubleClique.SharpPaddingWork
