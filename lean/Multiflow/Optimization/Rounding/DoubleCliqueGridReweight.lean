import Multiflow.Algorithm.Certificates.DoubleCliqueRawParseWork
import Multiflow.Algorithm.Certificates.DoubleCliqueCertifiedValue

/-! Recover grid units from the particular optimal paths returned by the
physical solver. All comparisons use integer multiplication and equality.
The search range depends only on the requested grid, even when a capacity
or the input common denominator has arbitrarily many digits. -/
namespace Multiflow.DoubleClique.GridReweight
open GeneratorAssembly Multiflow.AlgorithmArithmeticCG Island.EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

private def multiple (d x : ℕ) : (b : ℕ) → Work (Option ℕ)
  | 0 => ⟨if x=0 then some 0 else none, 1⟩
  | b+1 =>
    if (b+1)*d=x then ⟨some (b+1), 3⟩
    else let r := multiple d x b
         ⟨r.value, r.ops+3⟩

private theorem multiple_spec (d x b : ℕ) :
    (∀ q, (multiple d x b).value=some q → q*d=x) ∧
    ((multiple d x b).value=none → ∀ q≤b, q*d≠x) ∧
    (multiple d x b).ops ≤ 3*(b+1) := by
  induction b with
  | zero =>
    by_cases h : x=0 <;> simp [multiple,h] <;> omega
  | succ b ih =>
    by_cases h : (b+1)*d=x
    · simp [multiple,h]
    · simp only [multiple,if_neg h]
      refine ⟨ih.1,?_,by have := ih.2.2; omega⟩
      intro miss q bound
      rcases Nat.eq_or_lt_of_le bound with eq|lt
      · simpa [eq] using h
      · exact ih.2.1 miss q (by omega)

private def scale (q : ℕ) : Counts G → Work (Counts G)
  | [] => ⟨[],0⟩
  | a::as => let rest := scale q as
             ⟨(a.1,q*a.2)::rest.value,rest.ops+1⟩

private theorem weight_eq {d k w z : ℕ} (hd : 0<d) (hk : 0<k) (eq : z*d=k*w) :
    (z:ℝ)/k=(w:ℝ)/d := by
  apply (div_eq_div_iff (by exact_mod_cast hk.ne') (by exact_mod_cast hd.ne')).2
  exact_mod_cast (eq.trans (Nat.mul_comm k w))

private theorem scale_spec {q d k : ℕ} (hd : 0<d) (hk : 0<k) (h : q*d=k)
    (ps : Counts G) :
    interpret k (scale q ps).value=interpret d ps ∧ (scale q ps).ops=ps.length := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    have eq : (q*a.2)*d=k*a.2 := by rw [←h]; ring
    constructor
    · change (a.1,((q*a.2:ℕ):ℝ)/k)::interpret k (scale q as).value =
        (a.1,(a.2:ℝ)/d)::interpret d as
      rw [ih.1,weight_eq hd hk eq]
    · change (scale q as).ops+1=as.length+1
      rw [ih.2]

private def boundedRows (d k : ℕ) : Counts G → Work (Option (Counts G))
  | [] => ⟨some [],0⟩
  | a::as =>
    let test := multiple d (k*a.2) k
    match test.value with
    | none => ⟨none,1+test.ops⟩
    | some w =>
      let tail := boundedRows d k as
      ⟨tail.value.map ((a.1,w)::·),1+test.ops+tail.ops⟩

private theorem bounded_spec {d k : ℕ} (hd : 0<d) (hk : 0<k) (ps : Counts G) :
    (∀ qs, (boundedRows d k ps).value=some qs → interpret k qs=interpret d ps) ∧
    ((∀ a∈ps, ∃ w≤k,w*d=k*a.2) → (boundedRows d k ps).value.isSome) ∧
    (boundedRows d k ps).ops≤(3*(k+1)+1)*ps.length := by
  induction ps with
  | nil => simp [boundedRows,interpret]
  | cons a as ih =>
    have test := multiple_spec d (k*a.2) k
    cases hit : (multiple d (k*a.2) k).value with
    | none =>
      simp only [boundedRows,hit]
      refine ⟨by simp,?_,?_⟩
      · intro all
        obtain ⟨w,lim,eq⟩ := all a List.mem_cons_self
        exact (test.2.1 hit w lim eq).elim
      · rw [List.length_cons,Nat.mul_succ]
        omega
    | some w =>
      simp only [boundedRows,hit]
      constructor
      · intro qs success
        cases tail : (boundedRows d k as).value with
        | none => simp [tail] at success
        | some bs =>
          rw [tail] at success
          change some ((a.1,w)::bs) = some qs at success
          have eq := Option.some.inj success
          clear success
          subst qs
          change (a.1,(w:ℝ)/k)::interpret k bs=(a.1,(a.2:ℝ)/d)::interpret d as
          rw [ih.1 bs tail,weight_eq hd hk (test.1 w hit)]
      constructor
      · intro all
        have ok := ih.2.1 (fun z mem => all z (.tail _ mem))
        cases h : (boundedRows d k as).value <;> simp_all
      · rw [List.length_cons,Nat.mul_succ]
        have := ih.2.2
        have := test.2.2
        omega

/-- A common change of units works also for arbitrarily large row weights.
Otherwise each path is tested separately for a numerator between 0 and k. -/
def rows (d k : ℕ) (ps : Counts G) : Work (Option (Counts G)) :=
  let den := multiple d k k
  match den.value with
  | some q => let r := scale q ps
              ⟨some r.value,den.ops+r.ops⟩
  | none => let r := boundedRows d k ps
            ⟨r.value,den.ops+r.ops⟩

theorem rows_spec {d k : ℕ} (hd : 0<d) (hk : 0<k) (ps : Counts G) :
    (∀ qs, (rows d k ps).value=some qs → interpret k qs=interpret d ps) ∧
    ((∃ q≤k,q*d=k) ∨ (∀ a∈ps,∃ w≤k,w*d=k*a.2) → (rows d k ps).value.isSome) ∧
    (rows d k ps).ops≤(3*(k+1)+1)*(ps.length+1) := by
  have den := multiple_spec d k k
  cases hit : (multiple d k k).value with
  | some q =>
    have spec := scale_spec hd hk (den.1 q hit) ps
    simp only [rows,hit,Option.some.injEq,spec.2]
    refine ⟨fun _ eq => eq ▸ spec.1,fun _ => rfl,by
      rw [Nat.mul_succ]
      have le := Nat.le_mul_of_pos_left ps.length (by omega : 0<3*(k+1)+1)
      have := den.2.2
      omega⟩
  | none =>
    have spec := bounded_spec hd hk ps
    simp only [rows,hit]
    refine ⟨spec.1,?_,?_⟩
    · rintro (⟨q,bound,eq⟩|h)
      · exact (den.2.1 hit q bound eq).elim
      · exact spec.2.1 h
    · rw [Nat.mul_succ]
      have := spec.2.2
      have := den.2.2
      omega

/-- On a unit-capacity graph the test recognizes the prescribed grid exactly
for the submitted physical path table, even with an unreduced denominator. -/
theorem unit_iff {d k : ℕ} (hd : 0<d) (hk : 0<k) (ps : Counts G) {c : Fin G.nE → ℕ}
    (unit : ∀ e,c e≤1) (fit : Feasible G c (interpret d ps)) :
    (rows d k ps).value.isSome ↔ OnGrid k (interpret d ps) := by
  constructor
  · intro pass
    obtain ⟨qs,hit⟩ := Option.isSome_iff_exists.mp pass
    rw [←(rows_spec hd hk ps).1 qs hit]
    exact grid_interpret k hk qs
  · intro grid
    apply (rows_spec hd hk ps).2.1 (Or.inr ?_)
    intro z mem
    have seen : ∃ e,z.1.uses e=true := by
      cases h : z.1.steps with
      | nil =>
        have same := z.1.walksTo
        rw [h] at same
        exact (z.1.distinct (G.terminal_injective same)).elim
      | cons step rest => exact ⟨step.1,by simp [Route.uses,h]⟩
    obtain ⟨e,used⟩ := seen
    have weight : z.2 ≤ RawPaths.loadUnits ps e := by
      apply List.le_sum_of_mem
      exact List.mem_map.mpr ⟨z,mem,by simp [used]⟩
    have cap := fit.2 e
    rw [RawPaths.load_interpret] at cap
    have bound : RawPaths.loadUnits ps e≤c e*d := by
      exact_mod_cast (div_le_iff₀ (by exact_mod_cast hd : 0<(d:ℝ))).mp cap
    have wd : z.2≤d := weight.trans (bound.trans (by simpa using Nat.mul_le_mul_right d (unit e)))
    obtain ⟨w,hw⟩ := grid (z.1,(z.2:ℝ)/d) (List.mem_map.mpr ⟨z,mem,rfl⟩)
    change (k:ℝ)*((z.2:ℝ)/d)=w at hw
    rw [←mul_div_assoc] at hw
    have eq : k*z.2=w*d := by
      exact_mod_cast (div_eq_iff (by exact_mod_cast hd.ne' : (d:ℝ)≠0)).mp hw
    exact ⟨w,Nat.le_of_mul_le_mul_right (eq.symm.le.trans (Nat.mul_le_mul_left k wd)) hd,eq.symm⟩

variable {k : ℕ}

abbrev Output (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) :=
  {ps : Counts G // Optimal G c (interpret k ps) ∧ OnGrid k (interpret k ps)}

/-- Parse the submitted certificate once, keeping the metered parse and its
optimality proof together. -/
private def parsed (c : Fin G.nE → ℕ) (a : Answer G) (ok : a.check c=true) :
    Work {ps : Counts G // RawPaths.parse G a.paths=some ps ∧ Optimal G c (interpret a.pathDen ps)} :=
  let r := RawParseWork.parseWithWork G a.paths
  have sound := OutputCheck.check_sound G c a.pathDen a.paths a.dualDen a.lengths
    (Bool.and_eq_true_iff.mp ok).1
  ⟨match h : r.value with
  | none => False.elim (by
      obtain ⟨ps,eq,_,_⟩ := sound
      have spec := (RawParseWork.parse_spec G a.paths).1
      change r.value = _ at spec
      rw [h,eq] at spec
      contradiction)
  | some ps => ⟨ps,by
      obtain ⟨qs,eq,opt,_⟩ := sound
      have spec := (RawParseWork.parse_spec G a.paths).1
      change r.value = _ at spec
      rw [h,eq] at spec
      cases Option.some.inj spec
      exact ⟨eq,opt⟩⟩,r.ops⟩

private theorem parsed_ops (c : Fin G.nE → ℕ) (a : Answer G) (ok : a.check c=true) :
    (parsed c a ok).ops=(RawParseWork.parseWithWork G a.paths).ops := by
  rfl

/-- A failed conversion leaves the checked dual and its physical input
available to a caller. A successful conversion returns the certified list
on the requested grid, without executing the feasibility checker again. -/
def attempt (hk : 0<k) (c : Fin G.nE → ℕ) (a : Answer G) (ok : a.check c=true) :
    Work (Option (Output G c k)) :=
  let read := parsed c a ok
  let x := rows a.pathDen k read.value.val
  let hd := (OutputCheck.check_primal_dual G c a.pathDen a.paths a.dualDen a.lengths
    (Bool.and_eq_true_iff.mp ok).1).choose_spec.2.1
  ⟨match h : x.value with
  | none => none
  | some qs => some ⟨qs,by
      have eq := (rows_spec hd hk read.value.val).1 qs h
      exact ⟨eq.symm ▸ read.value.property.2,grid_interpret k hk _⟩⟩,read.ops+x.ops⟩

private theorem attempt_ops (hk : 0<k) (c : Fin G.nE → ℕ) (a : Answer G) (ok : a.check c=true) :
    (attempt hk c a ok).ops=(parsed c a ok).ops+(rows a.pathDen k (parsed c a ok).value.val).ops := by
  rfl

theorem attempt_complete (hk : 0<k) (c : Fin G.nE → ℕ) (a : Answer G) (ok : a.check c=true)
    {ps : Counts G} (hp : RawPaths.parse G a.paths = some ps)
    (fit : (∃ q≤k,q*a.pathDen=k) ∨ (∀ z∈ps,∃ w≤k,w*a.pathDen=k*z.2)) :
    (attempt hk c a ok).value.isSome := by
  let r := parsed c a ok
  have eq : r.value.val=ps := Option.some.inj (r.value.property.1.symm.trans hp)
  have hd := (OutputCheck.check_primal_dual G c a.pathDen a.paths a.dualDen a.lengths
    (Bool.and_eq_true_iff.mp ok).1).choose_spec.2.1
  have found := (rows_spec hd hk ps).2.1 fit
  rw [←eq] at found
  simp only [attempt]
  split
  · next h =>
      change (rows a.pathDen k r.value.val).value=none at h
      rw [h] at found
      contradiction
  · rfl

theorem attempt_work (hk : 0<k) (c : Fin G.nE → ℕ) (a : Answer G) (ok : a.check c=true) :
    (attempt hk c a ok).ops ≤ G.nV+a.paths.length*(18*(G.nV+1)^2)+
      (3*(k+1)+1)*(a.paths.length+1) := by
  let r := parsed c a ok
  have render := RawPaths.parse_render a.paths r.value.property.1
  have len : r.value.val.length=a.paths.length := by simpa using congrArg List.length render
  have hd := (OutputCheck.check_primal_dual G c a.pathDen a.paths a.dualDen a.lengths
    (Bool.and_eq_true_iff.mp ok).1).choose_spec.2.1
  rw [attempt_ops,parsed_ops]
  exact Nat.add_le_add (RawParseWork.parse_accepted G r.value.property.1)
    ((rows_spec hd hk r.value.val).2.2.trans_eq (by rw [len]))

end Multiflow.DoubleClique.GridReweight
