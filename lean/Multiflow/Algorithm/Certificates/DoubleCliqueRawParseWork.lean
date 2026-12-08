import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCG

/-! A metered parser for original physical edge IDs. The checked value agrees
with `RawPaths.parse` even on malformed inputs. Charges count endpoint and
edge-ID lookups, numeric comparisons and scans of identifier lists. Endpoint
accesses use indexed graph tables. Counters do not include their own updates. -/
namespace Multiflow.DoubleClique.RawParseWork

open GeneratorAssembly RawPaths Multiflow.AlgorithmArithmeticCG
open private Trace Trace.steps Trace.walks Trace.numbers Trace.finish trace nextVertex terminalAt terminalAt_root from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
variable {n m : ℕ} (G : Network n m)

private abbrev Checked {α : Type} (x : Option α) (b : ℕ) :=
  {r : BoundedWork (Option α) b // r.value = x}

private def distinctLabels (s t : Terminal n m) : BoundedWork (Decidable (s≠t)) 2 :=
  match s,t with
  | .inl _, .inl _ | .inr _, .inr _ => ⟨inferInstance,2,le_rfl⟩
  | .inl _, .inr _ | .inr _, .inl _ => ⟨inferInstance,1,by decide⟩

private def terms (n m : ℕ) := (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

private def search (id : ℕ) (ts : List (Terminal n m)) :
    Checked (ts.findSome? fun t => if h : (G.terminal t).val = id then some
      (⟨t,h⟩ : {u : Terminal n m // (G.terminal u).val=id}) else none) (2*ts.length) :=
  match ts with
  | [] => ⟨⟨none,0,by simp⟩,rfl⟩
  | t::rest =>
    if h : (G.terminal t).val=id then
      ⟨⟨some ⟨t,h⟩,2,by simp⟩,by simp [List.findSome?,h]⟩
    else
      let r := search id rest
      ⟨⟨r.val.value,2+r.val.ops,by have := r.val.ops_le; simp; omega⟩,
        by simpa [List.findSome?,h] using r.property⟩

private def root (ts : List (Terminal n m)) (eq : ts=terms n m) (id : ℕ) :
    Checked (terminalAt G id) (2*(n+m)) := by
  let r := search G id ts
  have len : ts.length = n+m := by simp [eq,terms]
  exact ⟨⟨r.val.value,r.val.ops,len ▸ r.val.ops_le⟩,eq ▸ r.property⟩

private def follow (u : Fin G.nV) (e : Fin G.nE) : Checked (nextVertex G u e) 3 :=
  let ends := G.edge e
  if a : ends.1=u then ⟨⟨some ⟨ends.2,.inl (by rw [←a])⟩,2,by decide⟩,by simp [nextVertex,ends] at a ⊢; simp [a]⟩
  else if b : ends.2=u then
    ⟨⟨some ⟨ends.1,.inr (by rw [←b])⟩,3,le_rfl⟩,by simp only [ends] at a b; simp [nextVertex,a,b,ends]⟩
  else ⟨⟨none,3,le_rfl⟩,by simp only [ends] at a b; simp [nextVertex,a,b,ends]⟩

open private Trace.mk from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

private def walk (u : Fin G.nV) : (ids : List ℕ) → Checked (trace G u ids) (4*ids.length)
  | [] => ⟨⟨some (Trace.mk u [] rfl rfl), 0, le_rfl⟩, rfl⟩
  | i::ids =>
    if hi : i < G.nE then
      let e : Fin G.nE := ⟨i, hi⟩
      let step := follow G u e
      match h : step.val.value with
      | none => ⟨⟨none, 1+step.val.ops, by have := step.val.ops_le; simp; omega⟩, by
          have no := step.property.symm.trans h
          simp [trace, hi, e, no]⟩
      | some v =>
        let rest := walk v.val ids
        match ht : rest.val.value with
        | none => ⟨⟨none, 1+step.val.ops+rest.val.ops, by
            have := step.val.ops_le; have := rest.val.ops_le; simp; omega⟩, by
            have yes := step.property.symm.trans h
            have no := rest.property.symm.trans ht
            simp [trace, hi, e, yes, no]⟩
        | some tail =>
          let p : Trace G u (i::ids) :=
            Trace.mk (Trace.finish tail) ((e,v.val)::Trace.steps tail)
              ⟨v.property,Trace.walks tail⟩ (by simp only [List.map_cons, Trace.numbers, e])
          ⟨⟨some p, 1+step.val.ops+rest.val.ops, by
            have := step.val.ops_le; have := rest.val.ops_le; simp; omega⟩, by
            have yes := step.property.symm.trans h
            have doneTail := rest.property.symm.trans ht
            simp [trace, hi, e, yes, doneTail, p]⟩
    else ⟨⟨none, 1, by simp; omega⟩, by simp [trace, hi]⟩


private def member {α : Type} [DecidableEq α] (a : α) :
    (xs : List α) → BoundedWork (Decidable (a∈xs)) xs.length
  | [] => ⟨isFalse (by simp),0,le_rfl⟩
  | b::bs =>
    if eq : a=b then ⟨isTrue (by simp [eq]),1,by simp⟩
    else let r := member a bs
         ⟨match r.value with
          | isTrue h => isTrue (.tail _ h)
          | isFalse h => isFalse (by simpa [eq] using h),
          1+r.ops,by have := r.ops_le; simp; omega⟩

private def simple {α : Type} [DecidableEq α] :
    (xs : List α) → BoundedWork (Decidable xs.Nodup) (xs.length^2)
  | [] => ⟨isTrue .nil,0,by simp⟩
  | a::xs =>
    let seen := member a xs
    match seen.value with
    | isTrue h => ⟨isFalse (fun nd => (List.nodup_cons.mp nd).1 h),seen.ops+1,
                    by have := seen.ops_le; simp; nlinarith⟩
    | isFalse h =>
      let r := simple xs
      ⟨match r.value with
       | isTrue nd => isTrue (List.nodup_cons.mpr ⟨h,nd⟩)
       | isFalse no => isFalse (fun nd => no (List.nodup_cons.mp nd).2),
       seen.ops+1+r.ops,by have := seen.ops_le; have := r.ops_le; simp; nlinarith⟩

private def ordinary (ts : List (Terminal n m)) (eq : ts=terms n m) (v : Fin G.nV) :
    BoundedWork (Decidable (∀ t, v ≠ G.terminal t)) (2*(n+m)) :=
  let r := root G ts eq v.val
  match found : r.val.value with
  | some t => ⟨isFalse (fun h => h t.val (Fin.ext t.property.symm)),r.val.ops,r.val.ops_le⟩
  | none => ⟨isTrue (by
               intro t same
               have missing := r.property.symm.trans found
               rw [same,terminalAt_root] at missing
               contradiction),r.val.ops,r.val.ops_le⟩

private def allOrdinary {α : Type} {P : α → Prop}
    (check : (a : α) → BoundedWork (Decidable (P a)) (2*(n+m))) :
    (xs : List α) → BoundedWork (Decidable (∀ x∈xs, P x)) ((2*(n+m)+1)*xs.length)
  | [] => ⟨isTrue (by simp),0,by simp⟩
  | a::xs =>
    let r := check a
    match r.value with
    | isFalse no => ⟨isFalse (fun all => no (all _ List.mem_cons_self)),r.ops+1,by have := r.ops_le; simp [Nat.mul_succ]; omega⟩
    | isTrue ok =>
      let tail := allOrdinary check xs
      ⟨match tail.value with
       | isFalse no => isFalse (fun all => no (fun x hx => all x (.tail _ hx)))
       | isTrue yes => isTrue (by simpa using And.intro ok yes),
       r.ops+1+tail.ops,by have := r.ops_le; have := tail.ops_le; simp [Nat.mul_succ]; omega⟩

private def checksBound (n m steps : ℕ) := 3+(steps+1)^2+(2*(n+m)+1)*steps+2*steps

private def finish (ts : List (Terminal n m)) (eq : ts=terms n m) (row : Record)
    (s : {u : Terminal n m // (G.terminal u).val=row.src})
    (t : {u : Terminal n m // (G.terminal u).val=row.dst}) (diff : s.val≠t.val)
    (p : Trace G (G.terminal s.val) row.edges) :
    Checked (do
      if dest : (Trace.finish p) = G.terminal t.val then
        if nd : (G.terminal s.val :: (Trace.steps p).map Prod.snd).Nodup then
          if inside : ∀ v∈((Trace.steps p).map Prod.snd).dropLast, ∀ z, v≠G.terminal z then
            let path : Route G := ⟨s.val,t.val,diff,(Trace.steps p),dest ▸ (Trace.walks p),nd,inside⟩
            return ⟨(path,row.units),Record.ext s.property t.property rfl (Trace.numbers p)⟩
          else none
        else none
      else none : Option {o : Route G × ℕ // render o=row}) (checksBound n m row.edges.length) := by
  if dest : Trace.finish p = G.terminal t.val then
    let vs := (Trace.steps p).map Prod.snd
    have size : vs.length = row.edges.length := by
      simpa [vs] using congrArg List.length (Trace.numbers p)
    let check := simple (G.terminal s.val :: vs)
    have simpleBound : check.ops ≤ (row.edges.length+1)^2 := by
      simpa only [List.length_cons,size] using check.ops_le
    match check.value with
    | isFalse repeated =>
      exact ⟨⟨none,3+vs.length+check.ops,by
        unfold checksBound
        omega⟩,by dsimp only [vs] at repeated; simp only [dif_pos dest,dif_neg repeated]⟩
    | isTrue nd =>
      let test := allOrdinary (n:=n) (m:=m) (ordinary G ts eq) vs.dropLast
      have interiorBound : test.ops ≤ (2*(n+m)+1)*row.edges.length := by
        apply test.ops_le.trans (Nat.mul_le_mul_left _ _)
        simp [← size]
      have budget : 3+2*vs.length+check.ops+test.ops ≤ checksBound n m row.edges.length := by
        unfold checksBound
        omega
      match test.value with
      | isFalse transit =>
        exact ⟨⟨none,3+2*vs.length+check.ops+test.ops,budget⟩,
          by dsimp only [vs] at nd transit; simp only [dif_pos dest,dif_pos nd,dif_neg transit]⟩
      | isTrue inside =>
        let path : Route G := ⟨s.val,t.val,diff,Trace.steps p,dest ▸ Trace.walks p,nd,inside⟩
        let out : {o : Route G × ℕ // render o=row} :=
          ⟨(path,row.units),Record.ext s.property t.property rfl (Trace.numbers p)⟩
        exact ⟨⟨some out,3+2*vs.length+check.ops+test.ops,budget⟩,
          by dsimp only [vs] at nd inside; simp only [dif_pos dest,dif_pos nd,dif_pos inside]; rfl⟩
  else
    exact ⟨⟨none,2,by unfold checksBound; omega⟩,by simp only [dif_neg dest]⟩

def rowBound (n m steps : ℕ) := 1+(2*(n+m)+(2*(n+m)+(2+(1+(4*steps+checksBound n m steps)))))

set_option maxHeartbeats 1200000 in
private def row (ts : List (Terminal n m)) (eq : ts=terms n m) (r : Record) :
    Checked (RawPaths.read G r) (rowBound n m r.edges.length) := by
  if zero : r.units=0 then
    exact ⟨⟨none,1,by unfold rowBound; omega⟩,by simp [RawPaths.read,zero]⟩
  else
    let start := root G ts eq r.src
    have bs := start.val.ops_le
    match ha : start.val.value with
    | none =>
      have src := start.property.symm.trans ha
      exact ⟨⟨none,1+start.val.ops,by unfold rowBound; omega⟩,by simp [RawPaths.read,zero,src]⟩
    | some s =>
      have src := start.property.symm.trans ha
      let last := root G ts eq r.dst
      have bl := last.val.ops_le
      match hb : last.val.value with
      | none =>
        have dst := last.property.symm.trans hb
        exact ⟨⟨none,1+start.val.ops+last.val.ops,by unfold rowBound; omega⟩,
          by simp [RawPaths.read,zero,src,dst]⟩
      | some t =>
        have dst := last.property.symm.trans hb
        let different := distinctLabels s.val t.val
        have bd := different.ops_le
        let charge := 1+start.val.ops+last.val.ops+different.ops
        match different.value with
        | isFalse same =>
          exact ⟨⟨none,charge,by dsimp only [charge]; unfold rowBound; omega⟩,
            by simp only [RawPaths.read,if_neg zero,src,dst,bind,Option.some_bind,dif_neg same]⟩
        | isTrue diff =>
          let route := walk G (G.terminal s.val) r.edges
          have br := route.val.ops_le
          match hc : route.val.value with
          | none =>
            have broken := route.property.symm.trans hc
            exact ⟨⟨none,charge+1+route.val.ops,by dsimp only [charge]; unfold rowBound; omega⟩,
              by simp only [RawPaths.read,if_neg zero,src,dst,bind,Option.some_bind,dif_pos diff,broken,Option.none_bind]⟩
          | some p =>
            have found := route.property.symm.trans hc
            let result := finish G ts eq r s t diff p
            have bf := result.val.ops_le
            exact ⟨⟨result.val.value,charge+1+route.val.ops+result.val.ops,
              by dsimp only [charge]; unfold rowBound; omega⟩,
              by simpa only [RawPaths.read,if_neg zero,src,Option.some_bind,
                dst,dif_pos diff,found,bind] using result.property⟩

/-- One row, including the construction of the terminal identifier list. -/
def readWithWork (r : Record) : Work (Option {o : Route G × ℕ // render o=r}) :=
  let x := row G (terms n m) rfl r
  ⟨x.val.value,n+m+x.val.ops⟩

theorem read_spec (r : Record) :
    (readWithWork G r).value = RawPaths.read G r ∧ (readWithWork G r).ops ≤ n+m+rowBound n m r.edges.length :=
  ⟨(row G _ rfl r).property,Nat.add_le_add_left (row G _ rfl r).val.ops_le _⟩

private def rows (ts : List (Terminal n m)) (eq : ts=terms n m) :
    (rs : List Record) → Checked (parse G rs) ((rs.map fun r => rowBound n m r.edges.length).sum)
  | [] => ⟨⟨some [],0,by simp⟩,rfl⟩
  | r::rs => by
    let head := row G ts eq r
    have bh := head.val.ops_le
    match hh : head.val.value with
    | none =>
      have rejected := head.property.symm.trans hh
      exact ⟨⟨none,head.val.ops,by simp; omega⟩,by simp [parse,rejected]⟩
    | some a =>
      have accepted := head.property.symm.trans hh
      let tail := rows ts eq rs
      have bt := tail.val.ops_le
      let ops := head.val.ops+tail.val.ops
      have bill : ops ≤ ((r::rs).map fun r => rowBound n m r.edges.length).sum := by
        simpa only [List.map_cons,List.sum_cons,ops] using Nat.add_le_add bh bt
      match ht : tail.val.value with
      | none =>
        have rejected := tail.property.symm.trans ht
        exact ⟨⟨none,ops,bill⟩,by simp [parse,accepted,rejected]⟩
      | some ps =>
        have decoded := tail.property.symm.trans ht
        exact ⟨⟨some (a.val::ps),ops,bill⟩,by simp [parse,accepted,decoded]⟩

/-- The terminal identifier list is constructed once for the entire input.
A failed row stops the scan before the remaining records. -/
def parseWithWork (rs : List Record) : Work (Option (Counts G)) :=
  let x := rows G (terms n m) rfl rs
  ⟨x.val.value,n+m+x.val.ops⟩

theorem parse_spec (rs : List Record) :
    (parseWithWork G rs).value = parse G rs ∧
      (parseWithWork G rs).ops ≤ n+m+(rs.map fun r => rowBound n m r.edges.length).sum :=
  ⟨(rows G _ rfl rs).property,Nat.add_le_add_left (rows G _ rfl rs).val.ops_le _⟩

private theorem terminals_bound : n+m ≤ G.nV := by
  simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective

private theorem route_bound (p : Route G) : p.steps.length ≤ G.nV := by
  have h := p.simple.length_le_card
  simp only [List.length_cons,List.length_map,Fintype.card_fin] at h
  omega

private theorem cost_at_vertices {l : ℕ} (len : l ≤ G.nV) :
    rowBound n m l ≤ 18*(G.nV+1)^2 := by
  have terms := terminals_bound G
  have mul := Nat.mul_le_mul (by omega : 2*(n+m)+1 ≤ 2*G.nV+1) len
  have pow := Nat.pow_le_pow_left (Nat.add_le_add_right len 1) 2
  unfold rowBound checksBound
  nlinarith

/-- An accepted numerical row has at most |V| edge identifiers. The bound
includes construction of the terminal list for this standalone row call. -/
theorem read_accepted {r : Record} (accepted : (readWithWork G r).value.isSome) :
    (readWithWork G r).ops ≤ G.nV + 18*(G.nV+1)^2 := by
  obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp accepted
  have eq := p.property
  have len : r.edges.length ≤ G.nV := by rw [←eq]; simpa [render] using route_bound G p.val.1
  exact (read_spec G r).2.trans (Nat.add_le_add (terminals_bound G) (cost_at_vertices G len))

private theorem sum_le {α : Type} (w : α → ℕ) (B : ℕ) (xs : List α) (bound : ∀ a∈xs, w a≤B) :
    (xs.map w).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change w a+(xs.map w).sum ≤ (xs.length+1)*B
    rw [Nat.add_mul,one_mul,Nat.add_comm (xs.length*B) B]
    exact Nat.add_le_add (bound a List.mem_cons_self) (ih (fun u h => bound u (.tail _ h)))

/-- Shared setup costs at most |V|. All accepted records, including repeated
routes, are charged separately by their own decoded physical lengths. -/
theorem parse_accepted {rs : List Record} {ps : Counts G} (accepted : parse G rs = some ps) :
    (parseWithWork G rs).ops ≤ G.nV + rs.length*(18*(G.nV+1)^2) := by
  apply (parse_spec G rs).2.trans (Nat.add_le_add (terminals_bound G) ?_)
  have each (r) (mem : r∈rs) : rowBound n m r.edges.length ≤ 18*(G.nV+1)^2 := by
    rw [←parse_render rs accepted] at mem
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
    exact cost_at_vertices G (by simpa [render] using route_bound G z.1)
  exact sum_le _ _ rs each

/-- K|E| accepted rows cost O((K+1)N³) at N=2+|V|+|E|.
The grid denominator and multiplicities are never expanded into separate rows. -/
theorem parse_on_grid {K : ℕ} {rs : List Record} {ps : Counts G} (accepted : parse G rs = some ps)
    (count : rs.length ≤ K*G.nE) :
    let N := 2+G.nV+G.nE
    (parseWithWork G rs).ops ≤ (18*K+1)*N^3 := by
  let N := 2+G.nV+G.nE
  have positive : 1≤N := by dsimp [N]; omega
  have v : G.nV+1≤N := by dsimp [N]; omega
  have e : G.nE≤N := by dsimp [N]; omega
  have N3 : N≤N^3 := by simpa using Nat.pow_le_pow_right positive (by decide : 1≤3)
  apply (parse_accepted G accepted).trans
  calc
    _ ≤ N^3+(K*N)*(18*N^2) := Nat.add_le_add ((by omega : G.nV≤N).trans N3)
      (Nat.mul_le_mul (count.trans (Nat.mul_le_mul_left _ e)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 2)))
    _ = _ := by ring

end Multiflow.DoubleClique.RawParseWork
