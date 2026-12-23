import KiwiLean.R412.SearchBFSTableWork
import KiwiLean.R412.ForestLabels

/-! # Exact forest tickets from materialized integer distance tables

For the rooted tree, y is an induced-ball ancestor of x iff y lies on
the x-to-root geodesic and every vertex on the x-to-y subpath lies
inside the *source* ball. The two distances in this statement must not
be confused. This finite test does not enumerate simple paths or use a
geometric ancestor oracle. Malformed input tables still terminate.
-/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestRead
open Stretch.Cone.Run
variable {X : Type*}

abbrev Store (X : Type*) := List ((X × X) × ℕ)

def fetch [DecidableEq X] (q : X × X) : Store X → ℕ × ℕ
  | [] => (0,0)
  | (key,v)::tail =>
    if q=key then (v,1) else
      let k := fetch q tail
      (k.1,k.2+1)

theorem fetch_cost [DecidableEq X] (q : X × X) (s : Store X) :
    (fetch q s).2 ≤ s.length := by
  induction s with
  | nil => exact le_rfl
  | cons u us ih =>
    rcases u with ⟨key,v⟩
    by_cases h : q=key <;> simp [fetch,h,ih]

theorem fetch_list [DecidableEq X] (q : X × X) (d : X × X → ℕ) {js : List (X×X)}
    (h : q ∈ js) : (fetch q (js.map fun i => (i,d i))).1 = d q := by
  induction js with
  | nil => simp at h
  | cons k ks ih =>
    by_cases e : q=k
    · simp [fetch,e]
    exact (by simpa only [List.map_cons,fetch,ite_eq_right e] using ih ((List.mem_cons.mp h).resolve_left e))

/-- Keys in the BFS store are (destination,source). -/
def read [DecidableEq X] (s : Store X) (x y : X) := (fetch (y,x) s).1

theorem read_all [DecidableEq X] [Fintype X] {G : SimpleGraph X} {g : Adj X}
    (hg : Represents g G) (xs : List X) (hx : ∀ x, x ∈ xs) :
    read (BFSWork.allPairs g xs).1 = G.dist := by
  funext x y
  rw [read,BFSWork.allPairs,BFSWork.table_value g xs hx,fetch_list _ _
    (List.mem_product.mpr ⟨hx y,hx x⟩)]
  exact hg.dist_eq x y

def between (d : X → X → ℕ) (u w v : X) := d u w+d w v=d u v

private theorem path_short {T : SimpleGraph X} (hT : T.IsTree) {u v : X}
    {p : T.Walk u v} (hp : p.IsPath) : p.length=T.dist u v := by
  obtain ⟨q,hq,hl⟩ := hT.connected.exists_path_of_dist u v
  rwa [(hT.existsUnique_path u v).unique hp hq]

theorem tree_interval {T : SimpleGraph X} (hT : T.IsTree) {u v w : X}
    {p : T.Walk u v} (hp : p.IsPath) : between T.dist u w v ↔ w ∈ p.support := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := hT.connected.exists_walk_length_eq_dist u w
    obtain ⟨r,hr⟩ := hT.connected.exists_walk_length_eq_dist w v
    have hh : (q.append r).length = T.dist u v := by simpa only [Walk.length_append,hq,hr] using (show T.dist u w + T.dist w v = _ from h)
    exact p.mem_support_iff_exists_append.mpr
      ⟨q,r,(hT.existsUnique_path _ _).unique hp ((q.append r).isPath_of_length_eq_dist hh)⟩
  intro h
  obtain ⟨q,r,hq,hr,he⟩ := hp.mem_support_iff_exists_append.mp h
  change _+_ = _
  rw [←path_short hT hq,←path_short hT hr,←path_short hT hp,he,Walk.length_append]

theorem ancestor_iff {G T : SimpleGraph X} (hT : T.IsTree) (a x w : X) (R : ℕ) :
    ancestor G T a R x w ↔
      between T.dist x w a ∧ ∀ z, between T.dist x z w → G.dist a z ≤ R := by
  constructor
  · rintro ⟨q,r,hp,hq⟩
    exact ⟨(tree_interval hT hp).mpr ((q.append r).mem_support_iff_exists_append.mpr ⟨q,r,rfl⟩),
      fun z hz => hq z ((tree_interval hT hp.of_append_left).mp hz)⟩
  rintro ⟨hw,hcut⟩
  obtain ⟨p,hp,_⟩ := hT.existsUnique_path x a
  obtain ⟨q,r,hq,_,he⟩ := hp.mem_support_iff_exists_append.mp ((tree_interval hT hp).mp hw)
  exact ⟨q,r,he ▸ hp,fun z hz => hcut z ((tree_interval hT hq).mpr hz)⟩

/-- Cost counts integer-table lookups, with three tree distances in each
interval test and one source distance for the ball inequality. -/
def within (d dt : X → X → ℕ) (a x w : X) (R : ℕ) : List X → Bool × ℕ
  | [] => (true,0)
  | z::zs =>
    if dt x z+dt z w=dt x w ∧ R<d a z then (false,4)
    else let v := within d dt a x w R zs; (v.1,4+v.2)

theorem within_ok (d dt : X → X → ℕ) (a x w : X) (R : ℕ) (xs : List X) :
    (within d dt a x w R xs).1 = true ↔ ∀ z ∈ xs, between dt x z w → d a z ≤ R := by
  induction xs with
  | nil => simp [within]
  | cons z zs ih =>
    by_cases hh : dt x z+dt z w=dt x w ∧ R<d a z
    · simp [within,hh,between,not_le_of_gt hh.2]
    simpa [within,hh,ih,List.forall_mem_cons,between] using
      (show (∀ i ∈ zs, between dt x i w → d a i ≤ R) ↔
        (between dt x z w → d a z ≤ R) ∧ (∀ i ∈ zs, between dt x i w → d a i ≤ R)
        from ⟨fun h => ⟨fun hz => Nat.le_of_not_gt (fun hn => hh ⟨hz,hn⟩),h⟩,And.right⟩)

theorem within_cost (d dt : X → X → ℕ) (a x w : X) (R : ℕ) (xs : List X) :
    (within d dt a x w R xs).2 ≤ 4*xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons z zs ih =>
    rw [List.length_cons,Nat.mul_succ]
    unfold within
    split <;> simp only <;> omega

def ticket (d dt : X → X → ℕ) (xs : List X) (a x w : X) (R : ℕ) : Bool × ℕ :=
  if dt x w+dt w a=dt x a then
    let k := within d dt a x w R xs; (k.1,3+k.2)
  else (false,3)

theorem ticket_cost (d dt : X → X → ℕ) (xs : List X) (a x w : X) (R : ℕ) :
    (ticket d dt xs a x w R).2 ≤ 3+4*xs.length := by
  have hh := within_cost d dt a x w R xs
  unfold ticket
  split <;> simp only <;> omega

theorem ticket_iff {G T : SimpleGraph X} (hT : T.IsTree) (xs : List X) (hx : ∀ z, z ∈ xs)
    (a x w : X) (R : ℕ) :
    (ticket G.dist T.dist xs a x w R).1=true ↔ ancestor G T a R x w := by
  rw [ancestor_iff hT]
  by_cases hb : between T.dist x w a
  · simp only [ticket,show T.dist x w+T.dist w a=T.dist x a from hb,ite_true,
      within_ok,hx,forall_const,hb,true_and]
  have hn : ¬T.dist x w+T.dist w a=T.dist x a := hb
  simp [ticket,hn,hb]

def ticketSet [DecidableEq X] (s t : Store X) (xs : List X) (a w : X) (R : ℕ) :=
  (xs.filter fun x => (ticket (read s) (read t) xs a x w R).1).toFinset

/-- The actual two precomputed integer tables, with a finite filter, return
exactly the descendant label set used in each LP row. -/
theorem ticketSet_actual [Fintype X] [DecidableEq X] {G T : SimpleGraph X} {g t : Adj X}
    (hg : Represents g G) (ht : Represents t T) (hT : T.IsTree) (xs : List X)
    (hx : ∀ x, x ∈ xs) (a w : X) (R : ℕ) :
    ticketSet (BFSWork.allPairs g xs).1 (BFSWork.allPairs t xs).1 xs a w R =
      descendants G T a R w := by
  ext x
  simp only [ticketSet,read_all hg xs hx,read_all ht xs hx,List.mem_toFinset,List.mem_filter,
    hx,true_and,ticket_iff hT xs hx,mem_descendants]

#print axioms read_all
#print axioms ancestor_iff
#print axioms ticket_cost
#print axioms ticketSet_actual
end KiwiLean.R412.Routing.Diagram.Search.ForestRead
