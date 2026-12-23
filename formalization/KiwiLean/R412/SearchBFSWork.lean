import KiwiLean.R412.RecoveredClueTags

/-! # A stored-list BFS with an explicit work counter
The reached list at each layer is materialized before it is scanned. There is
no recursively recomputed reachability predicate. This is an upper charge in
adjacency-table probes, equality tests and finite-list/Finset cell visits;
it is unconditional even on asymmetric or disconnected Boolean tables.
With a complete input listing, its output is exactly the zero-on-unreachable
graph distance convention used by the search. -/
set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.BFSWork
open Stretch.Cone.Run Recovery
variable {X : Type*} [DecidableEq X]

def seen (x : X) (S : List X) : Bool × ℕ :=
  let v := seek (fun y => decide (x=y)) S
  (v.1.isSome,v.2)

theorem seen_ok (x : X) (S : List X) : (seen x S).1 = true ↔ x ∈ S := by
  simp only [seen,seek_value]
  rw [List.isSome_find?,List.any_eq_true]
  constructor
  · rintro ⟨y,hy,h⟩
    exact of_decide_eq_true h ▸ hy
  intro h
  exact ⟨x,h,decide_eq_true rfl⟩

theorem seen_cost (x : X) (S : List X) : (seen x S).2 ≤ S.length :=
  seek_bound ..

def step (g : Adj X) (S : List X) (x : X) : Bool × ℕ :=
  let p := seen x S
  if p.1 then (true,p.2+1) else
  let q := seek (g x) S
  (q.1.isSome,p.2+q.2+1)

theorem step_ok (g : Adj X) (S : List X) (x : X) :
    (step g S x).1 = true ↔ x ∈ S ∨ ∃ y ∈ S, g x y = true := by
  cases h : (seen x S).1
  · have hn : x ∉ S := fun k => by simpa [h] using (seen_ok x S).mpr k
    simp [step,h,hn,seek_value,List.isSome_find?]
  have hx := (seen_ok x S).mp h
  simp [step,h,hx]

theorem step_cost (g : Adj X) (S : List X) (x : X) : (step g S x).2 ≤ 2*S.length+1 := by
  have ha := seen_cost x S
  have hb := seek_bound (g x) S
  cases h : (seen x S).1 <;> simp only [step,h,ite_false,ite_true,Bool.false_eq_true] <;> omega

/-- Individually charged filter; an insertion/branch is charged once. -/
def grow (g : Adj X) (S : List X) : List X → List X × ℕ
  | [] => ([],0)
  | x::xs =>
    let p := step g S x
    let tail := grow g S xs
    (if p.1 then x::tail.1 else tail.1,p.2+1+tail.2)

theorem grow_spec (g : Adj X) (S xs : List X) (z : X) :
    z ∈ (grow g S xs).1 ↔ z ∈ xs ∧ (step g S z).1 = true := by
  induction xs with
  | nil => simp [grow]
  | cons x xs ih =>
    cases h : (step g S x).1 <;> by_cases he : z=x <;>
      simp_all [grow]

theorem grow_size (g : Adj X) (S xs : List X) : (grow g S xs).1.length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases h : (step g S x).1 <;> simp only [grow,h,ite_true,ite_false,Bool.false_eq_true,List.length_cons] <;> omega

theorem grow_cost (g : Adj X) (S xs : List X) :
    (grow g S xs).2 ≤ xs.length*(2*S.length+2) := by
  induction xs with
  | nil => simp [grow]
  | cons x xs ih =>
    have hp := step_cost g S x
    change (step g S x).2 + 1 + (grow g S xs).2 ≤ (xs.length+1)*(2*S.length+2)
    rw [Nat.add_mul,one_mul]
    omega

def layer (g : Adj X) (xs : List X) (o : X) : ℕ → List X × ℕ
  | 0 => ([o],1)
  | j+1 =>
    let a := layer g xs o j
    let b := grow g a.1 xs
    (b.1,a.2+b.2+1)

theorem layer_size (g : Adj X) (xs : List X) (o : X) (j : ℕ) :
    (layer g xs o j).1.length ≤ xs.length+1 := by
  cases j with
  | zero => simp [layer]
  | succ k => exact (grow_size g _ xs).trans (Nat.le_succ _)

def layerUnit (n : ℕ) := n*(2*(n+1)+2)+1
theorem layer_cost (g : Adj X) (xs : List X) (o : X) (j : ℕ) :
    (layer g xs o j).2 ≤ 1+j*layerUnit xs.length := by
  induction j with
  | zero => simp [layer]
  | succ k ih =>
    have h := layer_size g xs o k
    have hg := grow_cost g (layer g xs o k).1 xs
    have hc : (grow g (layer g xs o k).1 xs).2 ≤ xs.length*(2*(xs.length+1)+2) :=
      hg.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _))
    change (layer g xs o k).2 + (grow g (layer g xs o k).1 xs).2 + 1 ≤ _
    rw [Nat.succ_mul]
    unfold layerUnit at *
    omega

variable [Fintype X]

theorem layer_ok (g : Adj X) (xs : List X) (hl : ∀ x, x ∈ xs) (o z : X) (j : ℕ) :
    z ∈ (layer g xs o j).1 ↔ z ∈ ball g o j := by
  induction j generalizing z with
  | zero => simp [layer,ball]
  | succ k ih =>
    change z ∈ (grow g (layer g xs o k).1 xs).1 ↔ _
    simp only [grow_spec,hl,true_and,step_ok,ball,mem_filter,mem_univ]
    simp only [ih]

/-- Every passed level is inserted into a stored set, so first-hit extraction
also handles disconnected, non-simple raw guesses without a sentinel collision. -/
def hits (g : Adj X) (xs : List X) (o z : X) : List ℕ → Finset ℕ × ℕ
  | [] => (∅,0)
  | j::js =>
    let a := layer g xs o j
    let m := seen z a.1
    let tail := hits g xs o z js
    (if m.1 then insert j tail.1 else tail.1,
      a.2+m.2+tail.1.card+2+tail.2)

omit [Fintype X] in
theorem hits_sub (g : Adj X) (xs : List X) (o z : X) (js : List ℕ) :
    (hits g xs o z js).1 ⊆ js.toFinset := by
  induction js with
  | nil => exact fun _ => id
  | cons j js ih =>
    cases h : (seen z (layer g xs o j).1).1 <;> simp only [hits,h,Bool.false_eq_true,ite_false,ite_true,List.toFinset_cons]
    · exact ih.trans (subset_insert _ _)
    exact insert_subset_insert _ ih

theorem hits_ok (g : Adj X) (xs : List X) (hl : ∀ x, x ∈ xs) (o z : X) (js : List ℕ) :
    (hits g xs o z js).1 = js.toFinset.filter (fun j => z ∈ ball g o j) := by
  induction js with
  | nil => simp [hits]
  | cons j js ih =>
    let a := layer g xs o j
    have hj : (seen z a.1).1 = true ↔ z ∈ ball g o j := (seen_ok ..).trans (layer_ok g xs hl o z j)
    rw [List.toFinset_cons,Finset.filter_insert]
    by_cases h : (seen z a.1).1 = true
    · simp [hits,h,a,hj.mp h,ih]
    have hn : z ∉ ball g o j := fun hb => h (hj.mpr hb)
    simp [hits,h,a,hn,ih]

def hitUnit (n m : ℕ) := (1+m*layerUnit n)+(n+1)+(m+1)+2

omit [Fintype X] in
theorem hits_cost (g : Adj X) (xs : List X) (o z : X) {js : List ℕ} (m : ℕ)
    (hj : ∀ j ∈ js, j ≤ m) (hlen : js.length ≤ m+1) :
    (hits g xs o z js).2 ≤ js.length * hitUnit xs.length m := by
  induction js with
  | nil => simp [hits]
  | cons j js ih =>
    have ha := (layer_cost g xs o j).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hj j (by simp))) _)
    have hm := (seen_cost z (layer g xs o j).1).trans (layer_size g xs o j)
    have hn := (card_le_card (hits_sub g xs o z js)).trans (List.toFinset_card_le js)
    have ht := ih (fun i hi => hj i (by simp [hi])) (by simpa using Nat.le_of_succ_le hlen)
    change (layer g xs o j).2+(seen z (layer g xs o j).1).2+(hits g xs o z js).1.card+2+(hits g xs o z js).2 ≤ _
    rw [List.length_cons,Nat.succ_mul]
    simp only [List.length_cons] at hlen
    unfold hitUnit at *
    omega

def distance (g : Adj X) (xs : List X) (o z : X) : ℕ × ℕ :=
  let h := hits g xs o z (List.range (Fintype.card X+1))
  (least h.1,h.2+h.1.card+1)

theorem distance_value (g : Adj X) (xs : List X) (hl : ∀ x, x ∈ xs) (o z : X) :
    (distance g xs o z).1 = rank g o z := by
  simp only [distance,hits_ok g xs hl,List.toFinset_range,rank]

theorem distance_work (g : Adj X) (xs : List X) (o z : X) :
    (distance g xs o z).2 ≤ (Fintype.card X+1)*hitUnit xs.length (Fintype.card X) +
      (Fintype.card X+1)+1 := by
  let m := Fintype.card X
  have ht := hits_cost g xs o z (js := List.range (m+1)) m
    (fun j hj => Nat.le_of_lt_succ (List.mem_range.mp hj)) (by simp)
  have hc := (card_le_card (hits_sub g xs o z (List.range (m+1)))).trans
    (List.toFinset_card_le _)
  simp only [List.length_range] at ht hc
  exact Nat.add_le_add_right (Nat.add_le_add ht hc) 1

#print axioms distance_value
#print axioms distance_work
end KiwiLean.R412.Routing.Diagram.Search.BFSWork
