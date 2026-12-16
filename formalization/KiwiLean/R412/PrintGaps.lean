import KiwiLean.R412.Subdivision

/-!
# R412: the output lists of the final subdivision

Only finite tables are used here. Every piece has a separate list
of vertices and positive lengths between consecutive entries. The
piece name is retained even for equal and parallel endpoint pairs.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Routing
open Markers

structure Frame (X F : Type*) where
  path : F → List X
  fee : F → X → X → ℕ

namespace Frame

variable {X E F A : Type*} (Z : Frame X F)

def lengths (g : F) := List.zipWith (Z.fee g) (Z.path g) (Z.path g).tail

def net : Net X := fun x y n => ∃ g, [x,y] <:+: Z.path g ∧ Z.fee g x y = n

private lemma zip_pairs {g : F} (l : List X) {n : ℕ} :
    n ∈ List.zipWith (Z.fee g) l l.tail ↔
      ∃ u v, [u,v] <:+: l ∧ Z.fee g u v = n := by
  induction l with
  | nil => simp
  | cons u r ih =>
    cases r with
    | nil =>
      simp only [List.tail_cons,List.zipWith_nil_right,List.not_mem_nil,false_iff,
        not_exists,not_and]
      intro a b hh
      have hh' := hh.length_le
      simp at hh'
    | cons v r =>
      change n ∈ Z.fee g u v :: List.zipWith (Z.fee g) (v::r) (v::r).tail ↔ _
      rw [List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨a,b,h,h'⟩)
        · exact ⟨u,v,⟨[],r,rfl⟩,rfl⟩
        obtain ⟨k,s,hk⟩ := h
        exact ⟨a,b,⟨u::k,s,congrArg (u :: ·) hk⟩,h'⟩
      rintro ⟨a,b,⟨k,s,h⟩,h'⟩
      cases k with
      | nil =>
        simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
        obtain ⟨rfl,rfl,_⟩ := h
        exact .inl h'.symm
      | cons x k =>
        rw [List.cons_append,List.cons_append,List.cons.injEq] at h
        exact .inr ⟨a,b,⟨k,s,h.2⟩,h'⟩

theorem lengths_pos (hp : Positive Z.net) (g : F) (n : ℕ) (hn : n ∈ Z.lengths g) : 0 < n := by
  obtain ⟨x,y,h,rfl⟩ := (Z.zip_pairs _).mp hn
  exact hp (x := x) (y := y) ⟨g,h,rfl⟩

variable [DecidableEq F]

def render (o : List E) (piece : E → F) (src dst : F → X ⊕ A)
    (internal : E → Bool) (d : X → X → ℕ) (n : ℕ)
    (order : E → List X) : Frame (X ⊕ A) F where
  path g :=
    match o.find? (fun e => piece e = g) with
    | some e => (order e).map Sum.inl ++ if internal e then [] else [dst g]
    | none => [src g,dst g]
  fee g u v :=
    if (o.find? (fun e => piece e = g)).isSome then
      match u,v with
      | .inl x,.inl y => d x y
      | _,_ => n
    else n

#print axioms lengths_pos
end Frame
end KiwiLean.R412.Routing
