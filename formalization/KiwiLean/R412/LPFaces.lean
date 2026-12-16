import KiwiLean.R412.LPDecision

/-!
# R412: the face invariant in lexicographic LP recovery

Append the exact minimum as an upper inequality. Every direction
annihilating the original tight rows also annihilates this new row:
otherwise a sufficiently short positive or negative step improves
the objective. Hence every basic point of every subsequent face
still has the original denominator bound.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.ExactLP
open KiwiLean.R412.Adaptive.System

variable {ι : Type*} {m s : ℕ} (P : System ι m)

abbrev Locks (m : ℕ) := List (Point m × ℚ)

def locked (r : Locks m) : System (ι ⊕ Fin r.length) m where
  row
    | .inl i => P.row i
    | .inr j => (r.get j).1
  rhs
    | .inl i => P.rhs i
    | .inr j => (r.get j).2

def indices (o : List ι) (r : Locks m) : List (ι ⊕ Fin r.length) :=
  o.map Sum.inl ++ (List.finRange r.length).map Sum.inr

lemma indices_cover {o : List ι} (ho : ∀ i, i ∈ o) (r : Locks m) : ∀ j, j ∈ indices o r := by
  rintro (i|i) <;> simp [indices,ho]

lemma locked_iff (r : Locks m) (x : Point m) :
    (locked P r).feasible x ↔ P.feasible x ∧ ∀ z ∈ r, dot z.1 x ≤ z.2 := by
  constructor
  · intro h
    refine ⟨fun i => h (.inl i),?_⟩
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
    exact h (.inr j)
  rintro ⟨h,h'⟩ (i|j)
  · exact h i
  exact h' _ (List.get_mem ..)

lemma locked_cons (r : Locks m) (c : Point m) (v : ℚ) (x : Point m) :
    (locked P ((c,v) :: r)).feasible x ↔ (locked P r).feasible x ∧ dot c x ≤ v := by
  simp only [locked_iff,List.forall_mem_cons]
  tauto

variable {P} {r : Locks m} {x c : Point m} {v : ℚ}

lemma locked_box (hb : P.box) (r : Locks m) : (locked P r).box :=
  fun x hx => hb x ((locked_iff _ _ _).mp hx).1

def FitBits (r : Locks m) (s : ℕ) :=
  ∀ z ∈ r, Short s z.2 ∧ ∀ j, Short s (z.1 j)

lemma locked_bits (hb : P.bits s) (hr : FitBits r s) : (locked P r).bits s := by
  rintro (i|i)
  · exact hb i
  exact hr _ (List.get_mem ..)

variable [Fintype ι]

structure Face (P : System ι m) (r : Locks m) : Prop where
  nonempty : ∃ x, (locked P r).feasible x
  flat : ∀ x, (locked P r).feasible x → ∀ d : Point m,
    (∀ i ∈ P.active x, dot (P.row i) d = 0) → ∀ z ∈ r, dot z.1 d = 0

lemma start_face (hx : P.feasible x) : Face P [] :=
  ⟨⟨x,(locked_iff ..).mpr ⟨hx,by simp⟩⟩,by simp⟩

lemma Face.basic (H : Face P r) (hx : (locked P r).feasible x)
    (ht : (locked P r).basic x) : P.basic x := by
  intro d hd
  apply ht
  rintro (i|j) hi
  · exact hd i (active_eq.mpr ((active_eq (P := locked P r) (i := .inl i)).mp hi))
  exact H.flat _ hx _ hd _ (List.get_mem ..)

def Least (P : System ι m) (r : Locks m) (c : Point m) (v : ℚ) :=
  (∃ x, (locked P r).feasible x ∧ dot c x = v) ∧
  ∀ x, (locked P r).feasible x → v ≤ dot c x

lemma Face.cons (H : Face P r) (hb : P.box) (hv : Least P r c v) :
    Face P ((c,v)::r) := by
  obtain ⟨u,hu,he⟩ := hv.1
  refine ⟨⟨u,(locked_cons ..).mpr ⟨hu,he.le⟩⟩,?_⟩
  intro y hy d hd
  obtain ⟨h,h'⟩ := (locked_cons ..).mp hy
  rw [List.forall_mem_cons]
  refine ⟨?_,H.flat _ h _ hd⟩
  have hh (e : Point m) (ht : ∀ i ∈ P.active y, dot (P.row i) e = 0) :
      0 ≤ dot c e := by
    by_contra! hneg
    have hn : e ≠ 0 := by
      rintro rfl
      simp [dot] at hneg
    obtain ⟨t,hp,hz,_⟩ := hb.advance ((locked_iff ..).mp h).1 hn ht
    have hf : (locked P r).feasible (along y e t) := by
      apply (locked_iff ..).mpr
      refine ⟨hz,fun z hz' => ?_⟩
      rw [dot_along,H.flat _ h _ ht z hz',mul_zero,add_zero]
      exact ((locked_iff ..).mp h).2 z hz'
    have hm := hv.2 _ hf
    rw [dot_along] at hm
    linarith [mul_neg_of_pos_of_neg hp hneg]
  exact le_antisymm (by
    have hm := hh (-d) (fun i hi => by rw [System.dot_neg,hd i hi,neg_zero])
    rw [System.dot_neg] at hm
    exact neg_nonneg.mp hm) (hh d hd)

#print axioms Face.basic
#print axioms Face.cons
end KiwiLean.R412.Adaptive.ExactLP
