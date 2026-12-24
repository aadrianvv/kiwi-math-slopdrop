import KiwiLean.R412.Subdivision
import KiwiLean.R412.CourseInteriors

/-!
# R412: the cut skeleton and its occupied pieces

Before ordering the courses, match each used base edge to an
oriented piece of the fixed subdivided host. Used endpoints are
exactly the junction ports. Terminal tips and unused vertices
are distinct new vertices. All other pieces are left untouched,
including the complementary segment of every removed short edge.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions}
  {P : ∀ e, N.Road e} {Z : E → Course X}
  {Y F A : Type*} {K : Diagram Y F}

structure Sockets (P : ∀ e, N.Road e) (K : Diagram Y F) (A : Type*) where
  vertex : Y ↪ X ⊕ A
  piece : E ↪ F
  first : ∀ e, vertex (K.src (piece e)) = .inl (R.ruler e).left
  last : ∀ e, (P e).internal = true → vertex (K.dst (piece e)) = .inl (R.ruler e).right
  tip : ∀ e, (P e).internal ≠ true → ∃ t, vertex (K.dst (piece e)) = .inr t
  ports : ∀ x, (∃ y, vertex y = .inl x) ↔ ∃ e, N.onPort e x
  unused : ∀ t, ∃ y, vertex y = .inr t

namespace Sockets

variable (S : Sockets P K A) (M : Interiors P Z)

def used (g : F) := ∃ e, S.piece e = g

def cut (g : F) : List (X ⊕ A) :=
  if h : S.used g then (M.inner h.choose).map Sum.inl else []

theorem at_piece (e : E) :
    S.cut M (S.piece e) = (M.inner e).map Sum.inl := by
  have hh : S.used (S.piece e) := ⟨e,rfl⟩
  rw [cut,dite_eq_left hh,S.piece.injective hh.choose_spec]

theorem cut_mem {z : X ⊕ A} {g : F} (h : z ∈ S.cut M g) :
    ∃ e x, S.piece e = g ∧ x ∈ M.inner e ∧ z = .inl x := by
  by_cases hh : S.used g
  · obtain ⟨e,rfl⟩ := hh
    rw [S.at_piece] at h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨e,x,rfl,hx,rfl⟩
  rw [cut,dite_eq_right hh] at h
  contradiction

def divide : K.Split (X ⊕ A) where
  vertex := S.vertex
  inner := S.cut M
  simple g := by
    unfold cut
    split
    · exact (M.simple _).map Sum.inl_injective
    exact List.nodup_nil
  fresh g z h := by
    obtain ⟨e,x,_,hx,rfl⟩ := S.cut_mem M h
    intro u hu
    obtain ⟨f,hf⟩ := (S.ports x).mp ⟨u,hu⟩
    exact M.fresh _ _ hx f hf
  disjoint g g' z h h' := by
    obtain ⟨e,x,rfl,hx,rfl⟩ := S.cut_mem M h
    obtain ⟨e',x',rfl,hx',hh⟩ := S.cut_mem M h'
    have hxx : x = x' := Sum.inl.inj hh
    subst x'
    exact congrArg S.piece (M.separate e e' x hx hx')
  covers z := by
    cases z with
    | inr t => exact .inl (S.unused t)
    | inl x =>
      rcases M.covers x with h|⟨e,h⟩
      · exact .inl ((S.ports x).mpr h)
      exact .inr ⟨S.piece e,by rw [S.at_piece]; exact List.mem_map.mpr ⟨x,h,rfl⟩⟩

theorem unused_path (g : F) (h : ¬S.used g) :
    (S.divide M).path g = [S.vertex (K.src g),S.vertex (K.dst g)] := by
  change _ :: (S.cut M g ++ _) = _
  rw [cut,dite_eq_right h]
  rfl

theorem used_path (e : E) :
    (S.divide M).path (S.piece e) =
      (Z e).order.map Sum.inl ++ if (P e).internal then [] else [S.vertex (K.dst (S.piece e))] := by
  change S.vertex (K.src (S.piece e)) :: (S.cut M (S.piece e) ++
    [S.vertex (K.dst (S.piece e))]) = _
  rw [S.first,S.at_piece,M.lines]
  by_cases h : (P e).internal = true
  · simp [h,S.last e h]
  simp [h]

end Sockets
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
