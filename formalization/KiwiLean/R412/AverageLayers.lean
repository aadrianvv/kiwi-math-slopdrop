import KiwiLean.R412.SpanningList

/-!
# R412: the rooted layers of a recursive piece

All graphs have the same vertex type. The rank decreases by one toward
the center, and changes by at most one along every internal edge.
A predecessor walk is therefore a shortest path *inside* the piece.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Stretch.Cone

variable {X : Type*} {G : SimpleGraph X} {o x y : X} {S U : Finset X} {R : ℕ}

lemma walk_parent (h : G.Reachable x o) (hne : x ≠ o) :
    ∃ y, G.Adj x y ∧ G.Reachable y o ∧ G.dist y o + 1 = G.dist x o := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ y _ a q =>
    have hh := a.reachable.dist_triangle_left o
    rw [dist_eq_one_iff_adj.mpr a] at hh
    rw [Walk.length_cons] at hp
    exact ⟨y,a,⟨q⟩,by have := dist_le q; omega⟩

lemma one_step (o : X) (h : G.Adj x y) : G.dist x o ≤ G.dist y o + 1 := by
  have hh := h.reachable.dist_triangle_left o
  rw [dist_eq_one_iff_adj.mpr h,add_comm] at hh
  exact hh

structure Layer (G : SimpleGraph X) (S : Finset X) (o : X) (R : ℕ) where
  rank : X → ℕ
  root : o ∈ S
  zero : rank o = 0
  cap : ∀ x ∈ S, rank x ≤ R
  step : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → rank x ≤ rank y + 1
  prev : ∀ x ∈ S, x ≠ o → ∃ y ∈ S, G.Adj x y ∧ rank y + 1 = rank x

def initial [Fintype X] (h : G.Connected) (o : X) :
    Layer G univ o (Fintype.card X) where
  rank x := G.dist x o
  root := mem_univ _
  zero := dist_self
  cap x _ := by
    obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist x o
    exact hp ▸ (p.isPath_of_length_eq_dist hp).length_lt.le
  step _ _ _ _ hxy := one_step _ hxy
  prev x _ hne := by
    obtain ⟨y,hy,_,he⟩ := walk_parent (h x o) hne
    exact ⟨y,mem_univ _,hy,he⟩

def portion (G : SimpleGraph X) (U : Finset X) : SimpleGraph X where
  Adj x y := x ∈ U ∧ y ∈ U ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

namespace Layer
variable (L : Layer G S o R)

def core (t : ℕ) := S.filter fun x => L.rank x ≤ t

lemma mem_core {t : ℕ} : x ∈ L.core t ↔ x ∈ S ∧ L.rank x ≤ t := mem_filter

lemma core_sub (t : ℕ) : L.core t ⊆ S := filter_subset _ _

def inner (t : ℕ) : Layer G (L.core t) o t where
  rank := L.rank
  root := (L.mem_core).mpr ⟨L.root,by rw [L.zero]; omega⟩
  zero := L.zero
  cap _ hx := (L.mem_core.mp hx).2
  step x hx y hy := L.step x (L.core_sub t hx) y (L.core_sub t hy)
  prev x hx hne := by
    obtain ⟨y,hy,ha,he⟩ := L.prev _ (L.core_sub t hx) hne
    exact ⟨y,L.mem_core.mpr ⟨hy,by have := (L.mem_core.mp hx).2; omega⟩,ha,he⟩

structure Remainder (t : ℕ) (U : Finset X) : Prop where
  subset : U ⊆ S
  above : ∀ x ∈ U, t < L.rank x
  prev : ∀ x ∈ U, ∃ y ∈ L.core t ∪ U, G.Adj x y ∧ L.rank y + 1 = L.rank x

lemma outer (t : ℕ) : L.Remainder t (S \ L.core t) := by
  have he (x : X) (hx : x ∈ S \ L.core t) : t < L.rank x :=
    lt_of_not_ge (fun hh => (mem_sdiff.mp hx).2 (L.mem_core.mpr ⟨(mem_sdiff.mp hx).1,hh⟩))
  refine ⟨sdiff_subset,he,?_⟩
  intro x hx
  have hn : x ≠ o := by
    rintro rfl
    have := he _ hx
    rw [L.zero] at this
    omega
  rw [union_sdiff_of_subset (L.core_sub t)]
  exact L.prev x (mem_sdiff.mp hx).1 hn

variable {L} {t : ℕ}

lemma Remainder.disjoint (H : L.Remainder t U) : Disjoint (L.core t) U :=
  disjoint_left.mpr fun x hx hu => (H.above x hu).not_ge (L.mem_core.mp hx).2

lemma Remainder.bridge (H : L.Remainder t U) (hu : U.Nonempty) :
    ∃ z ∈ U, L.rank z = t + 1 ∧ ∃ y ∈ L.core t, G.Adj z y := by
  obtain ⟨z,hz,hmin⟩ := U.exists_min_image L.rank hu
  obtain ⟨y,hy,ha,he⟩ := H.prev _ hz
  have hc : y ∈ L.core t := (mem_union.mp hy).resolve_right (fun h => by
    have := hmin y h
    omega)
  exact ⟨z,hz,by have := (L.mem_core.mp hc).2; have := H.above z hz; omega,y,hc,ha⟩

#print axioms Remainder.bridge
end Layer
end KiwiLean.R412.Stretch.Cone
