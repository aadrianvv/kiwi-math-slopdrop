import KiwiLean.R412.Reinsertion

/-!
# R412: actual subdivisions and positive lengths

A diagram records the two endpoints of every named edge. Equal
endpoints and parallel edges are allowed. A refinement replaces
each edge by a path with distinct new internal vertices; none of
them is an old vertex or belongs to another path. The whole target
is accounted for. The individual gaps receive their own lengths,
including parallel gaps of different lengths.

Two successive such subdivisions suffice: the first marks the
fixed cuts, unused portions and inserted vertices. The second
inserts the ordered source vertices. Reorienting a gap between
these steps does not change the undirected graph.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

structure Diagram (V E : Type*) where
  src : E → V
  dst : E → V

namespace Diagram

variable {V E Y Z : Type*} (H : Diagram V E)

def turn (b : E → Bool) : Diagram V E :=
  ⟨fun e => if b e then H.dst e else H.src e,fun e => if b e then H.src e else H.dst e⟩

def net (cost : E → ℕ) : Net V :=
  fun x y n => ∃ e, H.src e = x ∧ H.dst e = y ∧ cost e = n

structure Split (H : Diagram V E) (Y : Type*) where
  vertex : V ↪ Y
  inner : E → List Y
  simple : ∀ e, (inner e).Nodup
  fresh : ∀ e x, x ∈ inner e → ∀ u, vertex u ≠ x
  disjoint : ∀ e f x, x ∈ inner e → x ∈ inner f → e = f
  covers : ∀ x, (∃ u, vertex u = x) ∨ ∃ e, x ∈ inner e

namespace Split

variable {H} (S : H.Split Y)

def path (e : E) := S.vertex (H.src e) :: (S.inner e ++ [S.vertex (H.dst e)])

abbrev Gap := Σ e, Fin ((S.inner e).length + 1)

theorem path_length (e : E) : (S.path e).length = (S.inner e).length + 2 := by
  simp [path]

def diagram : Diagram Y S.Gap where
  src i := (S.path i.1)[i.2.val]'(by rw [S.path_length]; omega)
  dst i := (S.path i.1)[i.2.val+1]'(by rw [S.path_length]; omega)

theorem pair_iff {e : E} {x y : Y} :
    [x,y] <:+: S.path e ↔ ∃ i : Fin ((S.inner e).length+1),
      S.diagram.src ⟨e,i⟩ = x ∧ S.diagram.dst ⟨e,i⟩ = y := by
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨i,hi,hu⟩
    have h₀ := hu 0 (by simp)
    have h₁ := hu 1 (by simp)
    rw [S.path_length] at hi
    simp only [List.length_cons,List.length_nil] at hi
    have ha : i < (S.path e).length := by rw [S.path_length]; omega
    have hb : i+1 < (S.path e).length := by rw [S.path_length]; omega
    rw [Nat.zero_add,List.getElem?_eq_getElem ha] at h₀
    rw [Nat.add_comm,List.getElem?_eq_getElem hb] at h₁
    exact ⟨⟨i,by omega⟩,Option.some.inj h₀,Option.some.inj h₁⟩
  rintro ⟨i,rfl,rfl⟩
  refine ⟨i.val,?_,?_⟩
  · rw [S.path_length]
    simp only [List.length_cons,List.length_nil]
    omega
  intro j hj
  have hh : j = 0 ∨ j = 1 := by simp only [List.length_cons,List.length_nil] at hj; omega
  rcases hh with rfl|rfl
  · rw [Nat.zero_add,List.getElem?_eq_getElem (by rw [S.path_length]; omega)]
    rfl
  rw [Nat.add_comm,List.getElem?_eq_getElem (by rw [S.path_length]; omega)]
  rfl

def tariff (c : E → Y → Y → ℕ) : Net Y :=
  fun x y n => ∃ e, [x,y] <:+: S.path e ∧ c e x y = n

theorem lengths (c : E → Y → Y → ℕ) (h : Positive (S.tariff c)) :
    ∃ ℓ : S.Gap → ℕ, (∀ g, 0 < ℓ g) ∧ S.diagram.net ℓ = S.tariff c := by
  let ℓ (g : S.Gap) := c g.1 (S.diagram.src g) (S.diagram.dst g)
  refine ⟨ℓ,?_,?_⟩
  · rintro ⟨e,i⟩
    exact h (x := S.diagram.src ⟨e,i⟩) (y := S.diagram.dst ⟨e,i⟩)
      ⟨e,S.pair_iff.mpr ⟨i,rfl,rfl⟩,rfl⟩
  funext x y n
  apply propext
  constructor
  · rintro ⟨⟨e,i⟩,rfl,rfl,rfl⟩
    exact ⟨e,S.pair_iff.mpr ⟨i,rfl,rfl⟩,rfl⟩
  rintro ⟨e,he,rfl⟩
  obtain ⟨i,rfl,rfl⟩ := S.pair_iff.mp he
  exact ⟨⟨e,i⟩,rfl,rfl,rfl⟩

end Split

/-- Precisely two rounds of ordinary finite subdivision, with the
option of reversing the names of individual edges between rounds. -/
def Realizes (F : Net Z) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (S : H.Split Y) (b : S.Gap → Bool)
    (Q : (S.diagram.turn b).Split Z) (ℓ : Q.Gap → ℕ),
      (∀ i, 0 < ℓ i) ∧ Q.diagram.net ℓ = F

end Diagram
end KiwiLean.R412.Routing
