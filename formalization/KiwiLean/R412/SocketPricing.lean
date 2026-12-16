import KiwiLean.R412.Sockets

/-!
# R412: the exact positive-gap network of the output subdivision

Charge the augmented-graph distance on consecutive labels of a
used course. A gap on an unoccupied piece, or the last gap out
to a fresh terminal vertex, costs the original source cardinality.
The resulting directed network is literally the reinsertion of the
layout, including when a used and an unused gap are parallel.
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

namespace Sockets

variable (S : Sockets P K A) (M : Interiors P Z)

theorem old_pair {e : E} {x y : X} :
    [Sum.inl x,Sum.inl y] <:+: (S.divide M).path (S.piece e) ↔ [x,y] <:+: (Z e).order := by
  rw [S.used_path]
  constructor
  · intro h
    let erase : X ⊕ A → Option X := Sum.elim some (fun _ => none)
    have hh := h.filterMap erase
    have hu : List.filterMap erase ((Z e).order.map Sum.inl) = (Z e).order := by
      rw [List.filterMap_map]
      exact List.filterMap_some
    rw [List.filterMap_append,hu] at hh
    by_cases he : (P e).internal = true
    · simpa [he,erase] using hh
    obtain ⟨t,ht⟩ := S.tip e he
    rw [ite_eq_right he,ht,show List.filterMap erase [Sum.inr t] = [] from rfl,List.append_nil] at hh
    exact hh
  intro h
  exact List.infix_append_of_infix_left (h.map Sum.inl)

def old (g : F) (u v : X ⊕ A) : Prop :=
  S.used g ∧ ∃ x y, u = .inl x ∧ v = .inl y

def price (n : ℕ) (g : F) (u v : X ⊕ A) :=
  if S.used g then match u,v with
    | .inl x,.inl y => R.graph.dist x y
    | _,_ => n
  else n

def extra (u v : X ⊕ A) := ∃ g, [u,v] <:+: (S.divide M).path g ∧ ¬S.old g u v

theorem unused_price (n : ℕ) {g : F} {u v : X ⊕ A} (h : ¬S.old g u v) :
    S.price n g u v = n := by
  unfold price
  split
  · next hg =>
    cases u <;> cases v
    · exact (h ⟨hg,_,_,rfl,rfl⟩).elim
    all_goals rfl
  rfl

theorem at_price (n : ℕ) (e : E) (x y : X) :
    S.price n (S.piece e) (.inl x) (.inl y) = R.graph.dist x y := by
  have hh : S.used (S.piece e) := ⟨e,rfl⟩
  rw [price,ite_eq_left hh]

theorem exact_reinsertion (n : ℕ) :
    (S.divide M).tariff (S.price n) =
      reinsert (layout R.graph Z) Sum.inl (S.extra M) n := by
  funext u v k
  apply propext
  constructor
  · rintro ⟨g,hg,rfl⟩
    by_cases hh : S.old g u v
    · obtain ⟨⟨e,rfl⟩,x,y,rfl,rfl⟩ := hh
      exact .inl ⟨x,y,rfl,rfl,e,(S.old_pair M).mp hg,S.at_price n e x y⟩
    exact .inr ⟨⟨g,hg,hh⟩,S.unused_price n hh⟩
  rintro (⟨x,y,rfl,rfl,e,he,rfl⟩|⟨⟨g,hg,hh⟩,rfl⟩)
  · exact ⟨S.piece e,(S.old_pair M).mpr he,S.at_price n e x y⟩
  exact ⟨g,hg,S.unused_price _ hh⟩

theorem lengths (n : ℕ) (hn : 0 < n) (hg : R.graph.Connected)
    (hu : ∀ e, (Z e).order.Nodup) :
    ∃ ℓ : (S.divide M).Gap → ℕ, (∀ i, 0 < ℓ i) ∧
      (S.divide M).diagram.net ℓ = reinsert (layout R.graph Z) Sum.inl (S.extra M) n := by
  rw [← S.exact_reinsertion M n]
  apply (S.divide M).lengths
  rw [S.exact_reinsertion]
  exact reinsert_positive _ _ hn (positive_layout hg hu)

end Sockets
end Scheme.Catalogue.Junctions
end KiwiLean.R412.Routing
