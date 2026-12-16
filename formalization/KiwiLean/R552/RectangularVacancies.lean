import KiwiLean.R552.MarkedCounts
import KiwiLean.R552.CompleteBipartite

/-! # The two sides of a residual bipartite graph

Each occupied vertex on a given side specifies its unique matching
edge. The numbers of vacancies are consequently exact, without
assuming that the graph is regular or balanced.
-/

set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
namespace KiwiLean.R552.Profile

variable {A B : Type*} {G : SimpleGraph (A ⊕ B)} {r : ℕ}

/-- A rectangular bipartite graph in which every vertex misses at most
`r` possible neighbours in the opposite part. -/
structure Near (G : SimpleGraph (A ⊕ B)) (r : ℕ) : Prop where
  sub : G ≤ completeBipartiteGraph A B
  left : ∀ x : A, Nat.card {y : B // ¬ G.Adj (.inl x) (.inr y)} ≤ r
  right : ∀ y : B, Nat.card {x : A // ¬ G.Adj (.inl x) (.inr y)} ≤ r

namespace Near

variable (h : Near G r) {M : Finset (Sym2 (A ⊕ B))} (hM : IsMatching G M)
include h hM

lemma pairs (e : ↥M) : ∃ p, bipEdge A B p = e.1 :=
  exists_bipEdge (edgeSet_mono h.sub (hM.1 e e.property))

def ends (h : Near G r) (hM : IsMatching G M) (e : ↥M) : A × B :=
  (h.pairs hM e).choose

lemma edge_eq (e : ↥M) : bipEdge A B (h.ends hM e) = e.1 :=
  (h.pairs hM e).choose_spec

lemma incident_left (e : ↥M) (x : A) :
    Sum.inl x ∈ e.1 ↔ x = (h.ends hM e).1 := by
  exact (h.edge_eq hM e) ▸ (inl_mem_bipEdge (a := x) (p := h.ends hM e))

lemma incident_right (e : ↥M) (y : B) :
    Sum.inr y ∈ e.1 ↔ y = (h.ends hM e).2 := by
  exact (h.edge_eq hM e) ▸ (inr_mem_bipEdge (b := y) (p := h.ends hM e))

lemma right_injective : Function.Injective (fun e : ↥M => (h.ends hM e).2) := by
  intro e f he
  exact Subtype.ext (hM.eq_of_incident e.property f.property
    ((h.incident_right hM e _).mpr rfl) ((h.incident_right hM f _).mpr he))

variable [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

omit h in
private lemma card_side {W : Type*} [DecidableEq W] [Fintype W]
    (f : W → A ⊕ B) (g : ↥M → W)
    (hf : ∀ e : ↥M, ∀ z, f z ∈ e.1 ↔ z = g e) :
    Nat.card {z // f z ∈ free M} + M.card = Fintype.card W := by
  let e : ↥M ↪ W := ⟨g,fun a b he => Subtype.ext
    (hM.eq_of_incident a.property b.property ((hf a _).mpr rfl) ((hf b _).mpr he))⟩
  have he : (univ.filter fun z => f z ∈ free M) = (univ.map e)ᶜ := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_free,mem_compl,mem_map,not_exists]
    constructor
    · intro hz a ha
      exact hz a a.property ((hf a z).mpr ha.symm)
    · intro hz a ha he
      exact hz ⟨a,ha⟩ ((hf ⟨a,ha⟩ z).mp he).symm
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,he]
  simpa only [card_map,card_univ,Fintype.card_coe] using card_compl_add_card (univ.map e)

lemma card_left : Nat.card {x : A // Sum.inl x ∈ free M} + M.card = Fintype.card A :=
  card_side hM Sum.inl _ (h.incident_left hM)

lemma card_right : Nat.card {y : B // Sum.inr y ∈ free M} + M.card = Fintype.card B :=
  card_side hM Sum.inr _ (h.incident_right hM)

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
lemma choices (x : A) :
    M.card - r ≤ Nat.card {e : ↥M // G.Adj (.inl x) (.inr (h.ends hM e).2)} := by
  classical
  let P (e : ↥M) := G.Adj (.inl x) (.inr (h.ends hM e).2)
  let f (e : {e // ¬ P e}) : {b : B // ¬ G.Adj (.inl x) (.inr b)} :=
    ⟨(h.ends hM e.val).2,e.property⟩
  have he : Nat.card {e // ¬ P e} ≤ r := le_trans
    (Nat.card_le_card_of_injective f (fun _ _ h' =>
      Subtype.ext (h.right_injective hM (congrArg Subtype.val h')))) (h.left x)
  change M.card - r ≤ Nat.card {e // P e}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_coe] at he
  rw [Nat.card_eq_fintype_card]
  omega

#print axioms card_left
#print axioms choices
end Near
end KiwiLean.R552.Profile
