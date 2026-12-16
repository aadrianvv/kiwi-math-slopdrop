import KiwiLean.R412.IntervalPoints

/-!
# R412: the diagram after cutting short cycles

The old tail of each discarded edge becomes its only attached
vertex. The opposite endpoint is a fresh, private leaf. Retained
edges and their names are untouched. Connectivity survives since
the retained short forest spans exactly the old components.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E Y : Type*}

namespace Diagram

variable (H : Diagram V E) (D : Finset E)

def stub : Diagram (V ⊕ D) E where
  src e := .inl (H.src e)
  dst e := if h : e ∈ D then .inr ⟨e,h⟩ else .inl (H.dst e)

def home : V ⊕ D → V := Sum.elim id fun e => H.src e.val

@[simp] theorem stub_source (e : E) : (H.stub D).src e = .inl (H.src e) := rfl

theorem stub_leaf {e : E} (he : e ∈ D) : (H.stub D).dst e = .inr ⟨e,he⟩ := by
  simp [stub,he]

theorem stub_old {e : E} (he : e ∉ D) : (H.stub D).dst e = .inl (H.dst e) := by
  simp [stub,he]

@[simp] theorem home_vertex (x : V) : H.home D (.inl x) = x := rfl

theorem home_destination (e : E) :
    H.home D ((H.stub D).dst e) = if e ∈ D then H.src e else H.dst e := by
  by_cases he : e ∈ D
  · rw [H.stub_leaf D he,ite_eq_left he]
    rfl
  rw [H.stub_old D he,ite_eq_right he]
  rfl

variable {H D} {S A : Finset E} {x y : V}

theorem Linked.project {u v : V ⊕ D} (h : (H.stub D).Linked S u v) :
    H.Linked S (H.home D u) (H.home D v) := by
  intro P hp
  refine h (fun a => P (H.home D a)) ?_
  intro e he
  change P (H.src e) ↔ P (H.home D ((H.stub D).dst e))
  rw [H.home_destination]
  split
  · rfl
  exact hp _ he

theorem Linked.lift (h : H.Linked S x y)
    (he : ∀ e ∈ S, (H.stub D).Linked A (.inl (H.src e)) (.inl (H.dst e))) :
    (H.stub D).Linked A (.inl x) (.inl y) := by
  intro P hp
  exact h (fun v => P (.inl v)) fun e h₁ => he e h₁ P hp

theorem Linked.keep (h : H.Linked S x y) (hs : S ⊆ A) (hd : Disjoint S D) :
    (H.stub D).Linked A (.inl x) (.inl y) := by
  apply h.lift
  intro e he
  rw [← H.stub_old D (disjoint_left.mp hd he),← H.stub_source D]
  exact .edge (hs he)

theorem stub_link [Fintype E] {w : E → ℝ} (h : H.Linked univ x y) (S : Finset E) :
    (H.stub (S \ H.priced w S)).Linked univ (.inl x) (.inl y) := by
  apply h.lift
  intro e _
  by_cases he : e ∈ S
  · have hc := (H.priced_iff w S _ _).mpr (Linked.edge he)
    exact hc.keep (subset_univ _) (disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp h₂).2 h₁)
  have hn : e ∉ S \ H.priced w S := fun h₁ => he (mem_sdiff.mp h₁).1
  rw [← H.stub_old _ hn,← H.stub_source]
  exact .edge (mem_univ _)

theorem tied [Fintype E] (H : Diagram V E) (D : Finset E) (x : V ⊕ D) :
    (H.stub D).Linked univ x (.inl (H.home D x)) := by
  rcases x with x|⟨e,he⟩
  · exact .refl _
  have h : (H.stub D).Linked univ ((H.stub D).src e) ((H.stub D).dst e) :=
    .edge (mem_univ _)
  rw [H.stub_leaf D he] at h
  exact h.symm

theorem Whole.stub [Fintype E] (h : H.Whole) (w : E → ℝ) (S : Finset E) :
    (H.stub (S \ H.priced w S)).Whole :=
  fun x y => (H.tied _ x).trans ((stub_link (w := w) (h _ _) S).trans (H.tied _ y).symm)

theorem sized [Fintype V] (D : Finset E) :
    Fintype.card (V ⊕ D) = Fintype.card V + D.card := by
  rw [Fintype.card_sum,Fintype.card_coe]

end Diagram
end KiwiLean.R412.Routing
