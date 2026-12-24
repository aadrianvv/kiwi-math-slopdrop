import KiwiLean.R412.StubTarget

/-!
# R412: the short pieces really form a forest

A stub cannot participate in any cycle because its new endpoint
has degree one. Projecting the remaining path omits every deleted
edge. A cycle using a retained edge would then witness a cycle in
the original short forest after erasure of that same edge.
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

variable {H : Diagram V E} {D S A : Finset E}

theorem Linked.project_keep {u v : V ⊕ D} (h : (H.stub D).Linked S u v)
    (hs : ∀ e ∈ S, e ∉ D → e ∈ A) :
    H.Linked A (H.home D u) (H.home D v) := by
  intro P hp
  refine h (fun a => P (H.home D a)) ?_
  intro e he
  change P (H.src e) ↔ P (H.home D ((H.stub D).dst e))
  rw [H.home_destination]
  split
  · rfl
  rename_i h₀
  exact hp _ (hs _ he h₀)

theorem private_end (H : Diagram V E) (D S : Finset E) {e : E} (he : e ∈ D) :
    ¬(H.stub D).Linked (S.erase e) ((H.stub D).src e) ((H.stub D).dst e) := by
  let z : V ⊕ D := .inr ⟨e,he⟩
  have hp : (H.stub D).Stable (S.erase e) (fun x => x = z) := by
    intro f hf
    have hn := (mem_erase.mp hf).1
    change (H.stub D).src f = z ↔ (H.stub D).dst f = z
    by_cases h : f ∈ D
    · simp [H.stub_leaf D h,z,Subtype.ext_iff,hn]
    simp [H.stub_old D h,z]
  intro hl
  have hh := (hl _ hp).mpr (H.stub_leaf D he)
  change (Sum.inl (H.src e) : V ⊕ D) = .inr ⟨e,he⟩ at hh
  cases hh

theorem short_forest (H : Diagram V E) (w : E → ℝ) (S : Finset E) :
    (H.stub (H.deleted w S)).Forest S := by
  intro e he hh
  by_cases hn : e ∈ H.deleted w S
  · exact H.private_end _ _ hn hh
  have hr : e ∈ H.priced w S := not_not.mp fun h => hn (mem_sdiff.mpr ⟨he,h⟩)
  have hc : ∀ f ∈ S.erase e, f ∉ H.deleted w S → f ∈ (H.priced w S).erase e := by
    intro f hf hd
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hf
    exact mem_erase.mpr ⟨h₁,not_not.mp fun h => hd (mem_sdiff.mpr ⟨h₂,h⟩)⟩
  have h₀ := hh.project_keep hc
  rw [H.stub_old _ hn] at h₀
  exact (H.priced_spec w S).1 e hr h₀

end Diagram
end KiwiLean.R412.Routing
