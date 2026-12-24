import KiwiLean.R412.HairInterpolation
import KiwiLean.R412.FoldTracks

/-!
# R412: the augmentation adds only singleton tracks

All old monotone passages use exactly their old coordinates,
with the same inverse slope by preservation of old graph
distances. Each auxiliary graph leaf gets a private singleton
track at any interval description of its target point.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {X Y E A U : Type*}

variable [MetricSpace Y] {G : SimpleGraph X} {F : Interpolation G Y} {p : A → Y}

namespace Hair

variable (P : ∀ a, Attachment F (p a))

theorem tracked {T : Host Y E} {D : ℝ} (hg : G.Connected) (Q : Tracks F T D U) :
    Nonempty (Tracks (install P) T D (U ⊕ A)) := by
  choose e t ht he using fun a => T.cover (p a)
  let v : U ⊕ A → Finset (X ⊕ A)
    | .inl u => (Q.vertices u).image Sum.inl
    | .inr a => {.inr a}
  let f : U ⊕ A → X ⊕ A → ℝ
    | .inl u,x => Q.pos u (back (owners P) x)
    | .inr a,_ => t a
  refine ⟨⟨v,Sum.elim Q.edge e,f,?_,?_,?_⟩⟩
  · rintro (x|a)
    · obtain ⟨u,hu⟩ := Q.cover x
      exact ⟨.inl u,mem_image_of_mem _ hu⟩
    exact ⟨.inr a,mem_singleton_self _⟩
  · rintro (u|a) z hz
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact Q.image _ _ hx
    rw [mem_singleton.mp hz]
    exact ⟨ht _,he _⟩
  rintro (u|a) z hz w hw
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rw [old_dist G _ hg]
    exact Q.inverse _ _ hx _ hy
  rw [mem_singleton.mp hz,mem_singleton.mp hw,gd_self,sub_self,abs_zero,mul_zero]

theorem track_count [Fintype E] [Fintype A] :
    Fintype.card ((E × E × Bool) ⊕ A) = 2*Fintype.card E^2 + Fintype.card A := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  ring

end Hair
end KiwiLean.R412.Routing
