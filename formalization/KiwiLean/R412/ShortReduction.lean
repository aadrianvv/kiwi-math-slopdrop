import KiwiLean.R412.TenUnit
import KiwiLean.R412.ShortClusters
import KiwiLean.R412.SpreadScales

/-!
# R412: the short-cycle reduction from an intrinsic used subgraph

From a connected nontrivial old diagram, a covering unit-speed
interpolation and only the inverse distance inequality, construct
the rescaled stub target. The output includes the actual continuous
fold, the small-radius estimate, monotone tracks for the forest
load argument and the large spread needed for the five markers.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram
open Spread

variable [Fintype X] [Fintype E] {G : SimpleGraph X}

structure Prepared (H : Diagram V E) (O : Host Y E) (F : Interpolation G Y)
    (D : ℝ) (h i : ℕ) (S : Finset E) (T : Host Z E)
    (p : V ⊕ ↥(H.deleted O.length S) → Z)
    (B : H.Bent O S h T (fun x => p (.inl x))) : Prop where
  level : i ≤ h
  intrinsic : (H.stub (H.deleted O.length S)).Intrinsic T p
  connected : (H.stub (H.deleted O.length S)).Whole
  forest : (H.stub (H.deleted O.length S)).Forest S
  fold : H.Fold O.length S h T (fun x => p (.inl x))
  short : ∀ e ∈ S, small G (cloud O F.send) (radix h^i*D) e
  long : ∀ e ∉ S, 11 ≤ T.length e ∧
    ∃ x ∈ cloud O F.send e, ∃ z ∈ cloud O F.send e,
      2*1100000*marker h (radix h^i*D) < gd G x z
  local_inv : ∀ x y, dist ((B.push F).send x) ((B.push F).send y) ≤ 10 →
    gd G x y ≤ unit h (radix h^i*D)/10
  tracked : Nonempty (Tracks (B.push F) T (unit h (radix h^i*D)) (E × E × Bool))

theorem prepare [Nonempty E] {H : Diagram V E} {O : Host Y E} {q : V → Y}
    {h : ℕ} (hc : H.Whole) (A : H.Intrinsic O q) (hg : G.Connected)
    (F : Interpolation G Y) {D : ℝ} (hd : 0 < D) (hh : 2 ≤ h)
    (he : Fintype.card E ≤ h) (hinv : ∀ x y, gd G x y ≤ D * dist (F.send x) (F.send y)) :
    ∃ i S, ∃ _m : MetricSpace (H.StubSpace O.length S h),
      ∃ T : Host (H.StubSpace O.length S h) E,
      ∃ p : V ⊕ ↥(H.deleted O.length S) → H.StubSpace O.length S h,
      ∃ B, H.Prepared O F D h i S T p B := by
  obtain ⟨i,hi,S,hs,hl⟩ := short_long O F.send he hd (radix_one h) hinv
  have hn := (card_le_univ S).trans he
  obtain ⟨m,T,p,hp,L⟩ := hc.target A.positive hn
  obtain ⟨B⟩ := L.bend A
  have h₀ : D ≤ radix h^i*D := le_mul_of_one_le_left hd.le (one_le_pow₀ (radix_one _))
  have hr := hd.le.trans h₀
  have hu (e : E) (h₁ : e ∉ S) := old_length (hl e h₁).1
  refine ⟨i,S,m,T,p,B,hi,hp,hc.stub _ _,H.short_forest _ _,L,hs,?_,?_,?_⟩
  · intro e h₁
    obtain ⟨_,x,hx,z,hz,hxz⟩ := hl e h₁
    refine ⟨?_,x,hx,z,hz,(marker_max h hr).trans_lt hxz⟩
    rw [L.retained h₁,le_div_iff₀ (by positivity : 0 < (h:ℝ)+1)]
    exact hu _ h₁
  · intro x y hxy
    exact Bent.close (B := B) A L hg hh hd.le h₀ hinv hs sdiff_subset hp hu hxy
  apply B.tracks F A hd.le _ hinv
  have h₁ := mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (h:ℝ)+1)
  have h₂ : 0 ≤ ((h:ℝ)+1)*D := by positivity
  linarith [unit_min hh hr]

end Diagram
end KiwiLean.R412.Routing
