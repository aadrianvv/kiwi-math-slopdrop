import KiwiLean.R412.SectorScheme

/-!
# R412: flatness at all ruler zero tests

Tied points have the same actual endpoint value. The passage
estimate places both measured positions in the same collapsed
radial margin, so the radial matrix respects the observable
equality without an additional guess.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {I : Type} {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F d R)

variable [Fintype E]

namespace Plot

variable {T} (P : T.Plot I) [Fintype X] {l m : Rays S} {c : C}

omit [Fintype X] in
include P in
theorem radial_equal (h : T.tied e x y) :
    Coarse.radial d ((T.line e).ρ (T.line e).right) ((T.line e).ρ x) =
      Coarse.radial d ((T.line e).ρ (T.line e).right) ((T.line e).ρ y) := by
  obtain ⟨v,hx,hy⟩ := h
  have ha := P.ready.rigid_value hx
  have hb := P.ready.rigid_value hy
  rcases T.rigid_tip hx with rfl|rfl
  · have hl {u : X} (hu : (T.line e).t u = (T.line e).t (T.port (H.src e))) :
        (T.line e).ρ u/d ≤ 10 :=
      (div_le_iff₀ (T.line e).hd).mpr (by
        linarith [T.unit,(T.line e).endpoint_low _ (hu.trans (T.line e).origin)])
    rw [Coarse.radial_flat _ _ (hl ha),Coarse.radial_flat _ _ (hl hb)]
  have hr {u : X} (hu : (T.line e).t u = (T.line e).t (T.port (H.dst e))) :
      ((T.line e).ρ (T.line e).right - (T.line e).ρ u)/d ≤ 10 :=
    (div_le_iff₀ (T.line e).hd).mpr (by
      linarith [T.unit,(T.line e).endpoint_high _ (hu.trans (T.line e).finish)])
  have he := (Coarse.radial_flat d ((T.line e).ρ (T.line e).right) (hr ha)).trans (Coarse.radial_flat d ((T.line e).ρ (T.line e).right) (hr hb)).symm
  rw [Coarse.radial_reverse,Coarse.radial_reverse] at he
  linarith

theorem flats [Fintype I] [Nonempty I] : P.scheme.sheet.Flats :=
  fun _ _ _ h => P.radial_equal h

end Plot

end Terrain
end Diagram
end KiwiLean.R412.Routing
