import KiwiLean.R398.Dec23RectangleCylinders
/-! Exact proof split from R398/StripRSWUnconditional; no new RSW assumption. -/
namespace KiwiLean.R398.Arm.RingRSW
open Set MeasureTheory KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

def p0 : ℝ := 1/4194304

theorem p0_pos : 0 < p0 := by norm_num [p0]

theorem horizontalRect_move_lower (x₀ y₀ x y : ℤ) (w h : ℕ) :
    (siteLaw critical).real (horizontalRect x₀ y₀ w h) ≤
      (siteLaw critical).real (horizontalRect x y w h) := by
  let d : Site := (x-x₀,y-y₀)
  have sub : shiftConfig d ⁻¹' horizontalRect x₀ y₀ w h ⊆ horizontalRect x y w h := by
    rintro ω ⟨l,r,hl,hr,p⟩
    refine ⟨d+l,d+r,?_,?_,p.add_left d ?_⟩
    · change x-x₀+l.1=x
      omega
    · change x-x₀+r.1=x+(w:ℤ)
      omega
    · intro z hz
      have h₁ : x₀ ≤ z.1 := hz.2.1.1
      have h₂ : z.1 ≤ x₀+(w:ℤ) := hz.2.1.2
      have h₃ : y₀ ≤ z.2 := hz.2.2.1
      have h₄ : z.2 ≤ y₀+(h:ℤ) := hz.2.2.2
      refine ⟨hz.1,?_⟩
      change (x ≤ x-x₀+z.1 ∧ x-x₀+z.1 ≤ x+(w:ℤ)) ∧ (y ≤ y-y₀+z.2 ∧ y-y₀+z.2 ≤ y+(h:ℤ))
      omega
  exact ((measurePreserving_shiftConfig critical d).measureReal_preimage
    ((local_horizontalRect x₀ y₀ w h).measurableSet (axisRectangle_finite x₀ y₀ w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono sub)

theorem horizontalRect_shorten {l y : ℤ} {W h w H : ℕ}
    (hw : 0 < w) (hW : w ≤ W) (hh : h ≤ H) :
    horizontalRect l y W h ⊆ horizontalRect l y w H := by
  rintro ω ⟨x₀,x₁,h₀,h₁,p⟩
  obtain ⟨u,v,hu,hv,walk⟩ := p.crosses_coordinate_slab (by omega : l < l+(w:ℤ))
    h₀.le (by omega : l+(w:ℤ) ≤ x₁.1)
  refine ⟨u,v,hu,hv,walk.mono ?_⟩
  intro z hz
  have up : z.2 ≤ y+(h:ℤ) := hz.1.2.2.2
  exact ⟨hz.1.1,hz.2,⟨hz.1.2.2.1,by change z.2 ≤ y+(H:ℤ); omega⟩⟩


end
end KiwiLean.R398.Arm.RingRSW
