import KiwiLean.R398.RSWStripGeometry
import KiwiLean.R398.CriticalHarris
import KiwiLean.R404.TriangularArmTranslation

/-! The native finite rectangle cylinder and translation lemmas originally formed
the first section of RSWStripProbability. No transform or continuum prior is used. -/
namespace KiwiLean.R398.Arm
open Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped Classical ENNReal
noncomputable section

private theorem open_of_le {ω ν : Config} (h : ω ≤ ν) : openSites ω ⊆ openSites ν := by
  intro z hz
  have hh : ω z ≤ ν z := h z
  change ω z = true at hz
  change ν z = true
  rw [hz] at hh
  cases hν : ν z
  · rw [hν] at hh
    exact False.elim ((by decide : ¬ true ≤ false) hh)
  · rfl

theorem upper_horizontalRect (x y : ℤ) (w h : ℕ) : IsUpperSet (horizontalRect x y w h) := by
  rintro ω ν hh ⟨l,r,hl,hr,p⟩
  exact ⟨l,r,hl,hr,p.mono (inter_subset_inter_left _ (open_of_le hh))⟩

theorem upper_verticalRect (x y : ℤ) (w h : ℕ) : IsUpperSet (verticalRect x y w h) := by
  rintro ω ν hh ⟨b,t,hb,ht,p⟩
  exact ⟨b,t,hb,ht,p.mono (inter_subset_inter_left _ (open_of_le hh))⟩

private theorem rect_opens_congr {S : Set Site} {ω ν : Config}
    (same : ∀ z ∈ S, ω z = ν z) : openSites ω ∩ S = openSites ν ∩ S := by
  ext z
  exact ⟨fun hz => ⟨(same z hz.2).symm.trans hz.1,hz.2⟩,
    fun hz => ⟨(same z hz.2).trans hz.1,hz.2⟩⟩

theorem local_horizontalRect (x y : ℤ) (w h : ℕ) :
    SiteLocal (axisRectangle x y w h) (horizontalRect x y w h) := by
  intro ω ν he
  change (∃ l r : Site, l.1=x ∧ r.1=x+(w:ℤ) ∧ Walk (openSites ω ∩ axisRectangle x y w h) l r) ↔ _
  rw [rect_opens_congr he]
  rfl

theorem local_verticalRect (x y : ℤ) (w h : ℕ) :
    SiteLocal (axisRectangle x y w h) (verticalRect x y w h) := by
  intro ω ν he
  change (∃ b t : Site, b.2=y ∧ t.2=y+(h:ℤ) ∧ Walk (openSites ω ∩ axisRectangle x y w h) b t) ↔ _
  rw [rect_opens_congr he]
  rfl

private theorem shift_walk {x y : ℤ} {w h : ℕ} {ω : Config} {l r : Site}
    (p : Walk (openSites (shiftConfig (x,y) ω) ∩ axisRectangle 0 0 w h) l r) :
    Walk (openSites ω ∩ axisRectangle x y w h) ((x,y)+l) ((x,y)+r) := by
  apply p.add_left
  intro z hz
  refine ⟨hz.1,?_⟩
  have h₁ : 0 ≤ z.1 := hz.2.1.1
  have h₂ : z.1 ≤ (w:ℤ) := by simpa using hz.2.1.2
  have h₃ : 0 ≤ z.2 := hz.2.2.1
  have h₄ : z.2 ≤ (h:ℤ) := by simpa using hz.2.2.2
  change (x ≤ x+z.1 ∧ x+z.1 ≤ x+(w:ℤ)) ∧ (y ≤ y+z.2 ∧ y+z.2 ≤ y+(h:ℤ))
  omega

private theorem horizontalRect_shift_subset (x y : ℤ) (w h : ℕ) :
    shiftConfig (x,y) ⁻¹' horizontalRect 0 0 w h ⊆ horizontalRect x y w h := by
  rintro ω ⟨l,r,hl,hr,p⟩
  refine ⟨(x,y)+l,(x,y)+r,?_,?_,shift_walk p⟩
  · change x+l.1 = x
    omega
  · change x+r.1 = x+(w:ℤ)
    omega

private theorem verticalRect_shift_subset (x y : ℤ) (w h : ℕ) :
    shiftConfig (x,y) ⁻¹' verticalRect 0 0 w h ⊆ verticalRect x y w h := by
  rintro ω ⟨b,t,hb,ht,p⟩
  refine ⟨(x,y)+b,(x,y)+t,?_,?_,shift_walk p⟩
  · change y+b.2 = y
    omega
  · change y+t.2 = y+(h:ℤ)
    omega

theorem horizontalRect_shift_lower (x y : ℤ) (w h : ℕ) :
    (siteLaw critical).real (horizontalRect 0 0 w h) ≤ (siteLaw critical).real (horizontalRect x y w h) :=
  ((measurePreserving_shiftConfig critical (x,y)).measureReal_preimage
    ((local_horizontalRect 0 0 w h).measurableSet (axisRectangle_finite 0 0 w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono (horizontalRect_shift_subset x y w h))

theorem verticalRect_shift_lower (x y : ℤ) (w h : ℕ) :
    (siteLaw critical).real (verticalRect 0 0 w h) ≤ (siteLaw critical).real (verticalRect x y w h) :=
  ((measurePreserving_shiftConfig critical (x,y)).measureReal_preimage
    ((local_verticalRect 0 0 w h).measurableSet (axisRectangle_finite 0 0 w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono (verticalRect_shift_subset x y w h))

#print axioms horizontalRect_shift_lower
#print axioms verticalRect_shift_lower
end
end KiwiLean.R398.Arm
