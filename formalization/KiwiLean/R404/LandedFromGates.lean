import KiwiLean.R404.CrossGateExtension
import KiwiLean.R404.ProjectionRSW
import KiwiLean.R404.NolinLengthGuard

/-! A single centred gate estimate suffices for the bulk Russo lower
bound. Uniform finite RSW pays for extending the four short arms to the
four assigned sides at every translate throughout the central board. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm RectPivotal
open OrdinaryArms.RectangleBlock

private theorem rail_lower {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) :
    ∃ b : ℝ, 0 < b ∧ ∀ (p : Icc (0:ℝ) 1) (r : ℕ), 0 < r →
      ε ≤ (siteLaw p).real (horizontalRect 0 0 (2*r) (2*r)) →
      b ≤ (siteLaw p).real (rail r) := by
  obtain ⟨q,qp,rsw⟩ := finite_bernoulli_rsw.positive 16 (by decide) ε ep (by linarith)
  refine ⟨q*ε,mul_pos qp ep,?_⟩
  intro p r _ square
  let l := 2*(r:ℤ)
  let A := horizontalRect l (-r) (32*r) (2*r)
  let M := verticalRect l (-r) (2*r) (2*r)
  have short : ε ≤ (siteLaw p).real M :=
    square.trans (horizontal_to_vertical p l (-r) (2*r) (2*r))
  have base : ε ≤ (siteLaw p).real (OrdinaryArms.relaxedHorizontal 0 0 (2*r+2) (2*r+2)) := by
    rwa [relaxed_square_padded]
  have high := rsw p _ (by omega) base
  rw [← core_eq (by omega : 2 ≤ 16*(2*r+2))] at high
  have long : q ≤ (siteLaw p).real A := by
    unfold A
    rw [← core_padded]
    exact high.trans ((measureReal_mono (core_subslab (by omega : 2 ≤ 32*r+2)
      le_rfl (by omega) le_rfl)).trans (core_lower_translate p _ _ _ _))
  exact (mul_le_mul long short ep.le measureReal_nonneg).trans
    (rect_harris p (axisRectangle_finite ..) (axisRectangle_finite ..)
      (upper_horizontalRect ..) (upper_verticalRect ..) (local_horizontalRect ..) (local_verticalRect ..))

/-- Uniform in the location of the marked site. Only the test at
scale 2r, the width of one gate, is needed to extend the arms. -/
theorem landed_from_one_cross {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) :
    ∃ b : ℝ, 0 < b ∧ ∀ (p : Icc (0:ℝ) 1), p ≤ critical →
    ∀ (r s : ℕ), 0 < r → r ≤ s → 3*s ≤ 34*r →
    ε ≤ (siteLaw p).real (horizontalRect 0 0 (2*r) (2*r)) →
    ∀ x ∈ centralBoard s,
      (siteLaw p).real (cross r (4*r) (4*r)) * b ≤ (siteLaw p).real (landedSides (4*s) x) := by
  obtain ⟨q,qp,rail_est⟩ := rail_lower ep eh
  refine ⟨q^2*q^2,by positivity,?_⟩
  intro p pc r s rp rs reach square x central
  have refl : p ≤ unitInterval.symm p := by
    change (p:ℝ) ≤ 1 - (p:ℝ)
    change (p:ℝ) ≤ 1/2 at pc
    linarith
  have other := square.trans (siteLaw_real_mono_of_increasing refl
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
    (upper_increasing (upper_horizontalRect 0 0 (2*r) (2*r))))
  have lower := mul_le_mul (pow_le_pow_left₀ qp.le (rail_est p r rp square) 2)
    (pow_le_pow_left₀ qp.le (rail_est _ r rp other) 2) (sq_nonneg _) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left lower measureReal_nonneg).trans
  rw [← mul_assoc]
  apply (grow_cross p rp).trans
  rw [← (measurePreserving_shiftConfig p x).measureReal_preimage
    ((cross_reads ..).measurableSet (finite_boxAround 0 _)).nullMeasurableSet]
  exact measureReal_mono (cross_lands rp rs reach central)

/-- The remaining arm comparison concerns one centred lattice event.
Its arms end at the four short gates and need only be controlled before
failure at their own scale. -/
def CenteredComparison (ε : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ s : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, 0 < (p:ℝ) → (p:ℝ) < 1/2 →
    NoEarlier ε p (4*(s/8)+1) →
    a * weight critical alternatingFour 0 s ≤ (siteLaw p).real (cross (s/8) (4*(s/8)) (4*(s/8)))

theorem landed_of_centered {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) (H : CenteredComparison ε) :
    LandedLowerComparison ε := by
  obtain ⟨a,ap,gate⟩ := H
  obtain ⟨b,bp,extend⟩ := landed_from_one_cross ep eh
  refine ⟨a*b,mul_pos ap bp,?_⟩
  filter_upwards [gate,eventually_ge_atTop (32:ℕ)] with s h big
  intro p pp pc earlier x hx
  let r := s/8
  have minor : minority p = p := by
    unfold minority
    apply min_eq_left
    change (p:ℝ) ≤ 1 - (p:ℝ)
    change (p:ℝ) < 1/2 at pc
    linarith
  have square : ε ≤ (siteLaw p).real (horizontalRect 0 0 (2*r) (2*r)) := by
    by_contra! low
    apply earlier (2*r) (by dsimp [r]; omega)
    exact ⟨by dsimp [r]; omega,by rw [minor]; exact low.le⟩
  have mass := h p pp pc (earlier.shrink le_rfl (by omega))
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right mass bp.le).trans (extend p pc.le r s
    (by dsimp [r]; omega) (by dsimp [r]; omega) (by dsimp [r]; omega) square x hx)

#print axioms landed_from_one_cross
#print axioms landed_of_centered
end KiwiLean.R404.Triangular.Nolin.Gates
