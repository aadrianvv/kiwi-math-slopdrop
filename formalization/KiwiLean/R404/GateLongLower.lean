import KiwiLean.R404.GateLocalLower

/-! Extend the four prescribed gates to long arms in a small physical
window, using the strip estimates for both colours. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm RectPivotal ArmMenger

private theorem rail_from_window {q : ℝ} {h : ℕ} (hp : 0 < h) {p : Icc (0:ℝ) 1}
    (win : StripWindow p q h) : q^(2*32+1) * q^(2*2+1) ≤ (siteLaw p).real (rail h) := by
  let l := 2*(h:ℤ)
  have hor := win.horizontal hp l (-h) (w:=32*h) (h:=2*h) (j:=32)
    (by omega) (by omega) (by omega) le_rfl
  have ver := win.vertical hp l (-h) (w:=2*h) (h:=2*h) (j:=2)
    (by omega) (by omega) (by omega) le_rfl
  exact (mul_le_mul hor ver (pow_nonneg win.pos.le _) measureReal_nonneg).trans
    (rect_harris p (axisRectangle_finite ..) (axisRectangle_finite ..)
      (upper_horizontalRect ..) (upper_verticalRect ..) (local_horizontalRect ..) (local_verticalRect ..))

theorem local_long_lower {D : ℝ → Set Site} {B d M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (env : Pivotal.CriticalEnvelope M H) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ h : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 →
      (1/2-(p:ℝ)) * (h:ℝ)^(3/4:ℝ) ≤ b →
      a ≤ (siteLaw p).real (cross h (34*h) (34*h)) * (h:ℝ)^(5/4:ℝ) := by
  obtain ⟨a,b,ap,bp,law⟩ := local_lower disks papers dp sharp env
  obtain ⟨e,q,ep,qp,windows⟩ := local_windows disks papers env
  let L : ℝ := (804:ℝ)^(3/4:ℝ)
  let c := q^(2*32+1) * q^(2*2+1)
  have cp : 0 < c := by unfold c; positivity
  have lp : 0 < L := by unfold L; positivity
  refine ⟨a*(c^2*c^2),min b (e/L),by positivity,lt_min bp (div_pos ep lp),?_⟩
  filter_upwards [law,eventually_gt_atTop 0] with h base hp p pc dose
  have bound : (1/2-(p:ℝ)) * ((804*h:ℕ):ℝ)^(3/4:ℝ) ≤ e := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 804) (Nat.cast_nonneg _),mul_left_comm]
    exact (mul_comm _ _).trans_le ((le_div_iff₀ lp).mp (dose.trans (min_le_right _ _)))
  obtain ⟨white,black⟩ := windows (804*h) h (by omega) le_rfl p pc bound
  have rails := mul_le_mul (pow_le_pow_left₀ cp.le (rail_from_window hp white) 2)
    (pow_le_pow_left₀ cp.le (rail_from_window hp black) 2) (sq_nonneg _) (sq_nonneg _)
  have small := base p pc (dose.trans (min_le_left _ _))
  apply (mul_le_mul small rails (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (ap.le.trans small)).trans
  rw [mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (grow_cross p hp) (by positivity)

#print axioms local_long_lower
end KiwiLean.R404.Triangular.Nolin.Gates
