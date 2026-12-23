import KiwiLean.S0002.AntiperiodicGap

/-! Explicit L¹-versus-energy estimates on the actual one-period
interval. These use only the integral of a nonnegative variance, with
no a priori bound on the pointwise angular velocity. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set
open scoped Interval Topology

theorem integral_sq_le_period (f : ℝ→ℝ) (i : IntervalIntegrable f volume 0 period)
    (j : IntervalIntegrable (fun t ↦ f t^2) volume 0 period) :
    (∫ t in (0:ℝ)..period,f t)^2≤period*(∫ t in (0:ℝ)..period,f t^2) := by
  let L := ∫ t in (0:ℝ)..period,f t
  let M := L/period
  have P : 0<period := by positivity
  have non : 0≤ ∫ t in (0:ℝ)..period, (f t-M)^2 :=
    intervalIntegral.integral_nonneg P.le (fun _ _ ↦ sq_nonneg _)
  have ex (t : ℝ) : (f t-M)^2=f t^2-2*M*f t+M^2 := by ring
  simp_rw [ex] at non
  rw [intervalIntegral.integral_add (j.sub (i.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub j (i.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at non
  change 0 ≤ _ - 2*M*L + period*M^2 at non
  have identity : period*M=L := by dsimp [M]; field_simp [P.ne']
  change L^2≤_
  rw [←identity] at non ⊢
  nlinarith only [mul_nonneg P.le non]

theorem two_integral_sq (f g : ℝ→ℝ) (fi : IntervalIntegrable f volume 0 period)
    (gi : IntervalIntegrable g volume 0 period) (fj : IntervalIntegrable (fun t ↦ f t^2) volume 0 period)
    (gj : IntervalIntegrable (fun t ↦ g t^2) volume 0 period) :
    ((∫ t in (0:ℝ)..period,f t)+(∫ t in (0:ℝ)..period,g t))^2≤
      2*period*((∫ t in (0:ℝ)..period,f t^2)+(∫ t in (0:ℝ)..period,g t^2)) := by
  have F := integral_sq_le_period f fi fj
  have G := integral_sq_le_period g gi gj
  nlinarith only [F,G,sq_nonneg ((∫ t in (0:ℝ)..period,f t)-(∫ t in (0:ℝ)..period,g t))]

#print axioms integral_sq_le_period
#print axioms two_integral_sq
end
end KiwiLean.S0002.Spectral
