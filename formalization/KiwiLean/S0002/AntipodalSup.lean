import KiwiLean.S0002.AntiperiodicGap

/-! Spectral control of the explicit first Fourier ellipse, not a lemma
assuming the comparison function has already been localized. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set
open scoped Interval Topology

/-- Uniform control by the actual Dirichlet energy; use the antipodal
time-shift instead of invoking a Sobolev embedding theorem. -/
theorem antipodal_sup (f : ℝ→ℝ) (h : AbsolutelyContinuousOnInterval f 0 period)
    (h' : MemLp (deriv f) 2 dμ) (anti : Function.Antiperiodic f π)
    {t : ℝ} (ht : t∈Icc 0 period) :
    4*(f t)^2 ≤ period*(∫ x in (0:ℝ)..period,(deriv f x)^2) := by
  let L := ∫ x in (0:ℝ)..period, |deriv f x|
  let M := L/period
  have P : 0<period := by positivity
  have absI : IntervalIntegrable (fun x ↦ |deriv f x|) volume 0 period := h.intervalIntegrable_deriv.norm
  have sqI : IntervalIntegrable (fun x ↦ (deriv f x)^2) volume 0 period :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le P.le).mpr h'.integrable_sq
  have inc {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤period) : |f b-f a|≤L := by
    have H := h.mono (show uIcc a b⊆uIcc 0 period by rw [uIcc_of_le hab,uIcc_of_le P.le];exact Icc_subset_Icc ha hb)
    rw [←H.integral_deriv_eq_sub]
    apply (intervalIntegral.norm_integral_le_integral_norm (f:=deriv f) (μ:=volume) hab).trans
    exact intervalIntegral.integral_mono_interval ha hab hb (.of_forall fun x ↦ abs_nonneg _) absI
  have T : |2*f t|≤L := by
    by_cases C : t≤π
    · have a := inc ht.1 (show t≤t+π by linarith [pi_pos]) (show t+π≤period by dsimp [period];linarith)
      rw [anti t,show -f t-f t= -(2*f t) by ring,abs_neg] at a
      exact a
    · have a := inc (show 0≤t-π by linarith) (show t-π≤t by linarith [pi_pos]) ht.2
      have E : f (t-π)= -f t := by
        have e := anti (t-π); rw [sub_add_cancel] at e; linarith
      rw [E,show f t- -f t=2*f t by ring] at a; exact a
  have non : 0≤ ∫ x in (0:ℝ)..period, (|deriv f x|-M)^2 :=
    intervalIntegral.integral_nonneg P.le (fun _ _ ↦ sq_nonneg _)
  have ex (x : ℝ) : (|deriv f x|-M)^2=(deriv f x)^2-2*M*|deriv f x|+M^2 := by
    rw [sub_sq,sq_abs];ring
  simp_rw [ex] at non
  rw [intervalIntegral.integral_add (sqI.sub (absI.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub sqI (absI.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at non
  change 0 ≤ _ - 2*M*L + period*M^2 at non
  have identity : period*M=L := by dsimp [M]; field_simp [P.ne']
  have LB : L^2≤period*(∫ x in (0:ℝ)..period,(deriv f x)^2) := by
    rw [← identity] at non
    have n := mul_nonneg P.le non
    calc
      _ = (period*M)^2 := by rw [identity]
      _ ≤ _ := by nlinarith only [n]
  have z := mul_self_le_mul_self (abs_nonneg _) T
  rw [←sq, sq_abs] at z
  nlinarith

#print axioms antipodal_sup
end
end KiwiLean.S0002.Spectral
