import KiwiLean.S0002.UnrestrictedVariation

/-! Spectral control of the explicit first Fourier ellipse, not a lemma
assuming the comparison function has already been localized. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set Jacobi
open scoped Interval Topology

def firstPair (f : ℝ→ℝ) : Amplitude := (cosine f 1/π,sine f 1/π)
def firstMode (f : ℝ→ℝ) := harmonic 1 (firstPair f)
def firstRemainder (f : ℝ→ℝ) (t : ℝ) := f t-firstMode f t

lemma first_parity (a : Amplitude) : Function.Antiperiodic (harmonic 1 a) π := by
  intro t
  simp [harmonic,cos_add_pi,sin_add_pi];ring

private lemma harmonic_moments (a : Amplitude) :
    cosine (harmonic 1 a) 1=π*a.1 ∧ sine (harmonic 1 a) 1=π*a.2 := by
  constructor
  · have H := harmonic_pairing (m:=1) (n:=1) (by decide) (by decide) (1,0) a
    simpa [cosine,harmonic,dot] using H
  · have H := harmonic_pairing (m:=1) (n:=1) (by decide) (by decide) (0,1) a
    simpa [sine,harmonic,dot] using H

private lemma first_mode_moments (f : ℝ→ℝ) :
    cosine (firstMode f) 1=cosine f 1 ∧ sine (firstMode f) 1=sine f 1 := by
  obtain ⟨a,b⟩ := harmonic_moments (firstPair f)
  constructor
  · rw [firstMode,a,firstPair];dsimp;field_simp [Real.pi_ne_zero]
  · rw [firstMode,b,firstPair];dsimp;field_simp [Real.pi_ne_zero]

private lemma remainder_low (f : ℝ→ℝ) (h : AbsolutelyContinuousOnInterval f 0 period)
    (anti : Function.Antiperiodic f π) :
    ∀ n : ℤ, |(n:ℝ)| < 2 → coeff (firstRemainder f) n=0 := by
  have P : ContDiff ℝ 1 (firstMode f) := by unfold firstMode harmonic;fun_prop
  have ac : AbsolutelyContinuousOnInterval (firstRemainder f) 0 period :=
    h.sub P.contDiffOn.absolutelyContinuousOnInterval
  have ao : Function.Antiperiodic (firstRemainder f) π := by
    intro x;dsimp [firstRemainder,firstMode];rw [anti,first_parity];ring
  have cos_sub : cosine (firstRemainder f) 1=0 := by
    have H (t : ℝ) : cos ((1:ℤ)*t)*firstRemainder f t=
        cos ((1:ℤ)*t)*f t-cos ((1:ℤ)*t)*firstMode f t := by unfold firstRemainder;ring
    unfold cosine;simp_rw [H]
    rw [intervalIntegral.integral_sub
      (h.continuousOn.intervalIntegrable.continuousOn_mul (by fun_prop))
      (P.continuous.intervalIntegrable 0 period |>.continuousOn_mul (by fun_prop))]
    exact sub_eq_zero.mpr (first_mode_moments f).1.symm
  have sin_sub : sine (firstRemainder f) 1=0 := by
    have H (t : ℝ) : sin ((1:ℤ)*t)*firstRemainder f t=
        sin ((1:ℤ)*t)*f t-sin ((1:ℤ)*t)*firstMode f t := by unfold firstRemainder;ring
    unfold sine;simp_rw [H]
    rw [intervalIntegral.integral_sub
      (h.continuousOn.intervalIntegrable.continuousOn_mul (by fun_prop))
      (P.continuous.intervalIntegrable 0 period |>.continuousOn_mul (by fun_prop))]
    exact sub_eq_zero.mpr (first_mode_moments f).2.symm
  intro n hn
  obtain ⟨L,U⟩ := abs_lt.mp hn
  have hL : -2<n := by exact_mod_cast L
  have hU : n<2 := by exact_mod_cast U
  rcases (show n=(-1) ∨ n=0 ∨ n=1 by omega) with rfl|rfl|rfl
  · rw [coeff_pair ac.continuousOn.intervalIntegrable]
    have c := cos_sub;have s := sin_sub
    simp only [cosine,sine,Int.cast_one,one_mul] at c s
    simp [cosine,sine,c,s]
  · rw [coeff_pair ac.continuousOn.intervalIntegrable]
    simp [cosine,sine,antiperiodic_mean ac ao]
  · rw [coeff_pair ac.continuousOn.intervalIntegrable,cos_sub,sin_sub];simp

/-- The gap is for the explicit L² projection, not a presumed zero coefficient
cutoff of the input. The right side will be the round energy excess after
the exact null-mode change of variables. -/
theorem first_remainder_coercivity (f : ℝ→ℝ) (h : AbsolutelyContinuousOnInterval f 0 period)
    (h' : MemLp (deriv f) 2 dμ) (anti : Function.Antiperiodic f π) :
    let z := firstRemainder f
    (∫ x in (0:ℝ)..period,(deriv z x)^2)+(∫ x in (0:ℝ)..period,z x^2) ≤
      (5/3:ℝ)*((∫ x in (0:ℝ)..period,(deriv z x)^2)-(∫ x in (0:ℝ)..period,z x^2)) := by
  let p := firstMode f
  let z := firstRemainder f
  have pc : ContDiff ℝ 1 p := by unfold p firstMode harmonic;fun_prop
  have pd (t : ℝ) : HasDerivAt p (harmonic 1 (derivative 1 (firstPair f)) t) t := harmonic_derivative _ _ _
  let pv := harmonic 1 (derivative 1 (firstPair f))
  have pvc : ContDiff ℝ 1 pv := by unfold pv harmonic;fun_prop
  have za : AbsolutelyContinuousOnInterval z 0 period := h.sub pc.contDiffOn.absolutelyContinuousOnInterval
  have zo : Function.Antiperiodic z π := by
    intro x;dsimp [z,firstRemainder,firstMode];rw [anti,first_parity];ring
  have ed : deriv z =ᵐ[dμ] (fun x ↦ deriv f x-pv x) := by
    change ∀ᵐ x ∂volume.restrict (Ioc 0 period),deriv z x=deriv f x-pv x
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h.ae_differentiableAt] with x hx hx'
    have hmem : x∈uIcc 0 period := by rw [uIcc_of_le (by positivity)];exact ⟨hx'.1.le,hx'.2⟩
    exact ((hx hmem).hasDerivAt.sub (pd x)).deriv
  have d2 : MemLp (deriv z) 2 dμ := (h'.sub (hL2_of_ac pvc.contDiffOn.absolutelyContinuousOnInterval)).ae_eq ed.symm
  exact high_mode_coercivity za d2 (by simpa [period] using zo.periodic_two_mul 0) (remainder_low f h anti)

#print axioms first_remainder_coercivity
end
end KiwiLean.S0002.Spectral
