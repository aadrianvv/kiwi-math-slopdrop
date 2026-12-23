import KiwiLean.S0002.FirstModeGap
import KiwiLean.S0002.FullReducedVariation
import KiwiLean.S0002.AntipodalSup

/-! Spectral control of the explicit first Fourier ellipse, not a lemma
assuming the comparison function has already been localized. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set Jacobi
open scoped Interval Topology

private theorem action_zero (y v : ℝ→ℝ) (yi : MemLp y 2 dμ) (vi : MemLp v 2 dμ) :
    action (fun _ ↦ 0) y v = ((∫ t in (0:ℝ)..period,v t^2)-(∫ t in (0:ℝ)..period,y t^2))/2 := by
  have P : 0≤period := by positivity
  have A := (intervalIntegrable_iff_integrableOn_Ioc_of_le P).mpr vi.integrable_sq
  have B := (intervalIntegrable_iff_integrableOn_Ioc_of_le P).mpr yi.integrable_sq
  unfold action
  simp only [zero_mul,add_zero,intervalIntegral.integral_div,intervalIntegral.integral_sub A B]

/-- The actual L² first harmonic projection localizes the whole curve:
no vanishing Fourier coefficients are assumed of the input. -/
theorem first_ellipse_controls_round_excess (f : ℝ→ℝ) (h : AbsolutelyContinuousOnInterval f 0 period)
    (h' : MemLp (deriv f) 2 dμ) (anti : Function.Antiperiodic f π) :
    let z := firstRemainder f
    (∫ x in (0:ℝ)..period,(deriv z x)^2)+(∫ x in (0:ℝ)..period,z x^2) ≤
      (5/3:ℝ)*((∫ x in (0:ℝ)..period,(deriv f x)^2)-(∫ x in (0:ℝ)..period,f x^2)) := by
  let a := firstPair f
  let p := firstMode f
  let z := firstRemainder f
  let pv := harmonic 1 (derivative 1 a)
  have pc : ContDiff ℝ 1 p := by unfold p firstMode harmonic;fun_prop
  have pvc : ContDiff ℝ 1 pv := by unfold pv harmonic;fun_prop
  have pd (t : ℝ) : HasDerivAt p (pv t) t := harmonic_derivative _ _ _
  have P := pc.contDiffOn.absolutelyContinuousOnInterval (a:=0) (b:=period)
  have V := pvc.contDiffOn.absolutelyContinuousOnInterval (a:=0) (b:=period)
  have op (t : ℝ) : deriv pv t=0-p t := by
    change deriv (harmonic 1 (derivative 1 a)) t=0-harmonic 1 a t
    rw [(harmonic_derivative _ _ _).deriv];simp [derivative,harmonic];ring
  have po := first_parity a
  have vo := first_parity (derivative 1 a)
  have zo : Function.Antiperiodic z π := by
    intro x;dsimp [z,firstRemainder,firstMode];rw [anti,first_parity];ring
  have za : AbsolutelyContinuousOnInterval z 0 period := h.sub P
  have ed : deriv z =ᵐ[dμ] (fun x ↦ deriv f x-pv x) := by
    change ∀ᵐ x ∂volume.restrict (Ioc 0 period),deriv z x=deriv f x-pv x
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h.ae_differentiableAt] with x hx hx'
    have hmem : x∈uIcc 0 period := by rw [uIcc_of_le (by positivity)];exact ⟨hx'.1.le,hx'.2⟩
    exact ((hx hmem).hasDerivAt.sub (pd x)).deriv
  have z2 : MemLp (deriv z) 2 dμ := (h'.sub (hL2_of_ac V)).ae_eq ed.symm
  have idn := normal_shift_identity (fun _ ↦ 0) p pv continuous_const pc.continuous pvc.continuous V op
    (by simpa [period] using vo.periodic_two_mul 0) z za z2
    (by simpa [period] using zo.periodic_two_mul 0)
  have rewrite0 : action (fun _ ↦ 0) (fun x ↦ p x+z x) (fun x ↦ pv x+deriv z x)=
        action (fun _ ↦ 0) f (deriv f) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (by positivity)]
    filter_upwards [ed] with x hx
    rw [hx];dsimp [z,firstRemainder,p];ring
  have zeroP : action (fun _ ↦ 0) p pv=0 := by
    rw [action_zero _ _ (hL2_of_ac P) (hL2_of_ac V)]
    have A := harmonic_pairing (m:=1) (n:=1) (by decide) (by decide) a a
    have B := harmonic_pairing (m:=1) (n:=1) (by decide) (by decide) (derivative 1 a) (derivative 1 a)
    simp only [ite_eq_left rfl] at A B
    change ((∫ t in (0:ℝ)..2*π,(harmonic 1 (derivative 1 a) t)^2)-
        (∫ t in (0:ℝ)..2*π,(harmonic 1 a t)^2))/2=0
    simp only [sq,A,B,derivative,dot,Nat.cast_one,one_mul];ring
  rw [rewrite0,action_zero _ _ (hL2_of_ac h) h',zeroP,zero_add] at idn
  have w := first_remainder_coercivity f h h' anti
  linarith

#print axioms first_ellipse_controls_round_excess
end
end KiwiLean.S0002.Spectral
