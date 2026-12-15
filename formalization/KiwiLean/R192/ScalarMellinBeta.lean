module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R192 §3: scalar Mellin and resolvent integrals

Use the increasing map `r ↦ r/(1+r)` from `(0,∞)` onto `(0,1)`
to identify the base integral with Euler's Beta integral. Its
derivative is `(1+r)⁻²`, so the two Beta powers and the Jacobian
leave exactly a single power of `1+r` in the denominator.
The power substitution `u = r^α` yields the Mellin identity.
A separate positive rescaling proves the scalar resolvent formula.

The integrability results explicitly establish convergence and
the nonnegative integral forms can be used with Tonelli. This
module does not perform any matrix or probability argument.
-/

namespace KiwiLean.R192.ScalarMellinBeta

open MeasureTheory Set
open scoped Real

noncomputable section

/-- The unit-interval density for `B(s,1-s)`. -/
def betaDensity (s t : ℝ) : ℝ :=
  t ^ (s - 1) * (1 - t) ^ (-s)

/-- Positive half-line kernel for `B(s,1-s)`. -/
def eulerKernel (s r : ℝ) : ℝ := r ^ (s - 1) / (1 + r)

private def betaChange (r : ℝ) : ℝ := r / (1 + r)

private theorem betaChange_image :
    betaChange '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    have rpos : 0 < r := hr
    have d : 0 < 1 + r := by positivity
    exact ⟨div_pos rpos d, (div_lt_one d).2 (by linarith)⟩
  · intro hy
    have d : 0 < 1 - y := sub_pos.mpr hy.2
    have one_add : 1 + y / (1 - y) = 1 / (1 - y) := by
      field_simp [d.ne']
      ring
    refine ⟨y / (1 - y), div_pos hy.1 d, ?_⟩
    rw [betaChange, one_add]
    field_simp [d.ne']

private theorem betaChange_injective : InjOn betaChange (Ioi (0 : ℝ)) := by
  intro r hr s hs h
  have rd : 0 < 1 + r := by have : 0 < r := hr; positivity
  have sd : 0 < 1 + s := by have : 0 < s := hs; positivity
  have cross := (div_eq_div_iff rd.ne' sd.ne').1 h
  nlinarith

private theorem betaChange_derivative (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt betaChange ((1 + r) ^ 2)⁻¹ (Ioi 0) r := by
  have d : 0 < 1 + r := by have : 0 < r := hr; positivity
  have h := (hasDerivAt_id r).fun_div ((hasDerivAt_id r).const_add 1) d.ne'
  have scalar : (1 * (1 + r) - r * 1) / (1 + r)^2 = ((1 + r)^2)⁻¹ := by
    rw [show 1 * (1 + r) - r * 1 = 1 by ring, one_div]
  change HasDerivWithinAt (fun y : ℝ => y / (1 + y)) ((1 + r)^2)⁻¹ (Ioi 0) r
  apply HasDerivAt.hasDerivWithinAt
  simpa only [id_eq, scalar] using h

private theorem betaKernel_pullback (s r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
    |((1 + r)^2)⁻¹| • betaDensity s (betaChange r) = eulerKernel s r := by
  have rpos : 0 < r := hr
  have d : 0 < 1 + r := by positivity
  have complement : 1 - betaChange r = (1 + r)⁻¹ := by
    unfold betaChange
    field_simp [d.ne']
    ring
  have powers : (1 + r) ^ (s - 1) * (1 + r) ^ (-s) = (1 + r)⁻¹ := by
    rw [← Real.rpow_add d, show (s - 1) + -s = -1 by ring, Real.rpow_neg_one]
  rw [abs_of_nonneg (by positivity), smul_eq_mul, betaDensity, complement, betaChange,
    Real.div_rpow rpos.le d.le, Real.inv_rpow d.le]
  calc
    _ = r ^ (s - 1) / (((1 + r)^2) * ((1 + r) ^ (s - 1) * (1 + r) ^ (-s))) := by
      field_simp [(Real.rpow_pos_of_pos d (s - 1)).ne', (Real.rpow_pos_of_pos d (-s)).ne', d.ne']
    _ = eulerKernel s r := by
      rw [powers, eulerKernel]
      field_simp [d.ne']

private theorem betaDensity_ofReal (s t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (betaDensity s t : ℂ) =
      (t : ℂ) ^ ((s : ℂ) - 1) * (1 - (t : ℂ)) ^ (1 - (s : ℂ) - 1) := by
  have t0 : 0 ≤ t := ht.1.le
  have t1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [betaDensity, Complex.ofReal_mul, Complex.ofReal_cpow t0, Complex.ofReal_cpow t1]
  push_cast
  rw [show (1 : ℂ) - (s : ℂ) - 1 = -(s : ℂ) by ring]

theorem integrableOn_betaDensity {s : ℝ} (positive : 0 < s) (small : s < 1) :
    IntegrableOn (betaDensity s) (Ioo (0 : ℝ) 1) := by
  have converges := Complex.betaIntegral_convergent
    (u := (s : ℂ)) (v := 1 - (s : ℂ)) (by simpa using positive)
    (by simpa [Complex.sub_re] using sub_pos.mpr small)
  have castIntegrable : IntegrableOn (fun t => (betaDensity s t : ℂ)) (Ioc (0 : ℝ) 1) :=
    converges.1.congr_fun (fun t ht => (betaDensity_ofReal s t ht).symm) measurableSet_Ioc
  exact ((IntegrableOn.iff_ofReal (𝕜 := ℂ) (f := betaDensity s)).mpr castIntegrable).mono_set Ioo_subset_Ioc_self

theorem integral_betaDensity {s : ℝ} (positive : 0 < s) (small : s < 1) :
    (∫ t in Ioo (0 : ℝ) 1, betaDensity s t) = Real.pi / Real.sin (Real.pi * s) := by
  have gamma := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (s : ℂ)) (t := 1 - (s : ℂ)) (by simpa using positive)
    (by simpa [Complex.sub_re] using sub_pos.mpr small)
  rw [show (s : ℂ) + (1 - (s : ℂ)) = 1 by ring, Complex.Gamma_one, one_mul,
    Complex.Gamma_mul_Gamma_one_sub] at gamma
  apply Complex.ofReal_injective
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  calc
    _ = Complex.betaIntegral (s : ℂ) (1 - (s : ℂ)) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_fun measurableSet_Ioc (betaDensity_ofReal s)
    _ = _ := by rw [← gamma, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul]

theorem integrableOn_eulerKernel {s : ℝ} (positive : 0 < s) (small : s < 1) :
    IntegrableOn (eulerKernel s) (Ioi (0 : ℝ)) := by
  have pull := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    betaChange_derivative betaChange_injective (betaDensity s)
  rw [betaChange_image] at pull
  exact (pull.1 (integrableOn_betaDensity positive small)).congr_fun
    (fun r hr => betaKernel_pullback s r hr) measurableSet_Ioi

theorem integral_eulerKernel {s : ℝ} (positive : 0 < s) (small : s < 1) :
    (∫ r in Ioi (0 : ℝ), eulerKernel s r) = Real.pi / Real.sin (Real.pi * s) := by
  have pull := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    betaChange_derivative betaChange_injective (betaDensity s)
  rw [betaChange_image, integral_betaDensity positive small] at pull
  rw [pull]
  exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => (betaKernel_pullback s r hr).symm)

/-- The R192 Mellin integrand. The evaluation holds for every
`0 < β < α`, so in particular for the manuscript's `α ≤ 1`. -/
def mellinKernel (α β r : ℝ) : ℝ := r ^ (β - 1) / (1 + r ^ α)

private theorem powerKernel_pullback (α β r : ℝ) (αpos : 0 < α) (hr : r ∈ Ioi (0 : ℝ)) :
    r ^ (α - 1) * eulerKernel (β / α) (r ^ α) = mellinKernel α β r := by
  have rpos : 0 < r := hr
  have exponent : (α - 1) + α * (β / α - 1) = β - 1 := by
    field_simp [αpos.ne']
    ring
  rw [eulerKernel, mellinKernel, ← Real.rpow_mul rpos.le, ← mul_div_assoc,
    ← Real.rpow_add rpos, exponent]

theorem integrableOn_mellinKernel {α β : ℝ} (βpos : 0 < β) (βlt : β < α) :
    IntegrableOn (mellinKernel α β) (Ioi (0 : ℝ)) := by
  have αpos : 0 < α := βpos.trans βlt
  have quotientPos : 0 < β / α := div_pos βpos αpos
  have quotientLt : β / α < 1 := (div_lt_one αpos).2 βlt
  have pull := (integrableOn_Ioi_comp_rpow_iff' (eulerKernel (β / α)) αpos.ne').2
    (integrableOn_eulerKernel quotientPos quotientLt)
  exact pull.congr_fun (fun r hr => powerKernel_pullback α β r αpos hr) measurableSet_Ioi

theorem integral_mellinKernel {α β : ℝ} (βpos : 0 < β) (βlt : β < α) :
    (∫ r in Ioi (0 : ℝ), mellinKernel α β r) =
      Real.pi / (α * Real.sin (Real.pi * (β / α))) := by
  have αpos : 0 < α := βpos.trans βlt
  have quotientPos : 0 < β / α := div_pos βpos αpos
  have quotientLt : β / α < 1 := (div_lt_one αpos).2 βlt
  have substitution : α * (∫ r in Ioi (0 : ℝ), mellinKernel α β r) =
      ∫ r in Ioi (0 : ℝ), eulerKernel (β / α) r := by
    rw [← integral_const_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi ?_).trans
      (integral_comp_rpow_Ioi_of_pos (g := eulerKernel (β / α)) αpos)
    intro r hr
    change α * mellinKernel α β r = (α * r ^ (α - 1)) • eulerKernel (β / α) (r ^ α)
    rw [smul_eq_mul, mul_assoc, powerKernel_pullback α β r αpos hr]
  calc
    _ = (∫ r in Ioi (0 : ℝ), eulerKernel (β / α) r) / α := by
      apply (eq_div_iff αpos.ne').2
      simpa only [mul_comm] using substitution
    _ = _ := by
      rw [integral_eulerKernel quotientPos quotientLt, div_div, mul_comm]

/-- The actual scalar resolvent (g_r(x)) in the manuscript. -/
def scalarResolvent (r x : ℝ) : ℝ := x / (x + r * (1 - x))

private theorem resolventKernel_pullback (β x r : ℝ) (xpos : 0 < x) (xlt : x < 1)
    (hr : r ∈ Ioi (0 : ℝ)) :
    r ^ (β - 1) * scalarResolvent r x =
      ((1 - x) / x) ^ (1 - β) * eulerKernel β (((1 - x) / x) * r) := by
  let c := (1 - x) / x
  have cpos : 0 < c := div_pos (sub_pos.mpr xlt) xpos
  have rpos : 0 < r := hr
  have denominator : x + r * (1 - x) = x * (1 + c * r) := by
    dsimp [c]
    field_simp [xpos.ne']
  have roots : c ^ (1 - β) * c ^ (β - 1) = 1 := by
    rw [← Real.rpow_add cpos, show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero]
  change _ = c ^ (1 - β) * eulerKernel β (c * r)
  have fraction : x / (x * (1 + c * r)) = 1 / (1 + c * r) := by
    have nz : 1 + c * r ≠ 0 := (by positivity : 0 < 1 + c * r).ne'
    field_simp [xpos.ne', nz]
  rw [scalarResolvent, denominator, fraction, eulerKernel, Real.mul_rpow cpos.le rpos.le,
    mul_one_div, mul_div_assoc' (c ^ (1 - β)), ← mul_assoc, roots, one_mul]

theorem integrableOn_resolventKernel {β x : ℝ} (βpos : 0 < β) (βlt : β < 1)
    (xpos : 0 < x) (xlt : x < 1) :
    IntegrableOn (fun r => r ^ (β - 1) * scalarResolvent r x) (Ioi (0 : ℝ)) := by
  let c := (1 - x) / x
  have cpos : 0 < c := div_pos (sub_pos.mpr xlt) xpos
  have rescaled := (integrableOn_Ioi_comp_mul_left_iff (eulerKernel β) 0 cpos).2
    (by simpa using integrableOn_eulerKernel βpos βlt)
  have scaled : IntegrableOn (fun r => c ^ (1 - β) * eulerKernel β (c * r)) (Ioi (0 : ℝ)) :=
    rescaled.const_mul (c ^ (1 - β))
  exact scaled.congr_fun (fun r hr => (resolventKernel_pullback β x r xpos xlt hr).symm) measurableSet_Ioi

theorem integral_resolventKernel {β x : ℝ} (βpos : 0 < β) (βlt : β < 1)
    (xpos : 0 < x) (xlt : x < 1) :
    (∫ r in Ioi (0 : ℝ), r ^ (β - 1) * scalarResolvent r x) =
      (x / (1 - x)) ^ β * (Real.pi / Real.sin (Real.pi * β)) := by
  let c := (1 - x) / x
  have cpos : 0 < c := div_pos (sub_pos.mpr xlt) xpos
  have exponent : c ^ (1 - β) * c⁻¹ = (x / (1 - x)) ^ β := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add cpos,
      show (1 - β) + -1 = -β by ring, Real.rpow_neg_eq_inv_rpow]
    change (((1 - x) / x)⁻¹) ^ β = _
    rw [inv_div]
  calc
    _ = ∫ r in Ioi (0 : ℝ), c ^ (1 - β) * eulerKernel β (c * r) :=
      setIntegral_congr_fun measurableSet_Ioi (fun r hr => resolventKernel_pullback β x r xpos xlt hr)
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ cpos, mul_zero, smul_eq_mul,
        ← mul_assoc, exponent, integral_eulerKernel βpos βlt]

/-- The actual R192 scalar representation (proof lines 123–127). -/
theorem scalar_resolvent_representation {β x : ℝ} (βpos : 0 < β) (βlt : β < 1)
    (xpos : 0 < x) (xlt : x < 1) :
    (x / (1 - x)) ^ β =
      (Real.sin (Real.pi * β) / Real.pi) *
        (∫ r in Ioi (0 : ℝ), r ^ (β - 1) * scalarResolvent r x) := by
  have angle0 : 0 < Real.pi * β := mul_pos Real.pi_pos βpos
  have anglePi : Real.pi * β < Real.pi := mul_lt_iff_lt_one_right Real.pi_pos |>.2 βlt
  have sine := Real.sin_pos_of_pos_of_lt_pi angle0 anglePi
  rw [integral_resolventKernel βpos βlt xpos xlt]
  field_simp [Real.pi_ne_zero, sine.ne']

/-- The exact scalar factor in Eq. (6), before taking the power
indexed by the dimension. -/
theorem normalized_mellin_factor {α β : ℝ} (βpos : 0 < β) (βlt : β < α) :
    (Real.sin (Real.pi * β) / Real.pi) *
      (∫ r in Ioi (0 : ℝ), mellinKernel α β r) =
        Real.sin (Real.pi * β) / (α * Real.sin (Real.pi * (β / α))) := by
  rw [integral_mellinKernel βpos βlt, ← mul_div_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- Nonnegative-measure form of the same Mellin identity. This
does not replace the finite scalar integral by a totalized
Bochner integral outside its proved range. -/
theorem lintegral_mellinKernel {α β : ℝ} (βpos : 0 < β) (βlt : β < α) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (mellinKernel α β r)) =
      ENNReal.ofReal (Real.pi / (α * Real.sin (Real.pi * (β / α)))) := by
  have nonnegative : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] mellinKernel α β :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
      have : 0 < r := hr
      unfold mellinKernel
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_mellinKernel βpos βlt) nonnegative,
    integral_mellinKernel βpos βlt]

/-- Nonnegative-measure form of the resolvent substitution. -/
theorem lintegral_resolventKernel {β x : ℝ} (βpos : 0 < β) (βlt : β < 1)
    (xpos : 0 < x) (xlt : x < 1) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (β - 1) * scalarResolvent r x)) =
      ENNReal.ofReal ((x / (1 - x)) ^ β * (Real.pi / Real.sin (Real.pi * β))) := by
  have nonnegative : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun r => r ^ (β - 1) * scalarResolvent r x) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
      have : 0 < r := hr
      have : 0 < 1 - x := sub_pos.mpr xlt
      unfold scalarResolvent
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_resolventKernel βpos βlt xpos xlt) nonnegative, integral_resolventKernel βpos βlt xpos xlt]

end

end KiwiLean.R192.ScalarMellinBeta
