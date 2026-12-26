import KiwiLean.R406.Phase
import KiwiLean.R406.Harnack

/-! The derivative of the individual phase in logarithmic coordinates
is a positive even kernel. The tail mass is itself an individual phase. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

def phaseDen (t : ℝ) := exp t + exp (-t) - 2 * cos α

def phaseDensity (t : ℝ) := (sin α / (2 * π)) / phaseDen t

lemma phaseDen_le (t : ℝ) : (1 - cos α) * (exp t + exp (-t)) ≤ phaseDen t := by
  have H := add_le_add (add_one_le_exp t) (add_one_le_exp (-t))
  unfold phaseDen
  nlinarith [α_cos]

lemma phaseDen_pos (t : ℝ) : 0 < phaseDen t :=
  (mul_pos (sub_pos.mpr α_cos_lt) (add_pos (exp_pos _) (exp_pos _))).trans_le
    (phaseDen_le _)

lemma phaseDensity_pos (t : ℝ) : 0 < phaseDensity t :=
  div_pos (div_pos α_sin (by positivity)) (phaseDen_pos _)

lemma phaseDensity_even (t : ℝ) : phaseDensity (-t) = phaseDensity t := by
  simp only [phaseDensity,phaseDen,neg_neg,add_comm (exp (-t)) (exp t)]

lemma phaseDensity_shift (u : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, phaseDensity (t-u) ≤ C * phaseDensity t := by
  let L := exp u + exp (-u)
  have lp : 0 < L := add_pos (exp_pos _) (exp_pos _)
  have cp := sub_pos.mpr α_cos_lt
  refine ⟨L/(1-cos α), div_pos lp cp, fun t => ?_⟩
  have T : phaseDen t ≤ L * (exp (t-u) + exp (-(t-u))) := by
    have U : exp u ≤ L := le_add_of_nonneg_right (exp_pos _).le
    have V : exp (-u) ≤ L := le_add_of_nonneg_left (exp_pos _).le
    have A := mul_le_mul_of_nonneg_right U (exp_pos (t-u)).le
    have B := mul_le_mul_of_nonneg_right V (exp_pos (-(t-u))).le
    rw [←exp_add,show u+(t-u) = t by ring] at A
    rw [←exp_add,show -u + -(t-u) = -t by ring] at B
    unfold phaseDen
    linarith [α_cos]
  have D : phaseDen t ≤ L/(1-cos α) * phaseDen (t-u) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ cp]
    linarith [mul_le_mul_of_nonneg_right T cp.le,
      mul_le_mul_of_nonneg_left (phaseDen_le (t-u)) lp.le]
  unfold phaseDensity
  rw [←mul_div_assoc,div_le_div_iff₀ (phaseDen_pos _) (phaseDen_pos _)]
  linarith [mul_le_mul_of_nonneg_left D (div_pos α_sin (show 0 < 2*π by positivity)).le]

lemma phaseDensity_deriv (t : ℝ) :
    HasDerivAt (fun x => -phase (exp (-x)) / (2*π)) (phaseDensity t) t := by
  have H := (((hasDerivAt_phase (exp (-t))).comp t (hasDerivAt_neg' t).exp).neg).div_const
    (2 * π)
  have D : 1 - 2 * cos α * exp (-t) + exp (-t) ^ 2 = phaseDen t * exp (-t) := by
    unfold phaseDen
    rw [exp_neg]
    field_simp
    ring
  rw [D] at H
  convert H using 1
  · rfl
  unfold phaseDensity
  have dt := phaseDen_pos t
  field_simp

lemma phaseDensity_tail_limit :
    Tendsto (fun x => -phase (exp (-x)) / (2*π)) atTop (𝓝 0) := by
  have L := (continuous_phase.continuousAt.tendsto.comp
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).neg.div_const (2*π)
  simpa [Function.comp_def,phase_zero] using L

lemma phaseDensity_tail (s : ℝ) :
    (∫ t in Ioi s, phaseDensity t) = phase (exp (-s)) / (2*π) := by
  simpa [neg_div] using integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := s) (fun t _ => phaseDensity_deriv t) (fun t _ => (phaseDensity_pos t).le)
    phaseDensity_tail_limit

lemma arctan_ratio : arctan (cos α / sin α) = π/2 - α := by
  rw [show cos α / sin α = tan (π/2 - α) by rw [tan_pi_div_two_sub,tan_eq_sin_div_cos,inv_div]]
  exact arctan_tan (by linarith [α_lt,pi_pos]) (by linarith [α_pos])

lemma phaseDensity_mass : (∫ t, phaseDensity t) = 3/10 := by
  have H : AECover (volume : Measure ℝ) atBot Ioi :=
    ⟨ae_of_all _ (fun t => eventually_lt_atBot t),fun _ => measurableSet_Ioi⟩
  apply H.integral_eq_of_tendsto_of_nonneg_ae _ (ae_of_all _ fun t => (phaseDensity_pos t).le)
  · intro s
    exact integrableOn_Ioi_deriv_of_nonneg' (fun t _ => phaseDensity_deriv t)
      (fun t _ => (phaseDensity_pos t).le) phaseDensity_tail_limit
  simp only [phaseDensity_tail,phase,arctan_ratio]
  have A : Tendsto (fun s : ℝ => (exp (-s) - cos α) / sin α) atBot atTop := by
    apply Tendsto.atTop_div_const α_sin
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  have L := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp A).add_const
    (π/2 - α)
  have U := L.div_const (2*π)
  rw [show (π/2 + (π/2 - α)) / (2*π) = 3/10 by unfold α; field_simp; ring] at U
  exact U

lemma phaseDensity_kernel : PhaseKernel phaseDensity := by
  have H : Integrable phaseDensity := by
    by_contra e
    have := phaseDensity_mass
    rw [integral_undef e] at this
    norm_num at this
  refine ⟨phaseDensity_pos,?_,phaseDensity_even,H,phaseDensity_mass,phaseDensity_shift⟩
  apply continuous_const.div _ (fun t => (phaseDen_pos t).ne')
  unfold phaseDen
  fun_prop

end KiwiLean.R406
