import KiwiLean.R007.TerminalMoments
import KiwiLean.R404.ReservoirTaylorRemainder
/-! Centered, unbounded geometric factors at their exact variance, with
an explicit uniform cubic error throughout the positive success range. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory

def geoMean (p:unitInterval) : ℝ := (1-(p:ℝ))/(p:ℝ)
def geoVar (p:unitInterval) : ℝ := (1-(p:ℝ))/(p:ℝ)^2
def centeredGeo (p:unitInterval) (n:ℕ) : ℝ := (n:ℝ)-geoMean p

theorem geoP_pos (p:unitInterval) (hp:p≠0) : 0<(p:ℝ) :=
  lt_of_le_of_ne p.property.1 (by intro h; apply hp; apply Subtype.ext; exact h.symm)

theorem geoMean_nonneg (p:unitInterval) : 0≤geoMean p :=
  div_nonneg (sub_nonneg.mpr p.property.2) p.property.1

theorem centeredGeo_integ (p:unitInterval) (hp:p≠0) :
    Integrable (centeredGeo p) (geometricMeasure p) := by
  have H : Integrable (fun n:ℕ=>(n:ℝ)) (geometricMeasure p) := by
    simpa using geom_integrable_pow p hp 1
  exact H.sub (integrable_const _)

theorem centeredGeo_zero (p:unitInterval) (hp:p≠0) :
    (∫ n,centeredGeo p n ∂geometricMeasure p)=0 := by
  have H : Integrable (fun n:ℕ=>(n:ℝ)) (geometricMeasure p) := by
    simpa using geom_integrable_pow p hp 1
  unfold centeredGeo; rw [integral_sub H (integrable_const _),geom_mean p hp]
  simp [geoMean]

private theorem centered_sq_le (x m:ℝ) (hx:0≤x) (hm:0≤m) :
    (x-m)^2≤x^2+m^2 := by nlinarith [mul_nonneg hx hm]

theorem centeredGeo_square_integ (p:unitInterval) (hp:p≠0) :
    Integrable (fun n=>(centeredGeo p n)^2) (geometricMeasure p) := by
  have H := (geom_integrable_pow p hp 2).add (integrable_const ((geoMean p)^2))
  refine H.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ (fun n=>?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact centered_sq_le _ _ (Nat.cast_nonneg n) (geoMean_nonneg p)

private theorem centered_abs_cube_le (x m:ℝ) (hx:0≤x) (hm:0≤m) :
    |x-m|^3≤x^3+m^3 := by
  rcases le_total m x with A|A
  · rw [abs_of_nonneg (sub_nonneg.mpr A)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr A) (sub_le_self x hm) 3).trans
      (le_add_of_nonneg_right (pow_nonneg hm _))
  · rw [abs_of_nonpos (sub_nonpos.mpr A),neg_sub]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr A) (sub_le_self m hx) 3).trans
      (le_add_of_nonneg_left (pow_nonneg hx _))

theorem centeredGeo_cube_integ (p:unitInterval) (hp:p≠0) :
    Integrable (fun n=>|centeredGeo p n|^3) (geometricMeasure p) := by
  have H := (geom_integrable_pow p hp 3).add (integrable_const ((geoMean p)^3))
  refine H.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ (fun n=>?_))
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact centered_abs_cube_le _ _ (Nat.cast_nonneg n) (geoMean_nonneg p)

theorem centeredGeo_absolute_third (p:unitInterval) (hp:p≠0) :
    (∫ n,|centeredGeo p n|^3 ∂geometricMeasure p) ≤ 7/(p:ℝ)^3 := by
  have H := (geom_integrable_pow p hp 3).add (integrable_const ((geoMean p)^3))
  have C := integral_mono (centeredGeo_cube_integ p hp) H
    (fun n=>centered_abs_cube_le _ _ (Nat.cast_nonneg n) (geoMean_nonneg p))
  change _ ≤ ∫ n:ℕ, (n:ℝ)^3+(geoMean p)^3 ∂geometricMeasure p at C
  rw [integral_add (geom_integrable_pow p hp 3) (integrable_const _),
    integral_const,probReal_univ,one_smul,geom_cube p hp] at C
  refine C.trans ?_
  have h := geoP_pos p hp
  have h' := p.property.2
  have hz : 0 ≤ 1 - (p:ℝ) := sub_nonneg.mpr h'
  have hu : 1 - (p:ℝ) ≤ 1 := by linarith
  have ht : 6-6*(p:ℝ)+(p:ℝ)^2 ≤ 6 := by nlinarith [mul_nonneg h.le hz]
  have ha := mul_le_mul_of_nonneg_left ht hz
  have hb : (1-(p:ℝ))^3≤1 := (pow_le_one₀ hz hu)
  dsimp [geoMean]
  rw [div_pow,←add_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [ha,hb,hu]) (pow_nonneg h.le _)

def geoCF (p:unitInterval) (u:ℝ) : ℂ :=
  ∫ n, phase (u*centeredGeo p n) ∂geometricMeasure p

theorem geoCF_norm (p:unitInterval) (u:ℝ) : ‖geoCF p u‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp

/-- Not an assumed CLT: the genuine geometric characteristic function
has its exact quadratic coefficient and a uniform cubic remainder. -/
theorem geometric_gaussian_factor (p:unitInterval) (hp:p≠0) (u:ℝ) :
    ‖geoCF p u - ((1-u^2/2*geoVar p:ℝ):ℂ)‖ ≤ (4+Real.exp 1)*|u|^3*(7/(p:ℝ)^3) := by
  have H := KiwiLean.R404.centeredCharacteristic_second_order (μ:=geometricMeasure p)
    (X:=centeredGeo p) u (measurable_of_countable _) (centeredGeo_integ p hp)
    (centeredGeo_square_integ p hp) (centeredGeo_cube_integ p hp) (centeredGeo_zero p hp)
  have V : (∫ k,centeredGeo p k^2 ∂geometricMeasure p) = geoVar p := geom_centered_variance p hp
  rw [V] at H
  exact H.trans (mul_le_mul_of_nonneg_left (centeredGeo_absolute_third p hp) (by positivity))

#print axioms centeredGeo_absolute_third
#print axioms geometric_gaussian_factor
end KiwiLean.R007.BlockFourier
