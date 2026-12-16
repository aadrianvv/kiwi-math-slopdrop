import KiwiLean.R398.WiredInversion

/-!
# Transporting the fourth-degree transform error through inversion

Only the vertical line Re s = 1 is needed for the lattice estimate.
The majorant is integrable independently of the domain and scale.
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex MeasureTheory Filter
open scoped Real
noncomputable section

def Accurate (U : Set Site) (e : ℝ) : Prop :=
  ∀ s : ℂ, s.re = 1 → ‖actual U s - transform s‖ ≤ (1 + ‖s‖)^4 * e

def TransformPower (c : ℝ) : Prop :=
  ∃ K R₀ : ℝ, 0 < K ∧ ∀ U : Set Site, Domain U → R₀ ≤ radius U →
    Accurate U (K * radius U ^ (-c))

def majorant (t : ℝ) : ℝ := ‖spectrum 6 (point 1 t)‖ * (1 + ‖point 1 t‖)^4

theorem majorant_nonneg (t : ℝ) : 0 ≤ majorant t := by unfold majorant;positivity

theorem majorant_bound (t : ℝ) (high : 3 ≤ |t|) :
    majorant t * t^2 ≤ 16 * (6:ℕ).factorial := by
  have n : ‖point 1 t‖ ≤ 1 + |t| := by
    simpa [point,norm_mul,Complex.norm_real,Real.norm_eq_abs] using
      norm_add_le (1:ℂ) ((t:ℂ) * I)
  have p := spectrum_bound 6 (z := point 1 t) (by rw [point_im];linarith)
  rw [point_im] at p
  have pp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖point 1 t‖)
    (by linarith : 1+‖point 1 t‖ ≤ 2*|t|) 4
  have u := pow_le_pow_right₀ (by linarith : 1 ≤ |t|) (by decide : 6 ≤ 6+1)
  unfold majorant
  rw [← sq_abs]
  calc
    _ ≤ ‖spectrum 6 (point 1 t)‖ * (2*|t|)^4 * |t|^2 := by gcongr
    _ = 16 * (‖spectrum 6 (point 1 t)‖ * |t|^6) := by ring
    _ ≤ 16 * (6:ℕ).factorial := by
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left u (norm_nonneg _)).trans p)
        (by norm_num)

theorem majorant_integrable : Integrable majorant := by
  have hs : Continuous (fun t => spectrum 6 (point 1 t)) :=
    (spectrum_diffOn 6).continuousOn.comp_continuous (point_cont 1) (fun t => by simp [strip])
  have c : Continuous majorant :=
    hs.norm.mul ((continuous_const.add (point_cont 1).norm).pow _)
  have i : Integrable (fun t => (majorant t : ℂ)) := by
    apply integrable_quadratic (by positivity : (0:ℝ) < 16 * (6:ℕ).factorial) (Complex.continuous_ofReal.comp c)
    intro t ht
    rw [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (majorant_nonneg t)]
    exact majorant_bound _ ht
  have eq : majorant = fun t => ‖(majorant t : ℂ)‖ := by
    ext t
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (majorant_nonneg t)]
  rw [eq]
  exact i.norm

def cost : ℝ := ∫ t : ℝ, majorant t

theorem cost_nonneg : 0 ≤ cost := integral_nonneg majorant_nonneg

theorem transported {U : Set Site} (fin : U.Finite) {e : ℝ} (est : Accurate U e) (x : ℝ) :
    ‖back (siteModel U) x - back (model (spectrum 6)) x‖ ≤
      Real.exp x * e * cost := by
  have i := integrable_phase (model_vertical (spectrum_diffOn 6) spectrum_decay) x
  unfold back vertical
  rw [← integral_sub (site_integrable fin x) i]
  refine (norm_integral_le_integral_norm _).trans ?_
  have step (t : ℝ) :
      ‖phase x (point 1 t) * siteModel U (point 1 t) -
        phase x (point 1 t) * model (spectrum 6) (point 1 t)‖ ≤
      Real.exp x * e * majorant t := by
    rw [siteModel,model,← mul_sub,← mul_sub,norm_mul,norm_mul,norm_phase_point,one_mul,majorant]
    have h := mul_le_mul_of_nonneg_left (est _ (point_re 1 t))
      (mul_nonneg (Real.exp_pos x).le (norm_nonneg (spectrum 6 (point 1 t))))
    linarith only [h]
  rw [cost,← integral_const_mul]
  exact integral_mono ((site_integrable fin x).sub i).norm (majorant_integrable.const_mul _)
    (fun t => step t)

end
end KiwiLean.R398.Arm.Transform
