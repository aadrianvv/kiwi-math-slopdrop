import KiwiLean.S0002.RoundProjectionEnergy
import KiwiLean.S0002.FirstFrame

namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set Finset Pullback Jacobi
open scoped Interval Topology InnerProductSpace
/-- For *each actual near-round-energy loop* an orthonormal reference circle
is selected from the three sampled values of its integrated first ellipse.
No plane is supplied as a hypothesis. -/
theorem round_loop_near_true_circle (c : RoundSpeedLoop E3) {d : ℝ} (hd : 0≤d) (hsmall : d≤1/100)
    (exc : (5/12:ℝ)*period^2*(c.speed^2-1)≤d^2) :
    ∃ (e₁ e₂ : E3),‖e₁‖=1 ∧ ‖e₂‖=1 ∧ ⟪e₁,e₂⟫_ℝ=0 ∧
      ‖ellipseCoef₁ c-e₁‖≤d ∧ ‖ellipseCoef₂ c-e₂‖≤15*d ∧
      ∀t∈Icc (0:ℝ) period, ‖c.curve t-(cos t • e₁+sin t • e₂)‖≤17*d := by
  let A := ellipseCoef₁ c
  let B := ellipseCoef₂ c
  have P : 0<period := by positivity
  have sup (t : ℝ) (ht : t∈Icc 0 period) : ‖c.curve t-ellipse c t‖≤d :=
    (sq_le_sq₀ (norm_nonneg _) hd).mp ((round_loop_uniform c ht).trans exc)
  have samples (t : ℝ) (ht : t∈Icc 0 period) : |‖ellipse c t‖-1|≤d := by
    have H := abs_norm_sub_norm_le (ellipse c t) (c.curve t)
    rw [c.unit,norm_sub_rev] at H
    exact H.trans (sup t ht)
  have a : |‖A‖-1|≤d := by simpa [ellipse,A] using samples 0 ⟨le_rfl,P.le⟩
  have b : |‖B‖-1|≤d := by
    have ht : π/2∈Icc (0:ℝ) period := ⟨by positivity,by dsimp [period];linarith [pi_pos]⟩
    simpa [ellipse,B] using samples (π/2) ht
  have bnd : |‖(Real.sqrt 2)⁻¹ • (A+B)‖-1|≤d := by
    have ht : π/4∈Icc (0:ℝ) period := ⟨by positivity,by dsimp [period];linarith [pi_pos]⟩
    have r : Real.sqrt 2/2=(Real.sqrt 2)⁻¹ := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    simpa [ellipse,A,B,Real.cos_pi_div_four,Real.sin_pi_div_four,r,smul_add] using samples (π/4) ht
  obtain ⟨e₁,e₂,h1,h2,ho,aa,bb⟩ := first_frame_of_three_points A B hd hsmall a b bnd
  refine ⟨e₁,e₂,h1,h2,ho,aa,bb,?_⟩
  intro t ht
  have diff : ellipse c t-(cos t • e₁+sin t • e₂)=cos t • (A-e₁)+sin t • (B-e₂) := by
    dsimp [ellipse,A,B];rw [smul_sub,smul_sub];abel
  have e := norm_add_le (cos t • (A-e₁)) (sin t • (B-e₂))
  rw [←diff,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at e
  have ac := mul_le_mul (abs_cos_le_one t) aa (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have bc := mul_le_mul (abs_sin_le_one t) bb (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have T := dist_triangle (c.curve t) (ellipse c t) (cos t • e₁+sin t • e₂)
  simp only [dist_eq_norm] at T
  linarith only [T,sup t ht,e,ac,bc]

#print axioms round_loop_near_true_circle

#print axioms round_parseval_data
#print axioms round_loop_H1
end
end KiwiLean.S0002.Spectral
