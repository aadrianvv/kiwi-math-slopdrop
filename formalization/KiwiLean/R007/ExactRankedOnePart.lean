import KiwiLean.R007.ExactPooledCoefficientCount
import KiwiLean.R007.NormalizerFormula
import KiwiLean.R007.GraphicalConjugateEquivalents

/-! The exact pooled original Boltzmann numerator turns into the two
literal uniform partition probabilities, with the original integer-size
normalizer, exact fugacity, removal of pooling, and even-size graphical
comparison. The remaining analytic input is stated precisely. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Real Switch SideCLT BlockFourier
open scoped ENNReal Topology

theorem original_fugacity_tendsto :
    Tendsto (fun n:ℕ => (originalTilt n:ℝ)) atTop (𝓝 1) := by
  have H : Tendsto (fun n:ℕ => (-1:ℝ)/temperature n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop temperature_large
  simpa only [originalTilt, boltzTilt, Real.exp_zero, Function.comp_def] using
    (Real.continuous_exp.continuousAt.tendsto.comp H)

theorem true_temperature_power (n:ℕ)(np:0<n)(θ:ℝ):
    (n:ℝ)^(θ/2)=continuumArea b^(θ/2)*(temperature n)^θ:=by
  rw [←temperature_size n np, Real.mul_rpow (sq_nonneg _) continuum_area_at_center_pos.le]
  rw [←Real.rpow_two, ←Real.rpow_mul (temperature_pos n).le]
  rw [show (2:ℝ)*(θ/2)=θ by ring, mul_comm]

theorem genuine_pooled_to_uniform (θ c:ℝ)
    (H:Tendsto (fun n=>(temperature n)^θ*originalScale n*
        ((boltzLaw (originalTilt n)).real (allCuts n (fun _=>0))+(boltzLaw (originalTilt n)).real (allCuts (n+1) (fun _=>0)))) atTop (𝓝 ((2*c)*normalizerPrice))) :
    Tendsto (fun n:ℕ => (n:ℝ)^(θ/2)/total n *
      ((good n+(originalTilt n:ℝ)*good (n+1))/(1+(originalTilt n:ℝ)))) atTop
      (𝓝 (continuumArea b^(θ/2)*c)) := by
  have N : 0 < normalizerPrice := SideCLT.normalizer_pos
  have qlim := original_fugacity_tendsto
  have D := original_exact_size_price.mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add qlim)
  have dn : normalizerPrice*(1+1)≠0 := by positivity
  have E := H.div D dn
  have L : (2*c)*normalizerPrice/(normalizerPrice*(1+1))=c := by
    field_simp [N.ne']; ring
  rw [L] at E
  have F := E.const_mul (continuumArea b^(θ/2))
  apply F.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have P : 0 < originalScale n := scale_pos_of_integer n
  have A : 0 < (boltzLaw (originalTilt n)).real (atArea n) := by
    rw [actual_area_count]
    exact div_pos (mul_pos (total_pos n) (pow_pos (originalTilt n).property.1 _))
       (KiwiLean.R007.normalizer_pos _)
  have Q : 0 < 1+(originalTilt n:ℝ) := by linarith [(originalTilt n).property.1]
  rw [true_temperature_power n hn]
  have C := literal_pooled_coefficient (originalTilt n) n
  change ((boltzLaw (originalTilt n)).real (allCuts n (fun _=>0))+(boltzLaw (originalTilt n)).real (allCuts (n+1) (fun _=>0))) /
      ((boltzLaw (originalTilt n)).real (atArea n)*(1+(originalTilt n:ℝ))) = _ at C
  rw [show (continuumArea b^(θ/2)*(temperature n)^θ/total n)*
      ((good n+(originalTilt n:ℝ)*good (n+1))/(1+(originalTilt n:ℝ))) =
      continuumArea b^(θ/2)*(temperature n)^θ*
      (((good n+(originalTilt n:ℝ)*good (n+1))/(1+(originalTilt n:ℝ)))/total n) by ring, ← C]
  simp only [Pi.div_apply]
  field_simp [P.ne',A.ne',Q.ne']

theorem genuine_pooled_to_first_two (θ c:ℝ)
    (H:Tendsto (fun n=>(temperature n)^θ*originalScale n*
        ((boltzLaw (originalTilt n)).real (allCuts n (fun _=>0))+(boltzLaw (originalTilt n)).real (allCuts (n+1) (fun _=>0)))) atTop (𝓝 ((2*c)*normalizerPrice))) :
    Tendsto (fun n:ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop
        (𝓝 (continuumArea b^(θ/2)*c)) ∧
    Tendsto (fun n:ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop
        (𝓝 (continuumArea b^(θ/2)*c)) := by
  have E := conjugate_unpool (θ/2) (continuumArea b^(θ/2)*c)
    (fun n => (originalTilt n:ℝ)) (fun n => (originalTilt n).property.1.le)
    (genuine_pooled_to_uniform θ c H)
  exact ⟨E,(graphical_even_iff_conjugate_all _ _).mpr E⟩

theorem positive_ranked_first_two (θ c:ℝ) (cp:0<c)
    (H:Tendsto (fun n=>(temperature n)^θ*originalScale n*
        ((boltzLaw (originalTilt n)).real (allCuts n (fun _=>0))+
          (boltzLaw (originalTilt n)).real (allCuts (n+1) (fun _=>0)))) atTop
        (𝓝 ((2*c)*normalizerPrice))) :
    ∃ C:ℝ, 0<C ∧
       Tendsto (fun n:ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 C) ∧
       Tendsto (fun n:ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 C) :=
  ⟨_, mul_pos (Real.rpow_pos_of_pos continuum_area_at_center_pos _) cp,
    genuine_pooled_to_first_two θ c H⟩

#print axioms genuine_pooled_to_first_two
#print axioms positive_ranked_first_two
end KiwiLean.R007.PartitionSmooth
