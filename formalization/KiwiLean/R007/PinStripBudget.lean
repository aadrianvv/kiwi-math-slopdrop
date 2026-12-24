import KiwiLean.R007.EndpointIndicator
import KiwiLean.P4a.PerronAsymptotic
import Mathlib.Probability.Distributions.Gaussian.Real
/-! The two strip-indicator L² norms save an entire power of Gaussian pin mass in the spectral error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace Topology

theorem gaussian_pin_linear : ∃ c : ℝ,0<c ∧ ∀ e∈Ioc (0:ℝ) 1,
    c*e ≤ (gaussianReal 0 (1/2)).real (Icc 0 e) := by
  let f := gaussianPDFReal 0 (1/2)
  have cv : Continuous f := by dsimp [f];fun_prop
  obtain ⟨x,_,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) cv.continuousOn
  refine ⟨f x,gaussianPDFReal_pos 0 _ x (by norm_num),?_⟩
  intro e he
  have h := setIntegral_ge_of_const_le_real (μ:=volume) (s:=Icc 0 e) measurableSet_Icc measure_Icc_lt_top.ne
    (fun z hz => m ⟨hz.1,hz.2.trans he.2⟩) (integrable_gaussianPDFReal 0 (1/2)).integrableOn
  rw [volume_real_Icc_of_le he.1.le,sub_zero] at h
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1/2:ℝ≥0)≠0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc (fun y _ => gaussianPDFReal_nonneg 0 (1/2) y))]
  exact h

theorem endpoint_strip_norm {S : Type} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    {A : Set S} (ha : MeasurableSet A) : ‖endpointIndicator ν ha‖^2=ν.real A := by
  rw [←real_inner_self_eq_norm_sq]
  exact (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ha ha).trans (by rw [inter_self])

theorem perron_strip_price {S : Type} [MeasurableSpace S] {ν : Measure S}
    {T : ℝ → Perron.Op ν} {θ δ K p t : ℝ} {a b f g : Perron.V ν}
    (ha : Perron.Asymptotic T θ δ K f g) (ht : 0<t) (hp : 0<p)
    (x : ‖a‖^2≤p) (y : ‖b‖^2≤p) :
    |(⟪a,Perron.rescaled T θ t b⟫-⟪g,b⟫*⟪a,f⟫)/p^2|≤K*exp (-δ*t)/p := by
  have xy : ‖a‖*‖b‖≤p := by nlinarith only [x,y,sq_nonneg (‖a‖-‖b‖)]
  have E : ⟪a,Perron.rank f g b⟫=⟪g,b⟫*⟪a,f⟫ := by simp [Perron.rank,real_inner_smul_right]
  rw [abs_div,abs_of_pos (sq_pos_of_pos hp),←E,←inner_sub_right]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp).2
  have h := (abs_real_inner_le_norm a (Perron.rescaled T θ t b-Perron.rank f g b)).trans
    (mul_le_mul_of_nonneg_left (ha.approx t ht b) (norm_nonneg a))
  have z := mul_le_mul_of_nonneg_right xy (mul_nonneg ha.bound.le (exp_pos (-δ*t)).le)
  have z' : |⟪a,Perron.rescaled T θ t b-Perron.rank f g b⟫|≤p*(K*exp (-δ*t)) := h.trans (by nlinarith only [z])
  nlinarith only [mul_le_mul_of_nonneg_right z' hp.le]
#print axioms gaussian_pin_linear
#print axioms endpoint_strip_norm
#print axioms perron_strip_price
end KiwiLean.R007.Gaussian
