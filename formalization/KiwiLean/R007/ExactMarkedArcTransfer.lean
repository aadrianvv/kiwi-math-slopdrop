import KiwiLean.R007.LocalInversion
/-! Full complex-valued two-arc transfer. Unlike a count-only inversion,
this keeps both components of the characteristic of the observables
whose limiting law is requested. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

theorem moving_complex_arc_limit (F:ℕ→ℝ→ℂ)(W:ℝ→ℂ)(s R q:ℕ→ℝ){a C K:ℝ}
    (unif:∀j z,‖F j z‖≤K)(hm:∀j,Measurable (F j))(ap:0<a)(cp:0≤C)
    (sp:∀j,0<s j)(rp:∀j,R j≤Real.pi*s j)(rl:Tendsto R atTop atTop)
    (qp:∀j,0≤q j)(ql:Tendsto (fun j=>2*Real.pi*s j*q j) atTop (𝓝 0))
    (near:∀j z,|z|≤R j→‖F j z‖≤C*exp (-a*z^2))
    (far:∀j z,R j≤|z|→|z|≤Real.pi*s j→‖F j z‖≤q j)
    (pt:∀z,Tendsto (fun j=>F j z) atTop (𝓝 (W z))):
    Tendsto (fun j=>∫z in Ioc (-Real.pi*s j) (Real.pi*s j),F j z) atTop (𝓝 (∫z,W z)):=by
  let A:=fun j=>Ioc (-(R j)) (R j)
  let B:=fun j=>Ioc (-Real.pi*s j) (Real.pi*s j)
  have ab(j):A j⊆B j:=Ioc_subset_Ioc (by linarith only[rp j]) (rp j)
  let L:=fun j=>(A j).indicator (F j)
  have lt:Tendsto (fun j=>∫z,L j z) atTop (𝓝 (∫z,W z)):=by
    apply tendsto_integral_of_dominated_convergence (fun z:ℝ=>C*exp (-a*z^2))
      (fun j=>(hm j).aestronglyMeasurable.indicator measurableSet_Ioc)
      ((integrable_exp_neg_mul_sq ap).const_mul C)
    · intro j;apply ae_of_all;intro z
      by_cases h:z∈A j
      · change ‖(A j).indicator (F j) z‖≤_
        rw [indicator_of_mem h];exact near j z (abs_le.mpr ⟨h.1.le,h.2⟩)
      · change ‖(A j).indicator (F j) z‖≤_
        rw [indicator_of_notMem h,norm_zero];positivity
    · apply ae_of_all;intro z;apply (pt z).congr'
      filter_upwards [rl.eventually (eventually_gt_atTop |z|)] with j h
      exact (indicator_of_mem (show z∈A j from ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩) (F j)).symm
  have int(j):IntegrableOn (F j) (B j):=by
    change Integrable (F j) (volume.restrict (Ioc (-Real.pi*s j) (Real.pi*s j)))
    exact Integrable.of_bound (hm j).aestronglyMeasurable K (ae_of_all _ (unif j))
  have err(j):‖(∫z in B j,F j z) -∫z,L j z‖≤2*Real.pi*s j*q j:=by
    change ‖(∫z in B j,F j z)-∫z,(A j).indicator (F j) z‖≤_
    rw [integral_indicator measurableSet_Ioc,←setIntegral_sdiff measurableSet_Ioc (int j) (ab j)]
    apply (norm_integral_le_integral_norm _).trans
    have hg : IntegrableOn (fun _:ℝ=>q j) (B j):=continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have d:∀ᵐ z ∂volume.restrict ((B j)\(A j)),‖F j z‖≤q j:=by
      apply (ae_restrict_iff' (measurableSet_Ioc.diff measurableSet_Ioc)).mpr;apply Eventually.of_forall
      intro z hz
      have h₁:=hz.1;have h₂:=hz.2
      exact far j z (le_of_not_gt (fun h=>h₂ ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩))
          (abs_le.mpr ⟨by linarith only[h₁.1],h₁.2⟩)
    apply (integral_mono_ae ((int j).mono_set sdiff_subset).norm (hg.mono_set sdiff_subset) d).trans
    rw [setIntegral_const,smul_eq_mul]
    have V:volume.real (B j)=2*Real.pi*s j:=by
      change volume.real (Ioc _ _)=_
      rw[Real.volume_real_Ioc_of_le (by nlinarith only[mul_pos Real.pi_pos (sp j)]:-Real.pi*s j≤Real.pi*s j)]
      ring
    rw [←V];exact mul_le_mul_of_nonneg_right (measureReal_mono sdiff_subset measure_Ioc_lt_top.ne) (qp j)
  have dd:Tendsto (fun j=>(∫z in B j,F j z)-∫z,L j z) atTop (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun j=>norm_nonneg _) err ql)
  simpa only[zero_add,sub_add_cancel] using dd.add lt

#print axioms moving_complex_arc_limit
end KiwiLean.R007.BlockFourier.MacroBridge
