import KiwiLean.R007.BlockInversion
import KiwiLean.R404.ReservoirGaussianLimit
/-! Change variables in *exact* lattice inversion on a moving lattice
and measure the non-central arc by its width times the supremum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open KiwiLean.R404 (latticePhase norm_latticePhase shellCharacteristic angleMeasure lattice_inversion)

def atomIntegrand (μ:Measure ℕ) (n:ℕ) (θ:ℝ) : ℂ :=
  (∫ k,latticePhase θ k ∂μ) * latticePhase (-θ) n

private theorem absMassSummable (μ:Measure ℕ) [IsFiniteMeasure μ] :
    Summable fun k:ℕ=>|μ.real {k}| := by
  simp only [abs_of_nonneg measureReal_nonneg]
  apply ENNReal.summable_toReal
  exact ne_of_lt ((tsum_meas_le_meas_iUnion_of_disjoint μ
    (As := fun k:ℕ=>({k}:Set ℕ)) (fun k=>measurableSet_singleton k)
    (fun i j h=>by simpa using h)).trans_lt (measure_lt_top _ _))

theorem atomIntegrand_continuous (μ:Measure ℕ) [IsFiniteMeasure μ] (n:ℕ) :
    Continuous (atomIntegrand μ n) := by
  unfold atomIntegrand
  simp_rw [←characteristic_eq_integral]
  exact (KiwiLean.R404.continuous_shellCharacteristic (absMassSummable μ)).mul
    ((KiwiLean.R404.continuous_latticePhase n).comp continuous_neg)

@[simp] theorem atomIntegrand_norm (μ:Measure ℕ) (n:ℕ) (θ:ℝ) :
    ‖atomIntegrand μ n θ‖ = ‖∫ k,latticePhase θ k ∂μ‖ := by
  simp [atomIntegrand]

theorem scaled_atom_integral (μ:Measure ℕ) [IsFiniteMeasure μ] (n:ℕ) {s:ℝ} (hs:0<s) :
    (2*Real.pi)*(s*μ.real {n}) =
      ∫ z in Ioc (-Real.pi*s) (Real.pi*s), (atomIntegrand μ n (z/s)).re := by
  let F := atomIntegrand μ n
  have inv := lattice_inversion (absMassSummable μ) n
  simp_rw [characteristic_eq_integral] at inv
  change ((μ.real {n}:ℝ):ℂ) = (∫ θ,F θ ∂angleMeasure) / ((2*Real.pi:ℝ):ℂ) at inv
  rw [angleMeasure, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
    -Real.pi≤Real.pi)] at inv
  have hz : (∫ z in (-Real.pi*s)..(Real.pi*s), F (z/s)) =
      (s:ℂ) * ∫ z in (-Real.pi)..Real.pi, F z := by
    rw [intervalIntegral.integral_comp_div F hs.ne', Complex.real_smul,
      mul_div_cancel_right₀ _ hs.ne', mul_div_cancel_right₀ _ hs.ne']
  have hv : (∫ z in (-Real.pi*s)..(Real.pi*s), F (z/s)) =
      (((2*Real.pi)*(s*μ.real {n}):ℝ):ℂ) := by
    rw [hz]; have q : ((2*Real.pi:ℝ):ℂ)≠0 := by exact_mod_cast (show 2*Real.pi≠0 by positivity)
    have h := (eq_div_iff q).mp inv
    push_cast at h ⊢
    calc
      _ = (s:ℂ)*((μ.real {n}:ℂ)*(2*Real.pi)) := by rw [h]
      _ = _ := by ring
  have hi : IntegrableOn (fun z=>F (z/s)) (Ioc (-Real.pi*s) (Real.pi*s)) :=
    ((atomIntegrand_continuous μ n).comp (continuous_id.div_const s)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos] : -Real.pi*s≤Real.pi*s)] at hv
  have h := congrArg Complex.re hv
  exact h.symm.trans (integral_re hi).symm

/-- An abstract local limit only requires the actual central
characteristic function and two global arc inequalities. Exact integer
inversion, movement of the near arc, and vanishing far mass are proved. -/
theorem local_at_profile (μ:ℕ→Measure ℕ) [∀k,IsProbabilityMeasure (μ k)]
    (n:ℕ→ℕ) (s R q:ℕ→ℝ) (W:ℝ→ℝ) {a:ℝ} (ha:0<a)
    (hs:∀k,0<s k) (_hR:∀k,0<R k) (hsR:∀k,R k≤Real.pi*s k)
    (hdiv:Tendsto R atTop atTop) (hq:∀k,0≤q k)
    (htail:Tendsto (fun k=>(2*Real.pi*s k)*q k) atTop (𝓝 0))
    (hnear:∀k z,|z|≤R k→ ‖atomIntegrand (μ k) (n k) (z/s k)‖≤Real.exp (-a*z^2))
    (hfar:∀k z, R k≤|z|→|z|≤Real.pi*s k→ ‖atomIntegrand (μ k) (n k) (z/s k)‖≤q k)
    (hpoint:∀z,Tendsto (fun k=>(atomIntegrand (μ k) (n k) (z/s k)).re) atTop
      (𝓝 (W z))) :
    Tendsto (fun k=>s k*(μ k).real {n k}) atTop (𝓝 ((∫ z,W z)/(2*Real.pi))) := by
  let A (k:ℕ) := Ioc (-(R k)) (R k)
  let B (k:ℕ) := Ioc (-Real.pi*s k) (Real.pi*s k)
  let F (k:ℕ) (z:ℝ) := (atomIntegrand (μ k) (n k) (z/s k)).re
  let S (k:ℕ) := (A k).indicator (F k)
  have fcont k : Continuous (F k) := Complex.continuous_re.comp
    ((atomIntegrand_continuous ..).comp (continuous_id.div_const (s k)))
  have hb (k) : A k ⊆ B k := Ioc_subset_Ioc (by linarith [hsR k]) (hsR k)
  have hS : Tendsto (fun k=>∫ z,S k z) atTop (𝓝 (∫ z,W z)) := tendsto_integral_of_dominated_convergence (fun z:ℝ=>Real.exp (-a*z^2))
    (fun k=>(fcont k).measurable.aestronglyMeasurable.indicator measurableSet_Ioc)
    (integrable_exp_neg_mul_sq ha) (fun k=>ae_of_all _ (fun z=>by
      by_cases hz:z∈A k
      · change ‖(A k).indicator (F k) z‖≤_
        rw [Set.indicator_of_mem hz,Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hnear k z (abs_le.mpr ⟨le_of_lt hz.1,hz.2⟩))
      · change ‖(A k).indicator (F k) z‖≤_
        rw [Set.indicator_of_notMem hz,norm_zero]
        exact (Real.exp_pos _).le))
    (ae_of_all _ (fun z=>by
      refine (hpoint z).congr' ?_
      filter_upwards [hdiv.eventually (eventually_gt_atTop |z|)] with k hk
      have hh := abs_lt.mp hk
      exact (Set.indicator_of_mem (show z∈A k from ⟨hh.1,hh.2.le⟩) (F k)).symm))
  have err k : |(2*Real.pi)*(s k*(μ k).real {n k}) - ∫ z,S k z| ≤ (2*Real.pi*s k)*q k := by
    have HI : IntegrableOn (F k) (B k) := (fcont k).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hfB : IntegrableOn (F k) (B k\A k) := HI.mono_set sdiff_subset
    have hg : IntegrableOn (fun _:ℝ=>q k) (B k) := continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hid := setIntegral_sdiff measurableSet_Ioc HI (hb k)
    rw [scaled_atom_integral _ _ (hs k)]
    change |(∫ z in B k,F k z)-∫ z,(A k).indicator (F k) z|≤_
    rw [integral_indicator measurableSet_Ioc,←hid,←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbound : ∀ᵐ z ∂volume.restrict (B k\A k), ‖F k z‖≤q k := by
      apply (ae_restrict_iff' (measurableSet_Ioc.diff measurableSet_Ioc)).mpr
      exact Eventually.of_forall fun z hz => by
        have h1 := hz.1
        have h2 := hz.2
        have h3 : R k≤|z| := le_of_not_gt (fun h=>h2 ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩)
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hfar k z h3 (abs_le.mpr ⟨by linarith only [h1.1],h1.2⟩))
    refine (integral_mono_ae hfB.norm (hg.mono_set sdiff_subset) hbound).trans ?_
    have HM := measureReal_mono (μ:=(volume:Measure ℝ)) (sdiff_subset : B k\A k ⊆ B k) (by exact measure_Ioc_lt_top.ne)
    rw [setIntegral_const,smul_eq_mul]
    have V : volume.real (B k)=2*Real.pi*s k := by
      change volume.real (Ioc (-Real.pi*s k) (Real.pi*s k)) = _
      rw [Real.volume_real_Ioc_of_le (by nlinarith [mul_pos Real.pi_pos (hs k)] : -Real.pi*s k≤Real.pi*s k)]
      ring
    rw [←V];exact mul_le_mul_of_nonneg_right HM (hq k)
  have diff : Tendsto (fun k=>(2*Real.pi)*(s k*(μ k).real {n k}) - ∫ z,S k z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]; exact squeeze_zero (fun k=>abs_nonneg _) err htail
  have T := (diff.add hS).div_const (2*Real.pi)
  have hπ : 2*Real.pi≠0 := by positivity
  simpa only [zero_add,sub_add_cancel,mul_div_cancel_left₀ _ hπ] using T

theorem local_at_central_target (μ:ℕ→Measure ℕ) [∀k,IsProbabilityMeasure (μ k)]
    (n:ℕ→ℕ) (s R q:ℕ→ℝ) {a:ℝ} (ha:0<a)
    (hs:∀k,0<s k) (_hR:∀k,0<R k) (hsR:∀k,R k≤Real.pi*s k)
    (hdiv:Tendsto R atTop atTop) (hq:∀k,0≤q k)
    (htail:Tendsto (fun k=>(2*Real.pi*s k)*q k) atTop (𝓝 0))
    (hnear:∀k z,|z|≤R k→ ‖atomIntegrand (μ k) (n k) (z/s k)‖≤Real.exp (-a*z^2))
    (hfar:∀k z, R k≤|z|→|z|≤Real.pi*s k→ ‖atomIntegrand (μ k) (n k) (z/s k)‖≤q k)
    (hpoint:∀z,Tendsto (fun k=>(atomIntegrand (μ k) (n k) (z/s k)).re) atTop
      (𝓝 (Real.exp (-(1/2:ℝ)*z^2)))) :
    Tendsto (fun k=>s k*(μ k).real {n k}) atTop (𝓝 (Real.sqrt (2*Real.pi)/(2*Real.pi))) := by
  have H := local_at_profile μ n s R q (fun z=>Real.exp (-(1/2:ℝ)*z^2)) ha hs _hR hsR hdiv hq htail hnear hfar hpoint
  rw [integral_gaussian] at H
  simpa only [show Real.pi/(1/2:ℝ)=2*Real.pi by ring] using H

#print axioms scaled_atom_integral
#print axioms local_at_central_target
end KiwiLean.R007.BlockFourier
