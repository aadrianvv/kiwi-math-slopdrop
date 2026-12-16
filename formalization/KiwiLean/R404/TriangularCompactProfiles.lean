import KiwiLean.R404.TriangularCardinalityProfiles
import KiwiLean.R404.TriangularVolumeDensity
import KiwiLean.R404.TriangularWindowDyadic
import KiwiLean.R404.TriangularPublishedFiniteTail
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! R404 §5: compact scaling profiles with exact cardinality
normalizations, the self-similarity identity, and smoothness of F₀
away from the critical parameter. Every unproved spatial/Fourier
input is in the single explicit percolation hypothesis below. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff CompactlySupported

namespace KiwiLean.R404.Triangular

def JointSpatialFourierInputs : Prop :=
  ∀ (lam : ℝ) (P : Bool → NearCriticalSpatialPath lam), ∃ (A B c : ℝ),
    0 ≤ A ∧ 0 ≤ B ∧ 0 < c ∧
    (∀ s, ∀ᶠ R : ℝ in atTop, FiniteRadiusPowerInputs ((P s).p R) A B c) ∧
    (∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K) ∧
    ∀ s, HasWindowShellEstimates (P s)

theorem jointWindowInputs_of_spatial_fourier (h : JointSpatialFourierInputs) : JointWindowInputs := by
  intro lam P
  obtain ⟨A,B,c,hA,hB,hc,hTail,hGood,hFourier⟩ := h lam P
  exact ⟨_,spatialFiniteTailBound_of_published_inputs P hA hB hc hTail,hGood,
    fun s _a _b ha _hab => hasWindowEq10_of_shellEstimates ha (P s) (hFourier s)⟩

private theorem profile_ray_value {f : ℝ → ℝ → ℝ}
    (h : ∀ lam (P : NearCriticalSpatialPath lam), WindowPathLimit P (f lam))
    {v : ℝ} (hv : 0 < v) (s : ℝ) :
    f (s*v^parameterExponent) 1 = v^(1+sizeExponent) * f s v := by
  rw [nearCritical_profile_rescaling h s hv,← mul_assoc,← Real.rpow_add hv,add_neg_cancel,Real.rpow_zero,one_mul]

theorem nearCritical_parameter_profile_smooth_off_zero {f : ℝ → ℝ → ℝ}
    (hf : ∀ lam, ContDiffOn ℝ ∞ (f lam) (Ioi 0))
    (h : ∀ lam (P : NearCriticalSpatialPath lam), WindowPathLimit P (f lam))
    {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun x => f x 1) x := by
  have inv_pow {y : ℝ} (hy : 0 < y) : (y^(1/parameterExponent))^parameterExponent = y := by
    rw [← Real.rpow_mul hy.le,div_mul_cancel₀ _ (by norm_num [parameterExponent_eq]),Real.rpow_one]
  by_cases hp : 0 < x
  · let v (y : ℝ) := y^(1/parameterExponent)
    have hv : 0 < v x := Real.rpow_pos_of_pos hp _
    have hc : ContDiffAt ℝ ∞ v x := Real.contDiffAt_rpow_const_of_ne hx
    have H := (hc.rpow_const_of_ne (p := 1+sizeExponent) hv.ne').mul
      (((hf 1).contDiffAt (isOpen_Ioi.mem_nhds hv)).comp x hc)
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.eventually_mem hp] with y hy
    change f y 1 = v y^(1+sizeExponent) * f 1 (v y)
    simpa only [v,inv_pow hy,one_mul] using profile_ray_value h (Real.rpow_pos_of_pos hy (1/parameterExponent)) 1
  · have hn : x < 0 := lt_of_le_of_ne (not_lt.mp hp) hx
    let v (y : ℝ) := (-y)^(1/parameterExponent)
    have hv : 0 < v x := Real.rpow_pos_of_pos (neg_pos.mpr hn) _
    have hc : ContDiffAt ℝ ∞ v x := contDiffAt_id.neg.rpow_const_of_ne (neg_ne_zero.mpr hx)
    have H := (hc.rpow_const_of_ne (p := 1+sizeExponent) hv.ne').mul
      (((hf (-1)).contDiffAt (isOpen_Ioi.mem_nhds hv)).comp x hc)
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.eventually_mem hn] with y hy
    change f y 1 = v y^(1+sizeExponent) * f (-1) (v y)
    have hn' : 0 < -y := neg_pos.mpr hy
    simpa only [v,inv_pow hn',neg_mul,one_mul,neg_neg] using
      profile_ray_value h (Real.rpow_pos_of_pos hn' (1/parameterExponent)) (-1)

theorem nearCritical_path_density_of_profile (h : JointWindowInputs) {lam : ℝ}
    (P : NearCriticalSpatialPath lam) {f : ℝ → ℝ} (hf : WindowPathLimit P f) :
    (positiveVolumeDensity f).Regular ∧
    ∀ g : C_c(PositiveScaledVolume,ℝ), Tendsto (fun R : ℝ =>
      ∫ v, g v ∂finiteClusterPositiveVolumeMeasure (P.p R) R) atTop
      (𝓝 (∫ v, g v ∂positiveVolumeDensity f)) := by
  let pair (_ : Bool) := P
  obtain ⟨B,hTail,hGood,hEq⟩ := h lam pair
  obtain ⟨f',_,_,hReg,hV,lim⟩ := nearCritical_positive_density_eq11 pair hTail hGood hEq
  have H (x : PositiveScaledVolume) : f x.val = f' x.val := by
    have hx : 0 < x.val := x.property
    have ha : 0 < x.val/2 := half_pos hx
    have hab : x.val/2 < x.val+1 := by linarith
    have hv : x.val ∈ Icc (x.val/2) (x.val+1) := ⟨by linarith,(lt_add_one _).le⟩
    simpa only [iteratedDeriv_zero] using tendsto_nhds_unique
      ((hf 0 ha hab).tendsto_at hv) ((lim false 0 ha hab).tendsto_at hv)
  have eq : positiveVolumeDensity f = positiveVolumeDensity f' := by
    unfold positiveVolumeDensity
    exact withDensity_congr_ae (Eventually.of_forall fun x => congrArg ENNReal.ofReal (H x))
  rw [eq]
  exact ⟨hReg,hV false⟩

/-- All conclusions of §5, including the actual smooth densities
and the compact-window form of (2) and exact formula (3). Strict
positivity, the critical normalization, and the weighted extension
of the compact convergence are separate steps. -/
theorem nearCritical_compact_cardinality_profiles (h : JointSpatialFourierInputs) :
    ∃ (f : ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ),
      (∀ lam, ContDiffOn ℝ ∞ (f lam) (Ioi 0)) ∧
      (∀ lam (P : NearCriticalSpatialPath lam), WindowPathLimit P (f lam) ∧
        (positiveVolumeDensity (f lam)).Regular ∧
        ∀ g : C_c(PositiveScaledVolume,ℝ), Tendsto (fun R : ℝ =>
          ∫ v, g v ∂finiteClusterPositiveVolumeMeasure (P.p R) R) atTop
          (𝓝 (∫ v, g v ∂positiveVolumeDensity (f lam)))) ∧
      (∀ j, Continuous (F j)) ∧ (∀ x, 0 ≤ F 0 x) ∧
      (∀ x ≠ 0, ContDiffAt ℝ ∞ (F 0) x) ∧
      (∀ j (I : Set ℝ), IsCompact I → ∀ ε > 0,
        ∀ᶠ n in atTop, ∀ p : Set.Icc (0:ℝ) 1, cardinalityParameter n p ∈ I →
          |scaledCardinalityDiff j n p - F j (cardinalityParameter n p)| < ε) ∧
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1 := by
  have hw := jointWindowInputs_of_spatial_fourier h
  obtain ⟨f,hf,hn,hPath,cF,hUniform⟩ := nearCritical_joint_window_profile hw
  let F (j : ℕ) (x : ℝ) := iteratedDeriv j (f x) 1
  let one : PositiveScaledVolume := ⟨1,by norm_num⟩
  have zeroth : F 0 = fun x => f x 1 := by funext x; simp [F]
  refine ⟨f,F,hf,fun lam P => ⟨hPath lam P,nearCritical_path_density_of_profile hw P (hPath lam P)⟩,
    fun j => (cF j).comp (continuous_id.prodMk (continuous_const (y := one))),
    fun x => by rw [zeroth]; exact hn x 1 (by norm_num),?_ ,?_ ,?_⟩
  · intro x hx
    rw [zeroth]
    exact nearCritical_parameter_profile_smooth_off_zero hf hPath hx
  · intro j I hI ε hε
    exact nearCritical_cardinality_eq2_of_joint hUniform j hI ε hε
  · intro j x
    rw [zeroth]
    exact nearCritical_profile_eq3 hPath x j

#print axioms nearCritical_compact_cardinality_profiles

end KiwiLean.R404.Triangular

