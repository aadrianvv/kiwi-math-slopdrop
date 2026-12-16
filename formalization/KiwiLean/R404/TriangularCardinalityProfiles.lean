import KiwiLean.R404.TriangularJointProfiles

/-! R404 §5: exact recovery of the size-indexed law (2) on compact
scaling windows and of the derivative formula (3). The rescaling
does not replace floored lattice indices by continuum values. -/

noncomputable section

open Set Filter Function
open scoped ENNReal Topology ContDiff

namespace KiwiLean.R404.Triangular

def sizeExponent : ℝ := armExponent/volumeExponent
def parameterExponent : ℝ := (3/4)/volumeExponent
def cardinalityScale (n : ℕ) : ℝ := (n:ℝ)^(1/volumeExponent)
def cardinalityParameter (n : ℕ) (p : Set.Icc (0:ℝ) 1) : ℝ :=
  ((p:ℝ)-1/2)*(n:ℝ)^parameterExponent
def scaledCardinalityDiff (j n : ℕ) (p : Set.Icc (0:ℝ) 1) : ℝ :=
  (n:ℝ)^(1+sizeExponent+(j:ℝ)) * diff j (fullVolumeMass p) n

theorem sizeExponent_eq : sizeExponent = 5/91 := by
  norm_num [sizeExponent,armExponent,volumeExponent]
theorem parameterExponent_eq : parameterExponent = 36/91 := by
  norm_num [parameterExponent,volumeExponent]

private theorem scale_exponent_normalization (j : ℕ) :
    (1/volumeExponent)*(armExponent+volumeExponent*(1+(j:ℝ))) =
      1+sizeExponent+(j:ℝ) := by
  norm_num [sizeExponent,armExponent,volumeExponent] ; ring

private theorem scale_parameter_normalization :
    (1/volumeExponent)*(-(3/4:ℝ)) = -parameterExponent := by
  norm_num [parameterExponent,volumeExponent]

private theorem volumeScale_pow {v : ℝ} (hv : 0 ≤ v) :
    (v^(1/volumeExponent))^volumeExponent = v := by
  rw [← Real.rpow_mul hv,div_mul_cancel₀ _ (by norm_num [volumeExponent]),Real.rpow_one]

private theorem volumeScale_probability {R v lam : ℝ} (hR : 0 ≤ R) (hv : 0 < v) :
    nearCriticalProbability (lam*v^parameterExponent) (R*v^(1/volumeExponent)) =
      nearCriticalProbability lam R := by
  have E :
      (lam*v^parameterExponent)*(R*v^(1/volumeExponent))^(-(3/4:ℝ)) = lam*R^(-(3/4:ℝ)) := by
    rw [Real.mul_rpow hR (Real.rpow_nonneg hv.le _),← Real.rpow_mul hv.le,scale_parameter_normalization]
    calc
      _ = lam*R^(-(3/4:ℝ))*(v^parameterExponent*v^(-parameterExponent)) := by ring
      _ = _ := by rw [← Real.rpow_add hv,add_neg_cancel,Real.rpow_zero,mul_one]
  apply Subtype.ext
  exact congrArg (fun x : ℝ => max 0 (min 1 (1/2+x))) E

private theorem windowMassValue_rescale {R v lam : ℝ} (hR : 0 ≤ R) (hv : 0 < v) (j : ℕ) :
    windowMassValue (nearCriticalProbability (lam*v^parameterExponent) (R*v^(1/volumeExponent)))
      (R*v^(1/volumeExponent)) j ⌊(R*v^(1/volumeExponent))^volumeExponent*1⌋₊ =
      v^(1+sizeExponent+(j:ℝ)) *
        windowMassValue (nearCriticalProbability lam R) R j ⌊R^volumeExponent*v⌋₊ := by
  rw [volumeScale_probability hR hv,Real.mul_rpow hR (Real.rpow_nonneg hv.le _),
    volumeScale_pow hv.le,mul_one,windowMassValue,windowMassValue,
    Real.mul_rpow hR (Real.rpow_nonneg hv.le _),← Real.rpow_mul hv.le,scale_exponent_normalization]
  ring

theorem nearCritical_cardinalityScale_observation (j n : ℕ) (hn : 0 < n)
    (p : Set.Icc (0:ℝ) 1) :
    nearCriticalWindowObservation j (cardinalityScale n)
      (cardinalityParameter n p,⟨1,by norm_num⟩) = scaledCardinalityDiff j n p := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have H : cardinalityParameter n p * (cardinalityScale n)^(-(3/4:ℝ)) = (p:ℝ)-1/2 := by
    rw [cardinalityParameter,cardinalityScale,← Real.rpow_mul hn'.le,scale_parameter_normalization,
      mul_assoc,← Real.rpow_add hn',add_neg_cancel,Real.rpow_zero,mul_one]
  have hp : nearCriticalProbability (cardinalityParameter n p) (cardinalityScale n) = p := by
    apply Subtype.ext
    have H' : (1/2:ℝ)+cardinalityParameter n p*(cardinalityScale n)^(-(3/4:ℝ)) = (p:ℝ) := by
      rw [H]; ring
    rw [nearCriticalProbability_eq (H'.symm ▸ p.property),H']
  change windowMassValue (nearCriticalProbability (cardinalityParameter n p) (cardinalityScale n))
    (cardinalityScale n) j ⌊(cardinalityScale n)^volumeExponent*1⌋₊ = _
  rw [hp,cardinalityScale,volumeScale_pow hn'.le,mul_one,Nat.floor_natCast,
    windowMassValue,← Real.rpow_mul hn'.le,scale_exponent_normalization,scaledCardinalityDiff]

theorem tendsto_cardinalityScale : Tendsto cardinalityScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num [volumeExponent])).comp tendsto_natCast_atTop_atTop

/-- Literal (2), uniformly on each compact interval of scaling arguments.
The separate outside-window estimates are what strengthen it to the
weighted uniform convergence on all 0 ≤ p ≤ 1. -/
theorem nearCritical_cardinality_eq2_of_joint {f : ℝ → ℝ → ℝ}
    (h : ∀ j (K : Set (ℝ × PositiveScaledVolume)), IsCompact K → TendstoUniformlyOn
      (nearCriticalWindowObservation j) (fun x => iteratedDeriv j (f x.1) x.2.val) atTop K)
    (j : ℕ) {I : Set ℝ} (hI : IsCompact I) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : Set.Icc (0:ℝ) 1, cardinalityParameter n p ∈ I →
      |scaledCardinalityDiff j n p - iteratedDeriv j (f (cardinalityParameter n p)) 1| < ε := by
  let one : PositiveScaledVolume := ⟨1,by norm_num⟩
  let inj (x : ℝ) : ℝ × PositiveScaledVolume := (x,one)
  have hc : Continuous inj := continuous_id.prodMk continuous_const
  have H := Metric.tendstoUniformlyOn_iff.mp (h j (inj '' I) (hI.image hc)) ε hε
  filter_upwards [tendsto_cardinalityScale.eventually H,eventually_gt_atTop (0:ℕ)] with n hn hn' p hp
  have h' := hn (inj (cardinalityParameter n p)) (mem_image_of_mem inj hp)
  rw [dist_comm,Real.dist_eq] at h'
  simpa only [inj,one,nearCritical_cardinalityScale_observation j n hn'] using h'

/-- The expected cluster number per site is qₚ(n)/n. Its leading
normalization is exactly n^(187/91), not another derivative scale. -/
theorem scaled_clusterNumber_eq (p : Set.Icc (0:ℝ) 1) (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^(187/91:ℝ) * (fullVolumeMass p n/(n:ℝ)) = scaledCardinalityDiff 0 n p := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [scaledCardinalityDiff,diff,sizeExponent_eq]
  have h : (187/91:ℝ) = (1+5/91+((0:ℕ):ℝ))+1 := by norm_num
  rw [h,Real.rpow_add hn',Real.rpow_one]
  field_simp [hn'.ne']

theorem nearCritical_derivative_rescaling {f : ℝ → ℝ → ℝ}
    (h : ∀ lam (P : NearCriticalSpatialPath lam), WindowPathLimit P (f lam))
    (lam : ℝ) {v : ℝ} (hv : 0 < v) (j : ℕ) :
    iteratedDeriv j (f lam) v =
      v^(-(1+sizeExponent+(j:ℝ))) * iteratedDeriv j (f (lam*v^parameterExponent)) 1 := by
  let η := 1+sizeExponent+(j:ℝ)
  let A (R : ℝ) := windowMassValue (nearCriticalProbability lam R) R j ⌊R^volumeExponent*v⌋₊
  let B (R : ℝ) := windowMassValue (nearCriticalProbability (lam*v^parameterExponent) R)
    R j ⌊R^volumeExponent*1⌋₊
  have hvb : v/2 < v+1 := by linarith
  have av : Tendsto A atTop (𝓝 (iteratedDeriv j (f lam) v)) :=
    ((h lam (constantNearCriticalPath lam)) j (half_pos hv) hvb).tendsto_at
      (show v ∈ Icc (v/2) (v+1) from ⟨by linarith,(lt_add_one _).le⟩)
  have bv : Tendsto B atTop (𝓝 (iteratedDeriv j (f (lam*v^parameterExponent)) 1)) :=
    ((h _ (constantNearCriticalPath (lam*v^parameterExponent))) j
      (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<2)).tendsto_at
        (show (1:ℝ) ∈ Icc (1/2) 2 from ⟨by norm_num,by norm_num⟩)
  have scale_inf : Tendsto (fun R : ℝ => R*v^(1/volumeExponent)) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.rpow_pos_of_pos hv _)
  have hB := ((av.const_mul (v^η)).congr' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact (windowMassValue_rescale hR hv j).symm) :
    Tendsto (fun R : ℝ => B (R*v^(1/volumeExponent))) atTop
      (𝓝 (v^η*iteratedDeriv j (f lam) v)))
  have eq := tendsto_nhds_unique hB (bv.comp scale_inf)
  change iteratedDeriv j (f lam) v =
    v^(-η) * iteratedDeriv j (f (lam*v^parameterExponent)) 1
  rw [Real.rpow_neg hv.le,mul_comm,← div_eq_mul_inv,eq_div_iff (Real.rpow_pos_of_pos hv η).ne']
  simpa only [mul_comm] using eq

theorem nearCritical_profile_rescaling {f : ℝ → ℝ → ℝ}
    (h : ∀ lam (P : NearCriticalSpatialPath lam), WindowPathLimit P (f lam))
    (lam : ℝ) {v : ℝ} (hv : 0 < v) :
    f lam v = v^(-(1+sizeExponent)) * f (lam*v^parameterExponent) 1 := by
  simpa only [iteratedDeriv_zero,Nat.cast_zero,add_zero] using nearCritical_derivative_rescaling h lam hv 0

/-- Eq. (3): the j-profile at parameter x is the actual j-th derivative
in the positive rescaled volume, evaluated at one. -/
theorem nearCritical_profile_eq3 {f : ℝ → ℝ → ℝ}
    (h : ∀ lam (P : NearCriticalSpatialPath lam), WindowPathLimit P (f lam))
    (x : ℝ) (j : ℕ) :
    iteratedDeriv j (f x) 1 =
      iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * f (x*v^parameterExponent) 1) 1 := by
  have E : EqOn (f x) (fun v => v^(-(1+sizeExponent)) * f (x*v^parameterExponent) 1) (Ioi 0) :=
    fun _ hv => nearCritical_profile_rescaling h x hv
  exact E.iteratedDeriv_of_isOpen isOpen_Ioi j (mem_Ioi.mpr (by norm_num : (0:ℝ) < 1))

#print axioms nearCritical_cardinality_eq2_of_joint
#print axioms scaled_clusterNumber_eq
#print axioms nearCritical_profile_eq3

end KiwiLean.R404.Triangular

