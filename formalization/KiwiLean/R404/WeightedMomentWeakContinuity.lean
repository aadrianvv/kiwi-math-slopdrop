import KiwiLean.R404.WeightedMomentExponential

/-! Uniform one-higher-moment control allows polynomial moments to
pass through weak convergence of finite measures. We clip the
nonnegative variable, not the measure. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Classical Real BigOperators Topology

namespace KiwiLean.R404

private def nonnegativeSupportProbe : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min 1 (max 0 (-x)),by fun_prop⟩ 1 fun x y => by
    change dist (min 1 (max 0 (-x))) (min 1 (max 0 (-y))) ≤ 1
    rw [Real.dist_eq]
    have h₀ (z : ℝ) : 0 ≤ min 1 (max 0 (-z)) := le_min (by norm_num) (le_max_left _ _)
    have h₁ (z : ℝ) : min 1 (max 0 (-z)) ≤ 1 := min_le_left _ _
    exact abs_le.mpr ⟨by linarith only [h₀ x,h₁ y],by linarith only [h₁ x,h₀ y]⟩

private theorem nonnegativeSupportProbe_nonneg (x : ℝ) : 0 ≤ nonnegativeSupportProbe x :=
  le_min (by norm_num) (le_max_left _ _)

private theorem nonnegativeSupportProbe_eq_zero {x : ℝ} :
    nonnegativeSupportProbe x = 0 ↔ 0 ≤ x := by
  change min 1 (max 0 (-x)) = 0 ↔ _
  constructor
  · intro h
    by_contra! h'
    have hP : (0:ℝ) < min 1 (max 0 (-x)) :=
      lt_min (by norm_num) ((neg_pos.mpr h').trans_le (le_max_right _ _))
    exact hP.ne' h
  · intro h
    rw [max_eq_left (neg_nonpos.mpr h),min_eq_right (by norm_num : (0:ℝ)≤1)]

theorem weak_limit_nonnegative_support {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hWeak : Tendsto μ l (𝓝 ν))
    (hPos : ∀ᶠ i in l, ∀ᵐ x ∂(μ i:Measure ℝ), 0 ≤ x) :
    ∀ᵐ x ∂(ν:Measure ℝ), 0 ≤ x := by
  let f := nonnegativeSupportProbe
  have H := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  have hZero : (fun i => ∫ x, f x ∂(μ i:Measure ℝ)) =ᶠ[l] fun _ => 0 := by
    filter_upwards [hPos] with i hi
    have H₀ : (fun x => f x) =ᵐ[(μ i:Measure ℝ)] fun _ => 0 :=
      hi.mono fun _ hx => nonnegativeSupportProbe_eq_zero.mpr hx
    rw [integral_congr_ae H₀,integral_zero]
  have hZ := tendsto_nhds_unique H (tendsto_const_nhds.congr' hZero.symm)
  exact ((integral_eq_zero_iff_of_nonneg (μ := (ν:Measure ℝ)) nonnegativeSupportProbe_nonneg
    (f.integrable (μ := (ν:Measure ℝ)))).mp hZ).mono fun _ hz => nonnegativeSupportProbe_eq_zero.mp hz

def clippedPower (n T : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => (min (max x 0) (T:ℝ))^n,by fun_prop⟩
    ((T:ℝ)^n) fun x y => by
  have hP (x : ℝ) :
      0 ≤ (min (max x 0) (T:ℝ))^n ∧ (min (max x 0) (T:ℝ))^n ≤ (T:ℝ)^n :=
    ⟨by positivity,pow_le_pow_left₀ (by positivity) (min_le_right _ _) n⟩
  change dist ((min (max x 0) (T:ℝ))^n) ((min (max y 0) (T:ℝ))^n) ≤ _
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [(hP x).1,(hP y).2],by linarith only [(hP y).1,(hP x).2]⟩

theorem clippedPower_nonneg (n T : ℕ) (x : ℝ) : 0 ≤ clippedPower n T x := by
  change 0 ≤ (min (max x 0) (T:ℝ))^n
  positivity

theorem clippedPower_le_pow (n T : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    clippedPower n T x ≤ x^n := by
  change (min (max x 0) (T:ℝ))^n ≤ x^n
  rw [max_eq_left hx]
  exact pow_le_pow_left₀ (by positivity) (min_le_left _ _) _

private theorem lintegral_ofReal_pow_eq_iSup_clips (μ : Measure ℝ)
    (hPos : ∀ᵐ x ∂μ, 0 ≤ x) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (x^n) ∂μ) = ⨆ T : ℕ, ∫⁻ x, ENNReal.ofReal (clippedPower n T x) ∂μ := by
  rw [← lintegral_iSup (fun T => ((clippedPower n T).continuous.measurable).ennreal_ofReal)
    (fun T U hTU x => ?_)]
  · apply lintegral_congr_ae
    filter_upwards [hPos] with x hx
    change ENNReal.ofReal (x^n) = ⨆ T : ℕ, ENNReal.ofReal (clippedPower n T x)
    refine le_antisymm ?_ (iSup_le (fun T => ENNReal.ofReal_le_ofReal (clippedPower_le_pow n T hx)))
    obtain ⟨T,hT⟩ := exists_nat_ge x
    apply le_iSup_of_le T
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by
      change x^n = (min (max x 0) (T:ℝ))^n
      rw [max_eq_left hx,min_eq_left hT]))
  · change ENNReal.ofReal ((min (max x 0) (T:ℝ))^n) ≤
      ENNReal.ofReal ((min (max x 0) (U:ℝ))^n)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (min_le_min_left _ (Nat.cast_le.mpr hTU)) _)

theorem weak_limit_factorialMomentBudget {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hWeak : Tendsto μ l (𝓝 ν)) (hFact : ∀ᶠ i in l, FactorialMomentBudget (μ i:Measure ℝ) C) :
    FactorialMomentBudget (ν:Measure ℝ) C := by
  have hPos := weak_limit_nonnegative_support hWeak (hFact.mono fun _ hi => hi.nonnegative)
  have hBound (n : ℕ) : (∫⁻ x, ENNReal.ofReal (x^n) ∂(ν:Measure ℝ)) ≤
      ENNReal.ofReal (C^(n+1)*((n+1).factorial:ℝ)) := by
    rw [lintegral_ofReal_pow_eq_iSup_clips _ hPos]
    refine iSup_le fun T => ?_
    have hClipBound : ∀ᶠ i in l,
        (∫ x, clippedPower n T x ∂(μ i:Measure ℝ)) ≤ C^(n+1)*((n+1).factorial:ℝ) :=
      hFact.mono fun i hi => (integral_mono_ae ((clippedPower n T).integrable (μ := (μ i:Measure ℝ))) (hi.integrable_pow n)
        (hi.nonnegative.mono fun _ hx => clippedPower_le_pow n T hx)).trans (hi.moment_le n)
    have H := le_of_tendsto (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak (clippedPower n T))
      hClipBound
    rw [← ofReal_integral_eq_lintegral_ofReal ((clippedPower n T).integrable (μ := (ν:Measure ℝ)))
      (Eventually.of_forall (clippedPower_nonneg n T))]
    exact ENNReal.ofReal_le_ofReal H
  have hInt (n : ℕ) : Integrable (fun x : ℝ => x^n) (ν:Measure ℝ) := by
    refine ⟨(by fun_prop : Measurable (fun x : ℝ => x^n)).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (hPos.mono (fun x hx => pow_nonneg hx n))).mpr
    exact (hBound n).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hPos,hInt,?_⟩
  intro n
  have H := hBound n
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt n)
    (hPos.mono (fun x hx => pow_nonneg hx n))] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H

private theorem clippedPower_error {μ : Measure ℝ} [IsFiniteMeasure μ] {C : ℝ}
    (h : FactorialMomentBudget μ C) (n : ℕ) {T : ℕ} (hT : 0 < T) :
    dist (∫ x, x^n ∂μ) (∫ x, clippedPower n T x ∂μ) ≤
      (C^(n+2)*((n+2).factorial:ℝ))/(T:ℝ) := by
  have hTp : (0:ℝ) < T := by exact_mod_cast hT
  have hDiff : ∀ᵐ x ∂μ, x^n-clippedPower n T x ≤ x^(n+1)/(T:ℝ) := by
    filter_upwards [h.nonnegative] with x hx
    by_cases hXT : x ≤ (T:ℝ)
    · change x^n-(min (max x 0) (T:ℝ))^n ≤ _
      rw [max_eq_left hx,min_eq_left hXT,sub_self]
      positivity
    · have h' : (T:ℝ) ≤ x := (lt_of_not_ge hXT).le
      calc
        _ ≤ x^n := sub_le_self _ (clippedPower_nonneg n T x)
        _ ≤ _ := (le_div_iff₀ hTp).mpr (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left h' (by positivity))
  have hA := integral_mono_ae ((h.integrable_pow n).sub ((clippedPower n T).integrable (μ := μ)))
    ((h.integrable_pow (n+1)).div_const (T:ℝ)) hDiff
  have hNon : (∫ x, clippedPower n T x ∂μ) ≤ ∫ x, x^n ∂μ :=
    integral_mono_ae ((clippedPower n T).integrable (μ := μ)) (h.integrable_pow n)
      (h.nonnegative.mono fun _ hx => clippedPower_le_pow n T hx)
  change (∫ x, x^n-clippedPower n T x ∂μ) ≤ _ at hA
  rw [integral_sub (h.integrable_pow n) ((clippedPower n T).integrable (μ := μ)),integral_div] at hA
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hNon)]
  exact hA.trans (div_le_div_of_nonneg_right (h.moment_le (n+1)) hTp.le)

theorem weak_limit_pow_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hWeak : Tendsto μ l (𝓝 ν)) (hFact : ∀ᶠ i in l, FactorialMomentBudget (μ i:Measure ℝ) C)
    (n : ℕ) : Tendsto (fun i => ∫ x, x^n ∂(μ i:Measure ℝ)) l (𝓝 (∫ x, x^n ∂(ν:Measure ℝ))) := by
  have hν := weak_limit_factorialMomentBudget hC hWeak hFact
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := C^(n+2)*((n+2).factorial:ℝ)
  obtain ⟨T,hT⟩ := exists_nat_gt (max (0:ℝ) (3*D/ε))
  have hTp : (0:ℝ) < T := (le_max_left _ _).trans_lt hT
  have hTn : 0 < T := by exact_mod_cast hTp
  have hSmall : D/(T:ℝ) < ε/3 := by
    have HH := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hT)
    exact (div_lt_iff₀ hTp).mpr (by linarith only [HH])
  have H := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak (clippedPower n T)
  filter_upwards [hFact,Metric.tendsto_nhds.mp H (ε/3) (by positivity)] with i hi he
  have hl := (clippedPower_error hi n hTn).trans_lt hSmall
  have hr := (clippedPower_error hν n hTn).trans_lt hSmall
  have H₀ := dist_triangle4 (∫ x, x^n ∂(μ i:Measure ℝ))
    (∫ x, clippedPower n T x ∂(μ i:Measure ℝ))
    (∫ x, clippedPower n T x ∂(ν:Measure ℝ)) (∫ x, x^n ∂(ν:Measure ℝ))
  have hrr : dist (∫ x, clippedPower n T x ∂(ν:Measure ℝ)) (∫ x, x^n ∂(ν:Measure ℝ)) < ε/3 := by
    rw [dist_comm]
    exact hr
  exact H₀.trans_lt (by linarith only [hl,he,hrr])

#print axioms weak_limit_factorialMomentBudget
#print axioms weak_limit_pow_tendsto

end KiwiLean.R404

