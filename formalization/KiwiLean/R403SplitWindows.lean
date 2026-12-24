import KiwiLean.R403SmoothSymbols

/-!
# R403 Part II §3: explicit separated windows of uniformly bounded total cost

Subtract two dilates of one smooth bump. The sum has a uniform L¹ kernel
bound; its positive and negative pieces are smooth because of the central
gap. The same positive piece at four times the scale separates the two
difference bands.
-/

open Filter MeasureTheory SchwartzMap FourierTransform Set Topology
open scoped ENNReal ContDiff
noncomputable section
namespace KiwiLean.R403.Cotlar

def bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

lemma bump_one {x : ℝ} (h : |x| ≤ 1) : bump x = 1 :=
  bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, bump])

lemma bump_zero {x : ℝ} (h : 2 ≤ |x|) : bump x = 0 :=
  bump.zero_of_le_dist (by simpa [Real.dist_eq, bump])

def gap (R x : ℝ) : ℝ := bump (x/R) - bump (R*x)
def upper (R x : ℝ) : ℝ := if 0 < x then gap R x else 0
def lower (R x : ℝ) : ℝ := gap R x - upper R x

variable {R : ℝ} (hR : 2 ≤ R)
include hR

lemma wide_one {x : ℝ} (h : |x| ≤ R) : bump (x/R) = 1 := by
  have hp : 0 < R := by linarith
  apply bump_one
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  exact h

lemma narrow_zero {x : ℝ} (h : 2 ≤ R*|x|) : bump (R*x) = 0 := by
  apply bump_zero
  rwa [abs_mul, abs_of_pos (show 0 < R by linarith)]

lemma gap_big {x : ℝ} (h : 2*R ≤ |x|) : gap R x = 0 := by
  have hp : 0 < R := by linarith
  have hb : 2 ≤ |x/R| := by rw [abs_div, abs_of_pos hp]; exact (le_div_iff₀ hp).mpr h
  have hh : 2 ≤ R*|x| := by nlinarith
  rw [gap, bump_zero hb, narrow_zero hR hh, sub_zero]

lemma gap_small {x : ℝ} (h : |x| ≤ 1/R) : gap R x = 0 := by
  have hp : 0 < R := by linarith
  have hl : |x| * R ≤ 1 := (le_div_iff₀ hp).mp h
  have hm : |x| ≤ R := by nlinarith [abs_nonneg x]
  have hb : |R*x| ≤ 1 := by rw [abs_mul, abs_of_pos hp, mul_comm]; exact hl
  rw [gap, wide_one hR hm, bump_one hb, sub_self]

lemma gap_bounds (x : ℝ) : 0 ≤ gap R x ∧ gap R x ≤ 1 := by
  unfold gap
  have h₁ : 0 ≤ bump (x/R) := bump.nonneg
  have h₂ : bump (x/R) ≤ 1 := bump.le_one
  have h₃ : 0 ≤ bump (R*x) := bump.nonneg
  have h₄ : bump (R*x) ≤ 1 := bump.le_one
  rcases le_total |x| R with h|h
  · rw [wide_one hR h]; constructor <;> linarith
  · rw [narrow_zero hR (x := x) (by nlinarith)]
    simpa only [sub_zero] using And.intro h₁ h₂

lemma upper_band (x : ℝ) (hx : upper R x ≠ 0) : x ∈ Icc (1/R) (2*R) := by
  by_cases hp : 0 < x
  · rw [upper, ite_eq_left hp] at hx
    exact ⟨le_of_not_ge fun h ↦ hx (gap_small hR (by rwa [abs_of_pos hp])),
      le_of_not_ge fun h ↦ hx (gap_big hR (by rwa [abs_of_pos hp]))⟩
  · simp [upper,hp] at hx

lemma lower_band (x : ℝ) (hx : lower R x ≠ 0) : x ∈ Icc (-(2*R)) (-(1/R)) := by
  by_cases hp : 0 < x
  · simp [lower,upper,hp] at hx
  · rw [lower, upper, ite_eq_right hp, sub_zero] at hx
    have hh := abs_of_nonpos (not_lt.mp hp)
    exact ⟨le_of_not_ge fun h ↦ hx (gap_big hR (by rw [hh]; linarith)),
      le_of_not_ge fun h ↦ hx (gap_small hR (by rw [hh]; linarith))⟩

lemma upper_one {x : ℝ} (hp : 0 < x) (hx : x ≤ R) (hy : 2 ≤ R*x) : upper R x = 1 := by
  rw [upper, ite_eq_left hp, gap, wide_one hR (by rwa [abs_of_pos hp]),
    narrow_zero hR (by rwa [abs_of_pos hp]), sub_zero]

lemma upper_separator {x : ℝ} (hx : x ∈ Icc (1/R) (4*R)) : upper (4*R) x = 1 := by
  have hp : 0 < R := by linarith
  have hz : 1 ≤ x*R := (div_le_iff₀ hp).mp hx.1
  exact upper_one (by linarith) ((one_div_pos.mpr hp).trans_le hx.1) hx.2 (by linarith)

omit hR in
lemma gap_smooth (R : ℝ) : ContDiff ℝ ∞ (gap R) := by
  exact (bump.contDiff.comp (contDiff_id.div_const R)).sub
    (bump.contDiff.comp (contDiff_const.mul contDiff_id))

lemma upper_smooth : ContDiff ℝ ∞ (upper R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy 0 x with hp|rfl|hn
  · apply (gap_smooth R).contDiffAt.congr_of_eventuallyEq
    exact (lt_mem_nhds hp).mono fun y hy ↦ ite_eq_left hy
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hp : (0 : ℝ) < 1 / R := one_div_pos.mpr (by linarith)
    have hs : ∀ᶠ y : ℝ in 𝓝 0, |y| < 1/R :=
      (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by rw [abs_zero]; exact hp))
    filter_upwards [hs] with y hy
    simp [upper, gap_small hR hy.le]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact (gt_mem_nhds hn).mono fun y hy ↦ ite_eq_right (not_lt.mpr hy.le)

lemma upper_compact : HasCompactSupport (upper R) := by
  exact HasCompactSupport.intro (isCompact_Icc (a := 1/R) (b := 2*R)) fun x hx ↦
    not_ne_iff.mp fun he ↦ hx (upper_band hR x he)

omit hR in
theorem split_windows :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∃ k l : ℝ → ℂ,
      Window k (upper R) ∧ Window l (lower R) ∧ (∫ t, ‖(k+l) t‖) ≤ C := by
  obtain ⟨g,hg,hb⟩ := smooth_symbol bump.contDiff bump.hasCompactSupport
  refine ⟨2 * ∫ t, ‖g t‖, by positivity, fun R hR ↦ ?_⟩
  have hp : 0 < R := by linarith
  obtain ⟨k,hk,hu⟩ := smooth_symbol (upper_smooth hR) (upper_compact hR)
  let d := scale g R - scale g R⁻¹
  have hd : Integrable d := (scale_integrable hg hp).sub (scale_integrable hg (inv_pos.mpr hp))
  have hl (x : ℝ) : symbol d x = ↑(gap R x) := by
    rw [symbol_sub (scale_integrable hg hp) (scale_integrable hg (inv_pos.mpr hp)),
      scale_symbol g hp, scale_symbol g (inv_pos.mpr hp), hb, hb,
      div_inv_eq_mul, mul_comm x, gap, Complex.ofReal_sub]
  have hm : Measurable (upper R) := (upper_smooth hR).continuous.measurable
  refine ⟨k,d-k,⟨hk,hm,?_,?_,hu⟩,⟨hd.sub hk,
    (gap_smooth R).continuous.measurable.sub hm,?_,?_,?_⟩,?_⟩
  · intro x; unfold upper; split <;> first | exact (gap_bounds hR x).1 | exact le_rfl
  · intro x; unfold upper; split <;> first | exact (gap_bounds hR x).2 | norm_num
  · intro x; by_cases h : 0 < x <;> simp [lower, upper, h, (gap_bounds hR x).1]
  · intro x; by_cases h : 0 < x <;> simp [lower, upper, h, (gap_bounds hR x).2]
  · intro x; rw [symbol_sub hd hk, hl, hu, lower, Complex.ofReal_sub]
  · rw [add_sub_cancel]
    exact double_scale hg hp

omit hR in
theorem upper_limit (x : ℝ) :
    Tendsto (fun n : ℕ ↦ upper (n+2) x) atTop (𝓝 ((Ioi 0).indicator 1 x)) := by
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)) tendsto_natCast_atTop_atTop
  by_cases hx : 0 < x
  · simp only [indicator_of_mem (show x ∈ Ioi 0 from hx), Pi.one_apply]
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop x),
      ht.eventually (eventually_ge_atTop (2/x))] with n hn hm
    exact (upper_one (by simp) hx hn ((div_le_iff₀ hx).mp hm)).symm
  · simp [upper, hx]

#print axioms split_windows
#print axioms upper_limit
end KiwiLean.R403.Cotlar
